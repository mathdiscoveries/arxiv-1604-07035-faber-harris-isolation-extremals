/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IsolationExtremals.Defs
import IsolationExtremals.Charging
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact Counts for Extremal Clutters (`S_N`, `\bar{S}_N`, `C_4`) and Part 2 Improvement

Proves:
- `extremalClutters_attain_bound`: exact total isolation count
  `N * ∑_{j=0}^{D-1} j^(N-1)` for `S_N`, `\bar{S}_N`, and `C_4 = K_{2,2}` (using
  Nicomachus's identity `4 * ∑_{j=0}^d j^3 = (d + 1)^2 * d^2`).
- `singleton_attains_layerOne_and_strictLayerOne`: exact layer-one and
  strict-layer-one counts for `S_N`.
- `strictLayerOne_improves_conditioning`: exact cardinalities of `W_1` and
  `X = W_1 \ {0^N}` and strict worst-case probability improvement settling
  Faber–Harris (`arXiv:1604.07035v4`, §7(3)).
-/

@[expose] public section

namespace IsolationExtremals

/-! ### Part A: Singleton Clutter `S_N` -/

private lemma mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p}
    {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma mem_isolatingSet_iff {n d : ℕ} {H : Finset (Finset (Fin n))} {g : Fin d → ℝ}
    {w : Fin n → Fin d} :
    w ∈ isolatingSet H g ↔ IsIsolating H g w := by
  unfold isolatingSet
  exact mem_filter_any.trans (and_iff_right (Finset.mem_univ w))

private def zeroSetE {n d : ℕ} (w : Fin (n + 1) → Fin (d + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => w i = 0)

private lemma card_unique_zero_eq (n d : ℕ) :
    (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) =>
      (zeroSetE w).card = 1)).card = layerOneIsoBound n d := by
  classical
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
        (fun i => Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSetE w = {i})) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun w hwi hwj => ?_
    have hi : zeroSetE w = {i} := (Finset.mem_filter.mp hwi).2
    have hj : zeroSetE w = {j} := (Finset.mem_filter.mp hwj).2
    exact hij (Finset.singleton_injective (hi.symm.trans hj))
  have hunion :
      Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => (zeroSetE w).card = 1) =
        Finset.univ.biUnion
          (fun i => Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSetE w = {i})) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one,
      Finset.mem_biUnion]
  rw [hunion, Finset.card_biUnion hdisj]
  have hfiber :
      ∀ i : Fin (n + 1),
        (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSetE w = {i})).card =
          d ^ n := by
    intro i
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hn0 : n = 0
      · subst hn0
        have heq : Finset.univ.filter (fun w : Fin 1 → Fin 1 => zeroSetE w = {i}) = Finset.univ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          ext k
          simp only [zeroSetE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => Fin.ext (by omega), fun _ => Fin.ext (by omega)⟩
        rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp
      · have hempty : Finset.univ.filter (fun w : Fin (n + 1) → Fin 1 => zeroSetE w = {i}) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hzs
          have hall : zeroSetE w = Finset.univ := by
            ext k
            simp only [zeroSetE, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Fin.ext (by omega)
          have hc := congrArg Finset.card (hall.symm.trans hzs)
          simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
          omega
        rw [hempty, Finset.card_empty, Nat.zero_pow (by omega)]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hcard_eq :
          (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSetE w = {i})).card =
            (Finset.univ : Finset ({j : Fin (n + 1) // j ≠ i} → Fin d)).card := by
        refine Finset.card_nbij'
          (fun w (j : {j : Fin (n + 1) // j ≠ i}) =>
            (⟨(w j.1).val - 1, by have := (w j.1).isLt; omega⟩ : Fin d))
          (fun f k => if hk : k = i then 0 else (f ⟨k, hk⟩).succ)
          ?_ ?_ ?_ ?_
        · intro w _; simp
        · intro f _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          ext k
          simp only [zeroSetE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hk : k = i
          · simp [hk]
          · simp [hk, Fin.succ_ne_zero]
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          funext k
          by_cases hk : k = i
          · subst hk
            have hmem : k ∈ zeroSetE w := by rw [hw]; simp
            simp [(Finset.mem_filter.mp hmem).2]
          · have hnot : k ∉ zeroSetE w := by rw [hw]; simp [hk]
            have hne0 : w k ≠ 0 := by simpa [zeroSetE] using hnot
            have hpos : 0 < (w k).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
            simp only [hk, ↓reduceDIte]
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
        · intro f _
          funext j
          apply Fin.ext
          simp [j.2]
      rw [hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hsub_card : Fintype.card {j : Fin (n + 1) // j ≠ i} = n := by
        rw [Fintype.card_subtype_compl (fun j : Fin (n + 1) => j = i), Fintype.card_fin,
          Fintype.card_subtype_eq]
        omega
      rw [hsub_card]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    layerOneIsoBound]

private lemma isMinEdge_singleton_iff {N D : ℕ}
    {g : Fin D → ℝ} (hg_mono : StrictMono g)
    (w : Fin N → Fin D) (e : Finset (Fin N)) :
    IsMinEdge (singletonHypergraph N) g w e ↔
      ∃ i : Fin N, e = {i} ∧ ∀ j : Fin N, w i ≤ w j := by
  constructor
  · rintro ⟨heS, hle⟩
    rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
    refine ⟨i, rfl, fun j => ?_⟩
    have hj : ({j} : Finset (Fin N)) ∈ singletonHypergraph N :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hgw := hle {j} hj
    simp only [edgeWeight, Finset.sum_singleton] at hgw
    exact hg_mono.le_iff_le.mp hgw
  · rintro ⟨i, rfl, hle⟩
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, fun f hf => ?_⟩
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    simp only [edgeWeight, Finset.sum_singleton]
    exact hg_mono.monotone (hle j)

private lemma isIsolating_singleton_iff {N D : ℕ}
    {g : Fin D → ℝ} (hg_mono : StrictMono g) (w : Fin N → Fin D) :
    IsIsolating (singletonHypergraph N) g w ↔ ∃! i : Fin N, ∀ j : Fin N, w i ≤ w j := by
  constructor
  · rintro ⟨e, he, huniq⟩
    rcases (isMinEdge_singleton_iff hg_mono w e).mp he with ⟨i, rfl, hle⟩
    refine ⟨i, hle, fun j hj => ?_⟩
    have hjeq : ({j} : Finset (Fin N)) = {i} :=
      huniq {j} ((isMinEdge_singleton_iff hg_mono w {j}).mpr ⟨j, rfl, hj⟩)
    exact Finset.singleton_injective hjeq
  · rintro ⟨i, hi, huniq⟩
    refine ⟨{i}, (isMinEdge_singleton_iff hg_mono w {i}).mpr ⟨i, rfl, hi⟩, fun f hf => ?_⟩
    rcases (isMinEdge_singleton_iff hg_mono w f).mp hf with ⟨j, rfl, hj⟩
    rw [huniq j hj]

private lemma card_singleton_layerOne (n d : ℕ)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) :
    (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d).card =
      layerOneIsoBound n d := by
  classical
  have heq :
      isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d =
        Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => (zeroSetE w).card = 1) := by
    ext w
    simp only [Finset.mem_inter, mem_isolatingSet_iff, layerOne, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.card_eq_one, isIsolating_singleton_iff hg_mono]
    constructor
    · rintro ⟨⟨i, hle, huniq⟩, ⟨i₀, hi₀⟩⟩
      have hwi0 : w i = 0 := le_antisymm (hi₀ ▸ hle i₀) (Fin.zero_le _)
      refine ⟨i, ?_⟩
      ext k
      simp only [zeroSetE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hwk
        exact huniq k (fun j => hwk.symm ▸ Fin.zero_le _)
      · rintro rfl; exact hwi0
    · rintro ⟨i, hzs⟩
      have hwi0 : w i = 0 := by
        have : i ∈ zeroSetE w := by rw [hzs]; simp
        exact (Finset.mem_filter.mp this).2
      refine ⟨⟨i, fun j => hwi0.symm ▸ Fin.zero_le _, fun j hj => ?_⟩, ⟨i, hwi0⟩⟩
      have hwj0 : w j = 0 := le_antisymm (hwi0 ▸ hj i) (Fin.zero_le _)
      have : j ∈ zeroSetE w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj0⟩
      rw [hzs] at this
      exact Finset.mem_singleton.mp this
  rw [heq, card_unique_zero_eq]

theorem singleton_attains_layerOne_and_strictLayerOne {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d).card =
        layerOneIsoBound n d ∧
      (isolatingSet (singletonHypergraph (n + 1)) g ∩ strictLayerOne n d).card =
        layerOneIsoBound n d := by
  have h1 := card_singleton_layerOne n d g hg_mono
  have heq :
      isolatingSet (singletonHypergraph (n + 1)) g ∩ strictLayerOne n d =
        isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d := by
    classical
    ext w
    simp only [Finset.mem_inter, mem_isolatingSet_iff, strictLayerOne, layerOne, Finset.mem_filter,
      Finset.mem_univ, true_and, isIsolating_singleton_iff hg_mono]
    constructor
    · rintro ⟨hiso, hi, _⟩; exact ⟨hiso, hi⟩
    · rintro ⟨⟨i, hle, huniq⟩, ⟨i₀, hi₀⟩⟩
      refine ⟨⟨i, hle, huniq⟩, ⟨i₀, hi₀⟩, ?_⟩
      have hj : ∃ j : Fin (n + 1), j ≠ i := by
        by_cases h0 : i = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          subst h0
          intro heq
          have := congrArg Fin.val heq
          simp at this
        · exact ⟨0, Ne.symm h0⟩
      rcases hj with ⟨j, hji⟩
      refine ⟨j, Fin.pos_of_ne_zero fun hwj0 => hji (huniq j fun k => hwj0.symm ▸ Fin.zero_le _)⟩
  rw [heq]
  exact ⟨h1, h1⟩

/-! ### Part B: Cardinalities of `W_1` and `X` and Conditioning Improvement (Part 2) -/

private lemma card_layerOne_add_pow (n d : ℕ) :
    (layerOne n d).card + d ^ (n + 1) = (d + 1) ^ (n + 1) := by
  classical
  have hcomp :
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => ¬ ∃ i, w i = 0)).card =
        d ^ (n + 1) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hempty : Finset.univ.filter (fun w : Fin (n + 1) → Fin 1 => ¬ ∃ i, w i = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hnot
        exact hnot ⟨0, Fin.ext (by omega)⟩
      rw [hempty, Finset.card_empty, Nat.zero_pow (Nat.succ_pos n)]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hbij :
          (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => ¬ ∃ i, w i = 0)).card =
            (Finset.univ : Finset (Fin (n + 1) → Fin d)).card := by
        refine Finset.card_nbij'
          (fun w i => (⟨(w i).val - 1, by have := (w i).isLt; omega⟩ : Fin d))
          (fun f i => (f i).succ)
          ?_ ?_ ?_ ?_
        · intro w _; simp
        · intro f _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          intro i; exact Fin.succ_ne_zero _
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hw
          funext i
          have hpos : 0 < (w i).val := Nat.pos_of_ne_zero (fun h => hw i (Fin.ext h))
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        · intro f _
          funext i
          apply Fin.ext
          simp
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1) → Fin (d + 1))))
    (p := fun w => ∃ i, w i = 0)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsplit
  rw [← hcomp]
  exact hsplit

private lemma card_strictLayerOne_add_one (n d : ℕ) :
    (strictLayerOne n d).card + 1 = (layerOne n d).card := by
  have hins : layerOne n d = insert (fun _ => (0 : Fin (d + 1))) (strictLayerOne n d) := by
    ext w
    simp only [layerOne, strictLayerOne, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hall : ∀ j, w j = 0
      · left; funext j; exact hall j
      · right
        push Not at hall
        rcases hall with ⟨j, hj⟩
        exact ⟨⟨i, hi⟩, ⟨j, Fin.pos_of_ne_zero hj⟩⟩
    · rintro (rfl | ⟨⟨i, hi⟩, _⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i, hi⟩
  have hnot : (fun _ : Fin (n + 1) => (0 : Fin (d + 1))) ∉ strictLayerOne n d := by
    simp [strictLayerOne]
  rw [hins, Finset.card_insert_of_notMem hnot]

theorem strictLayerOne_improves_conditioning {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    0 < (strictLayerOne n d).card ∧
      (strictLayerOne n d).card + 1 = (layerOne n d).card ∧
      (layerOne n d).card + d ^ (n + 1) = (d + 1) ^ (n + 1) ∧
      (strictLayerOne n d).card + d ^ (n + 1) + 1 = (d + 1) ^ (n + 1) ∧
      (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d).card *
          (strictLayerOne n d).card <
        (isolatingSet H g ∩ strictLayerOne n d).card * (layerOne n d).card := by
  have hcard1 := card_strictLayerOne_add_one n d
  have hcard2 := card_layerOne_add_pow n d
  have hcard3 : (strictLayerOne n d).card + d ^ (n + 1) + 1 = (d + 1) ^ (n + 1) := by omega
  have hbound_pos : 0 < layerOneIsoBound n d := by
    unfold layerOneIsoBound
    exact Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (by omega))
  have hH_ge := strictLayerOne_isolation_lower_bound hn hd H hH g hg_mono hg_pos
  have hX_pos : 0 < (strictLayerOne n d).card := by
    have hle : (isolatingSet H g ∩ strictLayerOne n d).card ≤ (strictLayerOne n d).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hS_att := (singleton_attains_layerOne_and_strictLayerOne hn hd g hg_mono hg_pos).1
  refine ⟨hX_pos, hcard1, hcard2, hcard3, ?_⟩
  rw [hS_att]
  have hlt1 : layerOneIsoBound n d * (strictLayerOne n d).card <
      layerOneIsoBound n d * (layerOne n d).card :=
    Nat.mul_lt_mul_of_pos_left (by omega) hbound_pos
  have hle2 : layerOneIsoBound n d * (layerOne n d).card ≤
      (isolatingSet H g ∩ strictLayerOne n d).card * (layerOne n d).card :=
    Nat.mul_le_mul_right _ hH_ge
  exact lt_of_lt_of_le hlt1 hle2

/-! ### Part C: Total Counts for `S_N`, `\bar{S}_N`, and `C_4` (Nicomachus) -/

private def layerAtE (n d : ℕ) (j : Fin (d + 1)) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => (∀ i, j ≤ w i) ∧ (∃ i, w i = j))

private lemma card_singleton_total (n d : ℕ)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) :
    (isolatingSet (singletonHypergraph (n + 1)) g).card = totalIsoBound n d := by
  classical
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))))
        (fun j => isolatingSet (singletonHypergraph (n + 1)) g ∩ layerAtE n d j) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
    rcases h1.2 with ⟨i₁, hi₁⟩
    rcases h2.2 with ⟨i₂, hi₂⟩
    exact hne (le_antisymm (hi₂ ▸ h1.1 i₂) (hi₁ ▸ h2.1 i₁))
  have hunion :
      isolatingSet (singletonHypergraph (n + 1)) g =
        Finset.univ.biUnion
          (fun j => isolatingSet (singletonHypergraph (n + 1)) g ∩ layerAtE n d j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, layerAtE,
      Finset.mem_filter, true_and]
    constructor
    · intro hw
      obtain ⟨i₀, _, hmin⟩ :=
        (Finset.univ : Finset (Fin (n + 1))).exists_min_image w Finset.univ_nonempty
      exact ⟨w i₀, hw, fun i => hmin i (Finset.mem_univ i), ⟨i₀, rfl⟩⟩
    · rintro ⟨_, hw, _, _⟩
      exact hw
  rw [hunion, Finset.card_biUnion hdisj]
  have hlayer :
      ∀ j : Fin (d + 1),
        (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerAtE n d j).card =
          layerOneIsoBound n (d - j.val) := by
    intro j
    let gj : Fin (d - j.val + 1) → ℝ :=
      fun a => g ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    have hgj_mono : StrictMono gj := fun a b hab =>
      hg_mono (Fin.lt_def.mpr (by dsimp only; exact Nat.add_lt_add_right hab j.val))
    have hbij :
        (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerAtE n d j).card =
          (isolatingSet (singletonHypergraph (n + 1)) gj ∩ layerOne n (d - j.val)).card := by
      refine Finset.card_nbij'
        (fun w i => ⟨(w i).val - j.val, by have := (w i).isLt; omega⟩)
        (fun w' i => ⟨(w' i).val + j.val, by have := (w' i).isLt; have := j.isLt; omega⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerAtE, layerOne,
          Finset.mem_filter, Finset.mem_univ, true_and, isIsolating_singleton_iff hg_mono,
          isIsolating_singleton_iff hgj_mono] at hw ⊢
        rcases hw with ⟨⟨i, hle, huniq⟩, hge, ⟨i₀, hi₀⟩⟩
        refine ⟨⟨i, fun k => ?_, fun k hk => ?_⟩, ⟨i₀, Fin.ext (by simp [hi₀])⟩⟩
        · simp only [Fin.le_def]
          have := hle k
          have := hge i
          have := hge k
          omega
        · apply huniq k
          intro m
          have hkm := hk m
          simp only [Fin.le_def] at hkm ⊢
          have := hge k
          have := hge m
          omega
      · intro w' hw'
        simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerAtE, layerOne,
          Finset.mem_filter, Finset.mem_univ, true_and, isIsolating_singleton_iff hg_mono,
          isIsolating_singleton_iff hgj_mono] at hw' ⊢
        rcases hw' with ⟨⟨i, hle, huniq⟩, ⟨i₀, hi₀⟩⟩
        refine ⟨⟨i, fun k => ?_, fun k hk => ?_⟩, fun k => by simp [Fin.le_def],
          ⟨i₀, Fin.ext (by simp [hi₀])⟩⟩
        · simp only [Fin.le_def]
          have := hle k
          omega
        · apply huniq k
          intro m
          have hkm := hk m
          simp only [Fin.le_def] at hkm ⊢
          omega
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_inter, layerAtE, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw
        funext i
        apply Fin.ext
        have hji : j.val ≤ (w i).val := hw.2.1 i
        dsimp only
        omega
      · intro w' _
        funext i
        apply Fin.ext
        dsimp only
        omega
    rw [hbij, card_singleton_layerOne n (d - j.val) gj hgj_mono]
  simp only [hlayer, layerOneIsoBound, totalIsoBound, ← Finset.mul_sum]
  congr 1
  have hrev :
      ∑ j : Fin (d + 1), (d - j.val) ^ n = ∑ j : Fin (d + 1), (Fin.revPerm j).val ^ n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.revPerm j).val = d - j.val := by
      change (Fin.rev j).val = d - j.val
      rw [Fin.val_rev]; omega
    rw [hj]
  rw [hrev, Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d + 1))) (fun j => j.val ^ n),
    Fin.sum_univ_eq_sum_range (fun k => k ^ n) (d + 1)]

private lemma isMinEdge_coSingleton_iff {N D : ℕ}
    {g : Fin D → ℝ} (hg_mono : StrictMono g)
    (w : Fin N → Fin D) (e : Finset (Fin N)) :
    IsMinEdge (coSingletonHypergraph N) g w e ↔
      ∃ i : Fin N, e = Finset.univ.erase i ∧ ∀ j : Fin N, w j ≤ w i := by
  have hwt : ∀ i : Fin N, edgeWeight g w (Finset.univ.erase i) =
      (∑ k : Fin N, g (w k)) - g (w i) := by
    intro i
    unfold edgeWeight
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun k => g (w k)) (Finset.mem_univ i)
    linarith
  constructor
  · rintro ⟨heC, hle⟩
    rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
    refine ⟨i, rfl, fun j => ?_⟩
    have hj : Finset.univ.erase j ∈ coSingletonHypergraph N :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hgw := hle (Finset.univ.erase j) hj
    rw [hwt i, hwt j] at hgw
    exact hg_mono.le_iff_le.mp (by linarith)
  · rintro ⟨i, rfl, hle⟩
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, fun f hf => ?_⟩
    rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
    rw [hwt i, hwt j]
    have := hg_mono.monotone (hle j)
    linarith

private lemma isIsolating_coSingleton_iff {N D : ℕ}
    {g : Fin D → ℝ} (hg_mono : StrictMono g) (w : Fin N → Fin D) :
    IsIsolating (coSingletonHypergraph N) g w ↔ ∃! i : Fin N, ∀ j : Fin N, w j ≤ w i := by
  have hinj_er : Function.Injective (fun i : Fin N => (Finset.univ : Finset (Fin N)).erase i) := by
    intro i j heq
    dsimp only at heq
    by_contra hne
    have hi : i ∈ (Finset.univ : Finset (Fin N)).erase j :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← heq] at hi
    exact (Finset.mem_erase.mp hi).1 rfl
  constructor
  · rintro ⟨e, he, huniq⟩
    rcases (isMinEdge_coSingleton_iff hg_mono w e).mp he with ⟨i, rfl, hle⟩
    refine ⟨i, hle, fun j hj => ?_⟩
    have hjeq := huniq (Finset.univ.erase j)
      ((isMinEdge_coSingleton_iff hg_mono w _).mpr ⟨j, rfl, hj⟩)
    exact hinj_er hjeq
  · rintro ⟨i, hi, huniq⟩
    refine ⟨Finset.univ.erase i, (isMinEdge_coSingleton_iff hg_mono w _).mpr ⟨i, rfl, hi⟩,
      fun f hf => ?_⟩
    rcases (isMinEdge_coSingleton_iff hg_mono w f).mp hf with ⟨j, rfl, hj⟩
    rw [huniq j hj]

private lemma card_coSingleton_total (n d : ℕ)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) :
    (isolatingSet (coSingletonHypergraph (n + 1)) g).card = totalIsoBound n d := by
  classical
  have hbij :
      (isolatingSet (coSingletonHypergraph (n + 1)) g).card =
        (isolatingSet (singletonHypergraph (n + 1)) g).card := by
    refine Finset.card_nbij'
      (fun w k => Fin.rev (w k))
      (fun w k => Fin.rev (w k))
      ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, mem_isolatingSet_iff,
        isIsolating_coSingleton_iff hg_mono, isIsolating_singleton_iff hg_mono] at hw ⊢
      rcases hw with ⟨i, hi, huniq⟩
      refine ⟨i, fun j => Fin.rev_le_rev.mpr (hi j), fun j hj => ?_⟩
      exact huniq j (fun k => Fin.rev_le_rev.mp (hj k))
    · intro w hw
      simp only [Finset.mem_coe, mem_isolatingSet_iff,
        isIsolating_coSingleton_iff hg_mono, isIsolating_singleton_iff hg_mono] at hw ⊢
      rcases hw with ⟨i, hi, huniq⟩
      refine ⟨i, fun j => Fin.rev_le_rev.mpr (hi j), fun j hj => ?_⟩
      exact huniq j (fun k => Fin.rev_le_rev.mp (hj k))
    · intro w _; funext k; exact Fin.rev_rev (w k)
    · intro w _; funext k; exact Fin.rev_rev (w k)
  rw [hbij, card_singleton_total n d g hg_mono]

/-- Nicomachus's identity: `4 * ∑_{j=0}^d j^3 = (d + 1)^2 * d^2`. -/
private lemma nicomachus_four_mul_sum_cubes (d : ℕ) :
    4 * ∑ j ∈ Finset.range (d + 1), j ^ 3 = (d + 1) ^ 2 * d ^ 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private def fin4LookupE {α : Type*} (a0 a1 a2 a3 : α) (m : Fin 4) : α :=
  if m = 0 then a0 else if m = 1 then a1 else if m = 2 then a2 else a3

private lemma fin4LookupE_0 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupE a0 a1 a2 a3 0 = a0 := rfl
private lemma fin4LookupE_1 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupE a0 a1 a2 a3 1 = a1 := rfl
private lemma fin4LookupE_2 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupE a0 a1 a2 a3 2 = a2 := rfl
private lemma fin4LookupE_3 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupE a0 a1 a2 a3 3 = a3 := rfl

private lemma fin4_cases_ext (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  rcases m with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma card_fourCycle_total {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hC4 : IsFourCycle H)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) :
    (isolatingSet H g).card = totalIsoBound n d := by
  classical
  rcases hC4 with ⟨e, rfl⟩
  have hn4 : n + 1 = 4 := by
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_fin] using hcard.symm
  have hn3 : n = 3 := by omega
  let v0 := e 0
  let v1 := e 1
  let v2 := e 2
  let v3 := e 3
  have h01 : v0 ≠ v1 := fun h => absurd (e.injective h) (by decide)
  have h12 : v1 ≠ v2 := fun h => absurd (e.injective h) (by decide)
  have h23 : v2 ≠ v3 := fun h => absurd (e.injective h) (by decide)
  have h30 : v3 ≠ v0 := fun h => absurd (e.injective h) (by decide)
  have h02 : v0 ≠ v2 := fun h => absurd (e.injective h) (by decide)
  have h13 : v1 ≠ v3 := fun h => absurd (e.injective h) (by decide)
  -- Distinctness of the 4 edges
  have he01_12 : ({v0, v1} : Finset (Fin (n + 1))) ≠ {v1, v2} := by
    intro h
    have : v0 ∈ ({v1, v2} : Finset (Fin (n + 1))) := h ▸ Finset.mem_insert_self v0 {v1}
    simp [h01, h02] at this
  have he01_23 : ({v0, v1} : Finset (Fin (n + 1))) ≠ {v2, v3} := by
    intro h
    have : v0 ∈ ({v2, v3} : Finset (Fin (n + 1))) := h ▸ Finset.mem_insert_self v0 {v1}
    simp [h02, h30.symm] at this
  have he01_30 : ({v0, v1} : Finset (Fin (n + 1))) ≠ {v3, v0} := by
    intro h
    have : v1 ∈ ({v3, v0} : Finset (Fin (n + 1))) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v1)
    simp [h13, h01.symm] at this
  have he12_23 : ({v1, v2} : Finset (Fin (n + 1))) ≠ {v2, v3} := by
    intro h
    have : v1 ∈ ({v2, v3} : Finset (Fin (n + 1))) := h ▸ Finset.mem_insert_self v1 {v2}
    simp [h12, h13] at this
  have he12_30 : ({v1, v2} : Finset (Fin (n + 1))) ≠ {v3, v0} := by
    intro h
    have : v1 ∈ ({v3, v0} : Finset (Fin (n + 1))) := h ▸ Finset.mem_insert_self v1 {v2}
    simp [h13, h01.symm] at this
  have he23_30 : ({v2, v3} : Finset (Fin (n + 1))) ≠ {v3, v0} := by
    intro h
    have : v2 ∈ ({v3, v0} : Finset (Fin (n + 1))) := h ▸ Finset.mem_insert_self v2 {v3}
    simp [h23, h02.symm] at this
  -- Characterize isolation on `C_4 = K_{2,2}`: `w v0 ≠ w v2 ∧ w v1 ≠ w v3`
  have hiso_iff :
      ∀ w : Fin (n + 1) → Fin (d + 1),
        IsIsolating ({{v0, v1}, {v1, v2}, {v2, v3}, {v3, v0}} : Finset (Finset (Fin (n + 1)))) g w ↔
          w v0 ≠ w v2 ∧ w v1 ≠ w v3 := by
    intro w
    have hw01 : edgeWeight g w {v0, v1} = g (w v0) + g (w v1) := Finset.sum_pair h01
    have hw12 : edgeWeight g w {v1, v2} = g (w v1) + g (w v2) := Finset.sum_pair h12
    have hw23 : edgeWeight g w {v2, v3} = g (w v2) + g (w v3) := Finset.sum_pair h23
    have hw30 : edgeWeight g w {v3, v0} = g (w v3) + g (w v0) := Finset.sum_pair h30
    constructor
    · rintro ⟨f, ⟨hfM, hfle⟩, huniq⟩
      have hne02 : w v0 ≠ w v2 := by
        intro heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
        rcases hfM with rfl | rfl | rfl | rfl
        · apply he01_12.symm
          apply huniq {v1, v2}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw01, heq] at this; rw [hw12]; linarith
        · apply he01_12
          apply huniq {v0, v1}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw12, ← heq] at this; rw [hw01]; linarith
        · apply he23_30.symm
          apply huniq {v3, v0}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw23, ← heq] at this; rw [hw30]; linarith
        · apply he23_30
          apply huniq {v2, v3}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw30, heq] at this; rw [hw23]; linarith
      have hne13 : w v1 ≠ w v3 := by
        intro heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
        rcases hfM with rfl | rfl | rfl | rfl
        · apply he01_30.symm
          apply huniq {v3, v0}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw01, heq] at this; rw [hw30]; linarith
        · apply he12_23.symm
          apply huniq {v2, v3}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw12, heq] at this; rw [hw23]; linarith
        · apply he12_23
          apply huniq {v1, v2}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw23, ← heq] at this; rw [hw12]; linarith
        · apply he01_30
          apply huniq {v0, v1}
          refine ⟨by simp, fun h hh => ?_⟩
          have := hfle h hh
          rw [hw30, ← heq] at this; rw [hw01]; linarith
      exact ⟨hne02, hne13⟩
    · rintro ⟨hne02, hne13⟩
      rcases lt_or_gt_of_ne hne02 with h02lt | h20lt <;>
      rcases lt_or_gt_of_ne hne13 with h13lt | h31lt
      · have h02g := hg_mono h02lt
        have h13g := hg_mono h13lt
        refine ⟨{v0, v1}, ⟨by simp, fun f hf => ?_⟩, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> linarith [hw01, hw12, hw23, hw30]
        · have hfM := hf.1
          have hfle := hf.2 {v0, v1} (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
          rcases hfM with rfl | rfl | rfl | rfl
          · rfl
          · linarith [hw01, hw12]
          · linarith [hw01, hw23]
          · linarith [hw01, hw30]
      · have h02g := hg_mono h02lt
        have h31g := hg_mono h31lt
        refine ⟨{v3, v0}, ⟨by simp, fun f hf => ?_⟩, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> linarith [hw01, hw12, hw23, hw30]
        · have hfM := hf.1
          have hfle := hf.2 {v3, v0} (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
          rcases hfM with rfl | rfl | rfl | rfl
          · linarith [hw01, hw30]
          · linarith [hw12, hw30]
          · linarith [hw23, hw30]
          · rfl
      · have h20g := hg_mono h20lt
        have h13g := hg_mono h13lt
        refine ⟨{v1, v2}, ⟨by simp, fun f hf => ?_⟩, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> linarith [hw01, hw12, hw23, hw30]
        · have hfM := hf.1
          have hfle := hf.2 {v1, v2} (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
          rcases hfM with rfl | rfl | rfl | rfl
          · linarith [hw01, hw12]
          · rfl
          · linarith [hw23, hw12]
          · linarith [hw30, hw12]
      · have h20g := hg_mono h20lt
        have h31g := hg_mono h31lt
        refine ⟨{v2, v3}, ⟨by simp, fun f hf => ?_⟩, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> linarith [hw01, hw12, hw23, hw30]
        · have hfM := hf.1
          have hfle := hf.2 {v2, v3} (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hfM
          rcases hfM with rfl | rfl | rfl | rfl
          · linarith [hw01, hw23]
          · linarith [hw12, hw23]
          · rfl
          · linarith [hw30, hw23]
  -- Count `w` satisfying `w v0 ≠ w v2 ∧ w v1 ≠ w v3` via bijection to `offDiag × offDiag`
  let off : Finset (Fin (d + 1) × Fin (d + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  have hoff_card : off.card = (d + 1) * d := by
    have hdiag :
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter
          (fun p => p.1 = p.2)).card = d + 1 := by
      have hbij :
          ((Finset.univ ×ˢ Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter
            (fun p => p.1 = p.2)).card = (Finset.univ : Finset (Fin (d + 1))).card := by
        refine Finset.card_nbij' (fun p => p.1) (fun a => (a, a)) ?_ ?_ ?_ ?_
        · intro p _; simp
        · intro a _; simp
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter] at hp
          exact Prod.ext rfl hp.2
        · intro a _; rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ ×ˢ Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))))
      (p := fun p => p.1 = p.2)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hdiag] at htot
    have hoff_eq : off = (Finset.univ ×ˢ Finset.univ).filter (fun p => ¬ p.1 = p.2) := rfl
    rw [hoff_eq]
    have hmul : (d + 1) * (d + 1) = (d + 1) + (d + 1) * d := by ring
    omega
  have hbij :
      (isolatingSet ({{v0, v1}, {v1, v2}, {v2, v3}, {v3, v0}} : Finset (Finset (Fin (n + 1)))) g).card =
        (off ×ˢ off).card := by
    refine Finset.card_nbij'
      (fun w => ((w v0, w v2), (w v1, w v3)))
      (fun p k => fin4LookupE p.1.1 p.2.1 p.1.2 p.2.2 (e.symm k))
      ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, mem_isolatingSet_iff, hiso_iff] at hw
      simp only [Finset.mem_coe, Finset.mem_product, off, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hw
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, off, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      simp only [Finset.mem_coe, mem_isolatingSet_iff, hiso_iff]
      simp only [v0, v1, v2, v3, Equiv.symm_apply_apply,
        fin4LookupE_0, fin4LookupE_1, fin4LookupE_2, fin4LookupE_3]
      exact hp
    · intro w _
      funext k
      dsimp only
      have hk : e (e.symm k) = k := e.apply_symm_apply k
      rcases fin4_cases_ext (e.symm k) with hm | hm | hm | hm
      · rw [hm, fin4LookupE_0, ← hk, hm]
      · rw [hm, fin4LookupE_1, ← hk, hm]
      · rw [hm, fin4LookupE_2, ← hk, hm]
      · rw [hm, fin4LookupE_3, ← hk, hm]
    · intro p _
      simp only [v0, v1, v2, v3, Equiv.symm_apply_apply,
        fin4LookupE_0, fin4LookupE_1, fin4LookupE_2, fin4LookupE_3]
  rw [hbij, Finset.card_product, hoff_card, hn3]
  unfold totalIsoBound
  rw [show (3 + 1 : ℕ) = 4 from rfl, nicomachus_four_mul_sum_cubes]
  ring

theorem extremalClutters_attain_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hExt : IsExtremalClutter H)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet H g).card = totalIsoBound n d := by
  rcases hExt with rfl | rfl | hC4
  · exact card_singleton_total n d g hg_mono
  · exact card_coSingleton_total n d g hg_mono
  · exact card_fourCycle_total hC4 g hg_mono

end IsolationExtremals
