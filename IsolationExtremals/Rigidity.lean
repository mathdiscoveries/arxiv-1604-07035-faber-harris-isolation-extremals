/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IsolationExtremals.Defs
import IsolationExtremals.Charging
import IsolationExtremals.Extremals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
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
# Two-Layer Rigidity and All-d, General-Weight Equality Classification

Proves `isolation_equality_classification` (Part 1 Main Theorem):
for all `N = n + 1 ≥ 2`, `D = d + 1 ≥ 2`, nonempty hypergraph `H` on `Fin N`,
and strictly increasing positive `g : Fin D → ℝ`, equality
`|Z(H, D, g)| = N * ∑_{j=0}^{D-1} j^(N-1)` holds if and only if `minEdges H` is
`S_N`, `\bar{S}_N`, or (when `N = 4`) a relabeling of `C_4 = K_{2,2}`.
-/

@[expose] public section

namespace IsolationExtremals

/-! ### Part A: Layer-by-Layer Equality from Total Equality -/

private lemma mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p}
    {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma mem_isolatingSet_iff {n d : ℕ} {H : Finset (Finset (Fin n))} {g : Fin d → ℝ}
    {w : Fin n → Fin d} :
    w ∈ isolatingSet H g ↔ IsIsolating H g w := by
  unfold isolatingSet
  exact mem_filter_any.trans (and_iff_right (Finset.mem_univ w))

private def layerAtR (n d : ℕ) (j : Fin (d + 1)) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => (∀ i, j ≤ w i) ∧ (∃ i, w i = j))

private lemma layerAtR_card_eq_layerOne {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (g : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    let gj : Fin (d - j.val + 1) → ℝ :=
      fun a => g ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    (isolatingSet H g ∩ layerAtR n d j).card =
      (isolatingSet H gj ∩ layerOne n (d - j.val)).card := by
  classical
  intro gj
  refine Finset.card_nbij'
    (fun w i => ⟨(w i).val - j.val, by have := (w i).isLt; omega⟩)
    (fun w' i => ⟨(w' i).val + j.val, by have := (w' i).isLt; have := j.isLt; omega⟩)
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerAtR, layerOne,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨hw_iso, hge, ⟨i₀, hi₀⟩⟩
    have hwt : ∀ e, edgeWeight gj (fun i => ⟨(w i).val - j.val, by have := (w i).isLt; omega⟩) e =
        edgeWeight g w e := by
      intro e
      refine Finset.sum_congr rfl fun i _ => ?_
      change g ⟨(w i).val - j.val + j.val, _⟩ = g (w i)
      congr 1
      apply Fin.ext
      have hji : j.val ≤ (w i).val := hge i
      dsimp only
      omega
    refine ⟨?_, ⟨i₀, Fin.ext (by simp [hi₀])⟩⟩
    exact existsUnique_congr (fun e => by simp [IsMinEdge, hwt]) |>.mpr hw_iso
  · intro w' hw'
    simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerAtR, layerOne,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rcases hw' with ⟨hw'_iso, ⟨i₀, hi₀⟩⟩
    have hwt : ∀ e, edgeWeight g
        (fun i => ⟨(w' i).val + j.val, by have := (w' i).isLt; have := j.isLt; omega⟩) e =
        edgeWeight gj w' e := fun _ => rfl
    refine ⟨?_, fun i => by simp [Fin.le_def], ⟨i₀, Fin.ext (by simp [hi₀])⟩⟩
    exact existsUnique_congr (fun e => by simp [IsMinEdge, hwt]) |>.mpr hw'_iso
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, layerAtR, Finset.mem_filter, Finset.mem_univ,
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

private lemma card_eq_sum_layerAtR {n d : ℕ} (S : Finset (Fin (n + 1) → Fin (d + 1))) :
    S.card = ∑ j : Fin (d + 1), (S ∩ layerAtR n d j).card := by
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))))
        (fun j => S ∩ layerAtR n d j) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
    rcases h1.2 with ⟨i₁, hi₁⟩
    rcases h2.2 with ⟨i₂, hi₂⟩
    exact hne (le_antisymm (hi₂ ▸ h1.1 i₂) (hi₁ ▸ h2.1 i₁))
  have hunion : S = Finset.univ.biUnion (fun j => S ∩ layerAtR n d j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, layerAtR,
      Finset.mem_filter, true_and]
    constructor
    · intro hw
      obtain ⟨i₀, _, hmin⟩ :=
        (Finset.univ : Finset (Fin (n + 1))).exists_min_image w Finset.univ_nonempty
      exact ⟨w i₀, hw, fun i => hmin i (Finset.mem_univ i), ⟨i₀, rfl⟩⟩
    · rintro ⟨_, hw, _, _⟩
      exact hw
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion hdisj

private lemma sum_layerBound_eq_totalR (n d : ℕ) :
    ∑ j : Fin (d + 1), layerOneIsoBound n (d - j.val) = totalIsoBound n d := by
  simp only [layerOneIsoBound, totalIsoBound, ← Finset.mul_sum]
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

private lemma nat_sum_eq_implies_eq {α : Type*} [DecidableEq α] {s : Finset α}
    {f g : α → ℕ} (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  by_contra hne
  have hlt : f x < g x := lt_of_le_of_ne (hle x hx) hne
  have hlt_sum : ∑ y ∈ s, f y < ∑ y ∈ s, g y := by
    rw [← Finset.add_sum_erase s f hx, ← Finset.add_sum_erase s g hx]
    have hrest : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s.erase x, g y :=
      Finset.sum_le_sum fun y hy => hle y (Finset.mem_of_mem_erase hy)
    omega
  omega

private def wOf {n : ℕ} (S : Finset (Fin (n + 1))) : Fin (n + 1) → Fin 2 :=
  fun i => if i ∈ S then 0 else 1

private noncomputable def isoSets {n : ℕ}
    (C : Finset (Finset (Fin (n + 1)))) (g₂ : Fin 2 → ℝ) : Finset (Finset (Fin (n + 1))) :=
  open Classical in
  Finset.univ.filter (fun S => S.Nonempty ∧ IsIsolating C g₂ (wOf S))

private lemma mem_isoSets_iff {n : ℕ} {C : Finset (Finset (Fin (n + 1)))} {g₂ : Fin 2 → ℝ}
    {S : Finset (Fin (n + 1))} :
    S ∈ isoSets C g₂ ↔ S.Nonempty ∧ IsIsolating C g₂ (wOf S) := by
  unfold isoSets
  exact mem_filter_any.trans (and_iff_right (Finset.mem_univ S))

private lemma equality_forces_two_layers {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {C : Finset (Finset (Fin (n + 1)))} (hC_ne : C.Nonempty)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a)
    (heq : (isolatingSet C g).card = totalIsoBound n d) :
    let g₂ : Fin 2 → ℝ := fun a => g ⟨a.val + (d - 1), by have := a.isLt; omega⟩
    ¬ IsIsolating C g (fun _ => Fin.last d) ∧
      StrictMono g₂ ∧ (∀ a, 0 < g₂ a) ∧ (isoSets C g₂).card = n + 1 := by
  classical
  intro g₂
  have hle_j : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
      layerOneIsoBound n (d - j.val) ≤ (isolatingSet C g ∩ layerAtR n d j).card := by
    intro j _
    rw [layerAtR_card_eq_layerOne C g j]
    let gj : Fin (d - j.val + 1) → ℝ :=
      fun a => g ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    have hgj_mono : StrictMono gj := fun a b hab =>
      hg_mono (Fin.lt_def.mpr (by dsimp only; exact Nat.add_lt_add_right hab j.val))
    exact faber_harris_layerOne_bound C hC_ne gj hgj_mono (fun a => hg_pos _)
  have hsum_eq :
      ∑ j : Fin (d + 1), layerOneIsoBound n (d - j.val) =
        ∑ j : Fin (d + 1), (isolatingSet C g ∩ layerAtR n d j).card := by
    rw [sum_layerBound_eq_totalR, ← heq, card_eq_sum_layerAtR]
  have hall_eq := nat_sum_eq_implies_eq hle_j hsum_eq
  -- Layer `d`: all-`d` vector cannot isolate
  have hlast : ¬ IsIsolating C g (fun _ => Fin.last d) := by
    intro hiso
    have heq_last := hall_eq (Fin.last d) (Finset.mem_univ _)
    have hbound0 : layerOneIsoBound n (d - (Fin.last d).val) = 0 := by
      simp only [layerOneIsoBound, Fin.val_last, Nat.sub_self]
      rw [Nat.zero_pow (by omega), Nat.mul_zero]
    rw [hbound0] at heq_last
    have hmem : (fun _ : Fin (n + 1) => Fin.last d) ∈ isolatingSet C g ∩ layerAtR n d (Fin.last d) := by
      refine Finset.mem_inter.mpr ⟨mem_isolatingSet_iff.mpr hiso, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_rfl, ⟨0, rfl⟩⟩
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  -- Layer `d - 1`: `isoSets C g₂` has cardinality `n + 1`
  have hg₂_mono : StrictMono g₂ := fun a b hab =>
    hg_mono (Fin.lt_def.mpr (by dsimp only; exact Nat.add_lt_add_right hab (d - 1)))
  have hg₂_pos : ∀ a, 0 < g₂ a := fun a => hg_pos _
  let jd : Fin (d + 1) := ⟨d - 1, by omega⟩
  have hsub1 : d - jd.val = 1 := by simp only [jd]; omega
  have heq_jd := hall_eq jd (Finset.mem_univ _)
  rw [layerAtR_card_eq_layerOne C g jd] at heq_jd
  have hcard_l1 : (isolatingSet C g₂ ∩ layerOne n 1).card = n + 1 := by
    have hbound1 : layerOneIsoBound n (d - jd.val) = n + 1 := by
      rw [hsub1]; simp [layerOneIsoBound]
    rw [hbound1] at heq_jd
    -- Transport across `d - jd.val = 1`
    have hcast :
        (isolatingSet C g₂ ∩ layerOne n 1).card =
          (isolatingSet C (fun a : Fin (d - jd.val + 1) =>
              g ⟨a.val + jd.val, by have := a.isLt; have := jd.isLt; omega⟩) ∩
            layerOne n (d - jd.val)).card := by
      refine Finset.card_nbij'
        (fun w i => (w i).cast (by omega))
        (fun w i => (w i).cast (by omega))
        ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerOne, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw ⊢
        have hwt : ∀ e, edgeWeight
            (fun a : Fin (d - jd.val + 1) => g ⟨a.val + jd.val, by have := a.isLt; have := jd.isLt; omega⟩)
            (fun i => (w i).cast (by omega)) e = edgeWeight g₂ w e := by
          intro e
          refine Finset.sum_congr rfl fun i _ => rfl
        refine ⟨existsUnique_congr (fun e => by simp [IsMinEdge, hwt]) |>.mpr hw.1, ?_⟩
        rcases hw.2 with ⟨i, hi⟩
        exact ⟨i, Fin.ext (by simp [hi])⟩
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_inter, mem_isolatingSet_iff, layerOne, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw ⊢
        have hwt : ∀ e, edgeWeight g₂ (fun i => (w i).cast (by omega)) e =
            edgeWeight
              (fun a : Fin (d - jd.val + 1) => g ⟨a.val + jd.val, by have := a.isLt; have := jd.isLt; omega⟩)
              w e := by
          intro e
          refine Finset.sum_congr rfl fun i _ => rfl
        refine ⟨existsUnique_congr (fun e => by simp [IsMinEdge, hwt]) |>.mpr hw.1, ?_⟩
        rcases hw.2 with ⟨i, hi⟩
        exact ⟨i, Fin.ext (by simp [hi])⟩
      · intro w _; funext i; exact Fin.ext rfl
      · intro w _; funext i; exact Fin.ext rfl
    rw [hcast, ← heq_jd]
  have hbij_iso : (isoSets C g₂).card = (isolatingSet C g₂ ∩ layerOne n 1).card := by
    refine Finset.card_nbij'
      (fun S => wOf S)
      (fun w => Finset.univ.filter (fun i => w i = 0))
      ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, mem_isoSets_iff, mem_isolatingSet_iff, layerOne, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rcases hS with ⟨⟨i, hi⟩, hiso⟩
      exact ⟨hiso, ⟨i, by simp [wOf, hi]⟩⟩
    · intro w hw
      simp only [Finset.mem_coe, mem_isoSets_iff, mem_isolatingSet_iff, layerOne, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨hiso, ⟨i, hi⟩⟩
      have hw_eq : wOf (Finset.univ.filter (fun k => w k = 0)) = w := by
        funext k
        simp only [wOf, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hk : w k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hlt := (w k).isLt
          have hne0 : (w k).val ≠ 0 := fun h => hk (Fin.ext h)
          exact Fin.ext (by omega)
      refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, ?_⟩
      rwa [hw_eq]
    · intro S _
      ext k
      simp [wOf]
    · intro w _
      funext k
      simp only [wOf, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : w k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have hlt := (w k).isLt
        have hne0 : (w k).val ≠ 0 := fun h => hk (Fin.ext h)
        exact Fin.ext (by omega)
  exact ⟨hlast, hg₂_mono, hg₂_pos, hbij_iso.trans hcard_l1⟩

/-! ### Part B: Two-Level Weight Identity and Disjoint Isolating Families -/

private lemma edgeWeight_wOf {n : ℕ} (g₂ : Fin 2 → ℝ) (S f : Finset (Fin (n + 1))) :
    edgeWeight g₂ (wOf S) f =
      (f.card : ℝ) * g₂ 0 + ((f \ S).card : ℝ) * (g₂ 1 - g₂ 0) := by
  unfold edgeWeight
  rw [← Finset.sum_inter_add_sum_sdiff f S (fun i => g₂ (wOf S i))]
  have h1 : ∑ i ∈ f ∩ S, g₂ (wOf S i) = ((f ∩ S).card : ℝ) * g₂ 0 := by
    have hcongr : ∑ i ∈ f ∩ S, g₂ (wOf S i) = ∑ _i ∈ f ∩ S, g₂ 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [wOf, (Finset.mem_inter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ f \ S, g₂ (wOf S i) = ((f \ S).card : ℝ) * g₂ 1 := by
    have hcongr : ∑ i ∈ f \ S, g₂ (wOf S i) = ∑ _i ∈ f \ S, g₂ 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [wOf, (Finset.mem_sdiff.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((f ∩ S).card : ℝ) + ((f \ S).card : ℝ) = (f.card : ℝ) := by
    exact_mod_cast Finset.card_inter_add_card_sdiff f S
  rw [h1, h2, ← hcard]
  ring

/-- Pure `ℕ` algebraic core of the private `(k-1)`-set double count:
`k * (k - 1) ≤ t * (k - 1) + k * (t * (k - t))` for all `k ≥ 2, t ≥ 1`, with
equality if and only if `t = k`. -/
private lemma nat_degree_ineq {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    k * (k - 1) ≤ t * (k - 1) + k * (t * (k - t)) ∧
      (t * (k - 1) + k * (t * (k - t)) = k * (k - 1) → t = k) := by
  by_cases htk : t < k
  · have hstrict : k * (k - 1) < t * (k - 1) + k * (t * (k - t)) := by
      have hkt : 1 ≤ k - t := by omega
      have hkt_add : t + (k - t) = k := by omega
      have hle_kt : k ≤ k * t := Nat.le_mul_of_pos_right k (by omega)
      have h1 : k - 1 < k * t := by omega
      have h2 : (k - t) * (k - 1) < (k - t) * (k * t) :=
        Nat.mul_lt_mul_of_pos_left h1 hkt
      have hmul : (k - t) * (k * t) = k * (t * (k - t)) := by ring
      calc
        k * (k - 1) = (t + (k - t)) * (k - 1) := by rw [hkt_add]
        _ = t * (k - 1) + (k - t) * (k - 1) := Nat.add_mul _ _ _
        _ < t * (k - 1) + (k - t) * (k * t) := Nat.add_lt_add_left h2 _
        _ = t * (k - 1) + k * (t * (k - t)) := by rw [hmul]
    exact ⟨hstrict.le, fun heq => by omega⟩
  · by_cases heq_tk : t = k
    · subst heq_tk
      simp
    · have hgt : k < t := by omega
      have hstrict : k * (k - 1) < t * (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hgt (by omega)
      exact ⟨by omega, fun heq => by omega⟩

/-! ### Part C: 2-Regular 4-Edge Simple Graph on `Fin 4` is `C_4` -/

private def fin4LookupR {α : Type*} (a0 a1 a2 a3 : α) (m : Fin 4) : α :=
  if m = 0 then a0 else if m = 1 then a1 else if m = 2 then a2 else a3

private lemma fin4LookupR_0 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupR a0 a1 a2 a3 0 = a0 := rfl
private lemma fin4LookupR_1 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupR a0 a1 a2 a3 1 = a1 := rfl
private lemma fin4LookupR_2 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupR a0 a1 a2 a3 2 = a2 := rfl
private lemma fin4LookupR_3 {α : Type*} (a0 a1 a2 a3 : α) : fin4LookupR a0 a1 a2 a3 3 = a3 := rfl

private lemma fin4_cases_rig (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  rcases m with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma two_regular_four_isFourCycle
    {E : Finset (Finset (Fin 4))}
    (hcard4 : E.card = 4)
    (hunif : ∀ e ∈ E, e.card = 2)
    (hreg : ∀ v : Fin 4, (E.filter (fun e => v ∈ e)).card = 2) :
    IsFourCycle E := by
  classical
  -- Pick any edge `e₀ ∈ E`, write `e₀ = {a, b}` with `a ≠ b`.
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  rcases hE_ne with ⟨e₀, he₀⟩
  rcases Finset.card_eq_two.mp (hunif e₀ he₀) with ⟨a, b, hab, rfl⟩
  -- The remaining two vertices form `R = univ \ {a, b}` of card `2`, say `{c, d}`.
  have hR_card : ((Finset.univ : Finset (Fin 4)) \ {a, b}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  rcases Finset.card_eq_two.mp hR_card with ⟨c, d, hcd, hR_eq⟩
  have hca : c ≠ a := by
    have hc : c ∈ (Finset.univ : Finset (Fin 4)) \ {a, b} := by rw [hR_eq]; simp
    simp at hc; exact hc.1
  have hcb : c ≠ b := by
    have hc : c ∈ (Finset.univ : Finset (Fin 4)) \ {a, b} := by rw [hR_eq]; simp
    simp at hc; exact hc.2
  have hda : d ≠ a := by
    have hd : d ∈ (Finset.univ : Finset (Fin 4)) \ {a, b} := by rw [hR_eq]; simp
    simp at hd; exact hd.1
  have hdb : d ≠ b := by
    have hd : d ∈ (Finset.univ : Finset (Fin 4)) \ {a, b} := by rw [hR_eq]; simp
    simp at hd; exact hd.2
  have hcov : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hx : x ∈ ({a, b} : Finset (Fin 4))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hxR : x ∈ (Finset.univ : Finset (Fin 4)) \ {a, b} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hR_eq] at hxR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
      rcases hxR with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  -- Helper: any edge through `x` has the form `{x, y}` with `y ≠ x`
  have hedge_other : ∀ e ∈ E, ∀ x ∈ e, ∃ y, y ≠ x ∧ e = {x, y} := by
    intro e heE x hxe
    have hcard_er : (e.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxe, hunif e heE]
    rcases Finset.card_eq_one.mp hcard_er with ⟨y, hy⟩
    have hy_mem : y ∈ e.erase x := by rw [hy]; simp
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
    refine ⟨y, hyx, ?_⟩
    have hins : insert x (e.erase x) = e := Finset.insert_erase hxe
    rw [hy] at hins
    exact hins.symm
  -- Since `deg a = 2` and `{a, b} ∈ E`, `a` has a second edge `{a, y}` with `y ∈ {c, d}`.
  have ha_other : ∃ e₁ ∈ E, a ∈ e₁ ∧ e₁ ≠ {a, b} := by
    have hcard_er : ((E.filter (fun e => a ∈ e)).erase {a, b}).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀, by simp⟩), hreg a]
    rcases Finset.card_eq_one.mp hcard_er with ⟨e₁, he₁⟩
    have hm : e₁ ∈ (E.filter (fun e => a ∈ e)).erase {a, b} := by rw [he₁]; simp
    exact ⟨e₁, (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1,
      (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2, (Finset.mem_erase.mp hm).1⟩
  rcases ha_other with ⟨e₁, he₁E, ha₁, he₁ne⟩
  rcases hedge_other e₁ he₁E a ha₁ with ⟨y, hya, rfl⟩
  have hyb : y ≠ b := fun h => he₁ne (by rw [h])
  have hycd : y = c ∨ y = d := by
    rcases hcov y with rfl | rfl | rfl | rfl
    · exact (hya rfl).elim
    · exact (hyb rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Helper proving that once `{a, b}, {a, w} ∈ E` (with `{w, z} = {c, d}`), we get the 4-cycle
  -- `a - b - z - w - a`.
  have hbuild : ∀ w z : Fin 4,
      w ≠ a → w ≠ b → z ≠ a → z ≠ b → w ≠ z →
      (∀ x : Fin 4, x = a ∨ x = b ∨ x = z ∨ x = w) →
      ({a, w} : Finset (Fin 4)) ∈ E → IsFourCycle E := by
    intro w z hwa hwb hza hzb hwz hcov' hawE
    have hnot_az : ({a, z} : Finset (Fin 4)) ∉ E := by
      intro hazE
      have hsub : ({{a, b}, {a, w}, {a, z}} : Finset (Finset (Fin 4))) ⊆
          E.filter (fun e => a ∈ e) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
      have hne1 : ({a, b} : Finset (Fin 4)) ≠ {a, w} := fun h => by
        have : b ∈ ({a, w} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hab.symm, hwb.symm] at this
      have hne2 : ({a, b} : Finset (Fin 4)) ≠ {a, z} := fun h => by
        have : b ∈ ({a, z} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hab.symm, hzb.symm] at this
      have hne3 : ({a, w} : Finset (Fin 4)) ≠ {a, z} := fun h => by
        have : w ∈ ({a, z} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hwa, hwz] at this
      have hcard3 : ({{a, b}, {a, w}, {a, z}} : Finset (Finset (Fin 4))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
      have hle := Finset.card_le_card hsub
      rw [hcard3, hreg a] at hle
      omega
    -- Every edge through `z` must be `{z, b}` or `{z, w}` (since `{z, a} = {a, z} ∉ E`)!
    have hz_sub : E.filter (fun e => z ∈ e) ⊆ {{b, z}, {z, w}} := by
      intro e he
      have heE := (Finset.mem_filter.mp he).1
      have hze := (Finset.mem_filter.mp he).2
      rcases hedge_other e heE z hze with ⟨u, huz, rfl⟩
      rcases hcov' u with hu | hu | hu | hu
      · exfalso
        rw [hu, Finset.pair_comm z a] at heE
        exact hnot_az heE
      · rw [hu, Finset.pair_comm z b]; simp
      · exact (huz hu).elim
      · rw [hu]; simp
    have hbz_ne_zw : ({b, z} : Finset (Fin 4)) ≠ {z, w} := fun h => by
      have : b ∈ ({z, w} : Finset (Fin 4)) := by rw [← h]; simp
      simp [hzb.symm, hwb.symm] at this
    have hz_eq : E.filter (fun e => z ∈ e) = {{b, z}, {z, w}} := by
      refine Finset.eq_of_subset_of_card_le hz_sub ?_
      rw [hreg z, Finset.card_pair hbz_ne_zw]
    have hbzE : ({b, z} : Finset (Fin 4)) ∈ E :=
      (Finset.mem_filter.mp (hz_eq.symm ▸ Finset.mem_insert_self _ _)).1
    have hzwE : ({z, w} : Finset (Fin 4)) ∈ E :=
      (Finset.mem_filter.mp (hz_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    have hwaE : ({w, a} : Finset (Fin 4)) ∈ E := by
      rwa [Finset.pair_comm]
    -- Construct the bijection `φ : Fin 4 ≃ Fin 4` mapping `0 ↦ a, 1 ↦ b, 2 ↦ z, 3 ↦ w`
    let f : Fin 4 → Fin 4 := fin4LookupR a b z w
    have hf_inj : Function.Injective f := by
      intro i j hij
      rcases fin4_cases_rig i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases_rig j with rfl | rfl | rfl | rfl <;>
      simp only [f, fin4LookupR_0, fin4LookupR_1, fin4LookupR_2, fin4LookupR_3] at hij
      · rfl
      · exact (hab hij).elim
      · exact (hza hij.symm).elim
      · exact (hwa hij.symm).elim
      · exact (hab hij.symm).elim
      · rfl
      · exact (hzb hij.symm).elim
      · exact (hwb hij.symm).elim
      · exact (hza hij).elim
      · exact (hzb hij).elim
      · rfl
      · exact (hwz hij.symm).elim
      · exact (hwa hij).elim
      · exact (hwb hij).elim
      · exact (hwz hij).elim
      · rfl
    let φ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hφ0 : φ 0 = a := rfl
    have hφ1 : φ 1 = b := rfl
    have hφ2 : φ 2 = z := rfl
    have hφ3 : φ 3 = w := rfl
    have hsub4 : ({{φ 0, φ 1}, {φ 1, φ 2}, {φ 2, φ 3}, {φ 3, φ 0}} : Finset (Finset (Fin 4))) ⊆ E := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [hφ0, hφ1, hφ2, hφ3] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact he₀
      · exact hbzE
      · exact hzwE
      · exact hwaE
    have hcard_c4 : ({{a, b}, {b, z}, {z, w}, {w, a}} : Finset (Finset (Fin 4))).card = 4 := by
      have h12 : ({a, b} : Finset (Fin 4)) ≠ {b, z} := fun h => by
        have : a ∈ ({b, z} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hab, hza.symm] at this
      have h13 : ({a, b} : Finset (Fin 4)) ≠ {z, w} := fun h => by
        have : a ∈ ({z, w} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hza.symm, hwa.symm] at this
      have h14 : ({a, b} : Finset (Fin 4)) ≠ {w, a} := fun h => by
        have : b ∈ ({w, a} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hwb.symm, hab.symm] at this
      have h23 : ({b, z} : Finset (Fin 4)) ≠ {z, w} := hbz_ne_zw
      have h24 : ({b, z} : Finset (Fin 4)) ≠ {w, a} := fun h => by
        have : b ∈ ({w, a} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hwb.symm, hab.symm] at this
      have h34 : ({z, w} : Finset (Fin 4)) ≠ {w, a} := fun h => by
        have : z ∈ ({w, a} : Finset (Fin 4)) := by rw [← h]; simp
        simp [hwz.symm, hza] at this
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    have hφ_c4 : ({{φ 0, φ 1}, {φ 1, φ 2}, {φ 2, φ 3}, {φ 3, φ 0}} : Finset (Finset (Fin 4))).card = 4 := by
      rw [hφ0, hφ1, hφ2, hφ3]
      exact hcard_c4
    refine ⟨φ, (Finset.eq_of_subset_of_card_le hsub4 ?_).symm⟩
    rw [hcard4, hφ_c4]
  rcases hycd with hyc | hyd
  · rw [hyc] at he₁E
    exact hbuild c d hca hcb hda hdb hcd
      (fun x => by
        rcases hcov x with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))) he₁E
  · rw [hyd] at he₁E
    exact hbuild d c hda hdb hca hcb hcd.symm
      (fun x => by
        rcases hcov x with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))) he₁E

/-! ### Part D: Main Rigidity Proof (`isolation_equality_classification`) -/

private lemma rigidity_out_reach {n k : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hC_cl : IsClutter C) (hk_le : ∀ e ∈ C, k ≤ e.card)
    {g₂ : Fin 2 → ℝ} (ha_pos : 0 < g₂ 0) (hab_lt : g₂ 0 < g₂ 1)
    (hiso_eq_E : isoSets C g₂ = C.filter (fun e => e.card = k)) :
    ∀ e ∈ C.filter (fun e => e.card = k), ∀ y, y ∉ e →
      ∃ h ∈ C.filter (fun e => e.card = k), h ≠ e ∧ y ∈ h ∧ h ⊆ insert y e := by
  classical
  intro e heE y hye
  have heC := (Finset.mem_filter.mp heE).1
  have hek := (Finset.mem_filter.mp heE).2
  have hnot_iso : insert y e ∉ isoSets C g₂ := by
    rw [hiso_eq_E]
    intro hin
    have hc := (Finset.mem_filter.mp hin).2
    rw [Finset.card_insert_of_notMem hye, hek] at hc
    omega
  have hnot_iso' : ¬ IsIsolating C g₂ (wOf (insert y e)) := fun hiso =>
    hnot_iso (mem_isoSets_iff.mpr ⟨⟨y, Finset.mem_insert_self y e⟩, hiso⟩)
  have he_wt : edgeWeight g₂ (wOf (insert y e)) e = (k : ℝ) * g₂ 0 := by
    rw [edgeWeight_wOf g₂ (insert y e) e,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert y e),
      Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, hek]
  have he_min : IsMinEdge C g₂ (wOf (insert y e)) e := by
    refine ⟨heC, fun f hfC => ?_⟩
    rw [he_wt, edgeWeight_wOf g₂ (insert y e) f]
    have hkle : (k : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast hk_le f hfC
    have hnonneg : (0 : ℝ) ≤ ((f \ insert y e).card : ℝ) * (g₂ 1 - g₂ 0) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab_lt.le)
    have hmul : (k : ℝ) * g₂ 0 ≤ (f.card : ℝ) * g₂ 0 :=
      mul_le_mul_of_nonneg_right hkle ha_pos.le
    exact hmul.trans (le_add_of_nonneg_right hnonneg)
  have hex_other : ∃ h, IsMinEdge C g₂ (wOf (insert y e)) h ∧ h ≠ e := by
    by_contra hno
    push Not at hno
    exact hnot_iso' ⟨e, he_min, fun h hh => hno h hh⟩
  rcases hex_other with ⟨h, hh_min, hhe⟩
  have hwt_le : edgeWeight g₂ (wOf (insert y e)) h ≤ (k : ℝ) * g₂ 0 := by
    rw [← he_wt]; exact hh_min.2 e heC
  rw [edgeWeight_wOf g₂ (insert y e) h] at hwt_le
  have hhk_ge := hk_le h hh_min.1
  have hhk : h.card = k := by
    by_contra hne
    have hge : k + 1 ≤ h.card := by omega
    have hgeR : ((k : ℝ) + 1) ≤ (h.card : ℝ) := by exact_mod_cast hge
    have hnonneg : (0 : ℝ) ≤ ((h \ insert y e).card : ℝ) * (g₂ 1 - g₂ 0) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab_lt.le)
    have h1 : ((k : ℝ) + 1) * g₂ 0 ≤ (h.card : ℝ) * g₂ 0 :=
      mul_le_mul_of_nonneg_right hgeR ha_pos.le
    have h2 : (k : ℝ) * g₂ 0 < ((k : ℝ) + 1) * g₂ 0 := by
      rw [add_mul, one_mul]; exact lt_add_of_pos_right _ ha_pos
    exact not_lt_of_ge hwt_le (lt_of_lt_of_le h2 (h1.trans (le_add_of_nonneg_right hnonneg)))
  have hsdiff0 : (h \ insert y e).card = 0 := by
    by_contra hne0
    have hge1 : (1 : ℝ) ≤ ((h \ insert y e).card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne0)
    rw [hhk] at hwt_le
    have hpos_diff : 0 < g₂ 1 - g₂ 0 := sub_pos.mpr hab_lt
    have h1 : g₂ 1 - g₂ 0 ≤ ((h \ insert y e).card : ℝ) * (g₂ 1 - g₂ 0) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 hpos_diff.le
    exact not_lt_of_ge hwt_le (lt_of_lt_of_le (lt_add_of_pos_right _ hpos_diff) (add_le_add_right h1 _))
  have hsub : h ⊆ insert y e := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff0)
  have hyh : y ∈ h := by
    by_contra hny
    have hhe_sub : h ⊆ e := fun z hz => by
      rcases Finset.mem_insert.mp (hsub hz) with rfl | hze
      · exact (hny hz).elim
      · exact hze
    exact hhe (hC_cl h hh_min.1 e heC hhe_sub)
  exact ⟨h, Finset.mem_filter.mpr ⟨hh_min.1, hhk⟩, hhe, hyh, hsub⟩

private lemma rigidity_coS_of_k_eq_n {n k : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hC_cl : IsClutter C) (hk_le : ∀ e ∈ C, k ≤ e.card)
    (hE_ne : (C.filter (fun e => e.card = k)).Nonempty)
    (hm_eq : (C.filter (fun e => e.card = k)).card = n + 1)
    (hkn : k = n) :
    C = coSingletonHypergraph (n + 1) := by
  classical
  set E : Finset (Finset (Fin (n + 1))) := C.filter (fun e => e.card = k)
  have hEC : E ⊆ C := Finset.filter_subset _ _
  have hE_sub : E ⊆ coSingletonHypergraph (n + 1) := by
    intro e heE
    have hcomp_card : (Finset.univ \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ,
        Fintype.card_fin, (Finset.mem_filter.mp heE).2, hkn]
      omega
    rcases Finset.card_eq_one.mp hcomp_card with ⟨x, hx⟩
    have he_eq : e = Finset.univ.erase x := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hze hzx
        subst hzx
        have : z ∈ Finset.univ \ e := by rw [hx]; simp
        exact (Finset.mem_sdiff.mp this).2 hze
      · intro hzx
        by_contra hnze
        have : z ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnze⟩
        rw [hx, Finset.mem_singleton] at this
        exact hzx this
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, he_eq.symm⟩
  have hcoS_card : (coSingletonHypergraph (n + 1)).card = n + 1 := by
    rw [coSingletonHypergraph, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j heq_er
    dsimp only at heq_er
    by_contra hne
    have : i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← heq_er] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have hE_eq : E = coSingletonHypergraph (n + 1) :=
    Finset.eq_of_subset_of_card_le hE_sub (by rw [hm_eq, hcoS_card])
  have hC_eq_E : C = E := by
    refine Finset.Subset.antisymm (fun f hfC => ?_) hEC
    by_contra hf_not
    have hf_gt : n + 1 ≤ f.card := by
      have := hk_le f hfC
      have hne : f.card ≠ k := fun h => hf_not (Finset.mem_filter.mpr ⟨hfC, h⟩)
      omega
    have hf_univ : f = Finset.univ := Finset.eq_univ_of_card f (by
      have hle : f.card ≤ n + 1 := by simpa using Finset.card_le_univ f
      rw [Fintype.card_fin]; omega)
    rcases hE_ne with ⟨e₀, he₀⟩
    have heq_f : e₀ = f :=
      hC_cl e₀ (hEC he₀) f hfC (hf_univ.symm ▸ Finset.subset_univ e₀)
    exact hf_not (heq_f ▸ he₀)
  exact hC_eq_E.trans hE_eq

private lemma rigidity_k_ge_3 {n k : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hC_cl : IsClutter C) (hk_le : ∀ e ∈ C, k ≤ e.card) (hk_le_n : k ≤ n) (hk3 : 3 ≤ k)
    (hE_ne : (C.filter (fun e => e.card = k)).Nonempty)
    (hm_eq : (C.filter (fun e => e.card = k)).card = n + 1)
    (hall_deg_k : ∀ v, ((C.filter (fun e => e.card = k)).filter (fun f => v ∈ f)).card = k)
    (hex_del : ∀ e ∈ C.filter (fun e => e.card = k), ∀ x ∈ e,
      ∃ h ∈ C.filter (fun e => e.card = k), h ≠ e ∧ e.erase x ⊆ h)
    (hex_inter : ∀ e ∈ C.filter (fun e => e.card = k), ∀ h ∈ C.filter (fun e => e.card = k),
      h ≠ e → (e ∩ h).Nonempty → (e ∩ h).card = k - 1)
    (hout_reach : ∀ e ∈ C.filter (fun e => e.card = k), ∀ y, y ∉ e →
      ∃ h ∈ C.filter (fun e => e.card = k), h ≠ e ∧ y ∈ h ∧ h ⊆ insert y e) :
    IsExtremalClutter C := by
  classical
  set E : Finset (Finset (Fin (n + 1))) := C.filter (fun e => e.card = k)
  rcases hE_ne with ⟨e₀, he₀E⟩
  have he₀k := (Finset.mem_filter.mp he₀E).2
  have hcomp_le1 : (Finset.univ \ e₀).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
    have hy₁_not : y₁ ∉ e₀ := (Finset.mem_sdiff.mp hy₁).2
    have hy₂_not : y₂ ∉ e₀ := (Finset.mem_sdiff.mp hy₂).2
    rcases hout_reach e₀ he₀E y₁ hy₁_not with ⟨h₁, hh₁E, hh₁ne, hy₁h₁, hh₁sub⟩
    rcases hout_reach e₀ he₀E y₂ hy₂_not with ⟨h₂, hh₂E, hh₂ne, hy₂h₂, hh₂sub⟩
    by_contra hyne
    have hh₁k := (Finset.mem_filter.mp hh₁E).2
    have hh₂k := (Finset.mem_filter.mp hh₂E).2
    have h1_er_sub : h₁.erase y₁ ⊆ e₀ := fun z hz => by
      rcases Finset.mem_insert.mp (hh₁sub (Finset.mem_of_mem_erase hz)) with rfl | hze
      · exact ((Finset.mem_erase.mp hz).1 rfl).elim
      · exact hze
    have h2_er_sub : h₂.erase y₂ ⊆ e₀ := fun z hz => by
      rcases Finset.mem_insert.mp (hh₂sub (Finset.mem_of_mem_erase hz)) with rfl | hze
      · exact ((Finset.mem_erase.mp hz).1 rfl).elim
      · exact hze
    have hs1_card : (e₀ \ h₁.erase y₁).card = 1 := by
      rw [Finset.card_sdiff_of_subset h1_er_sub, Finset.card_erase_of_mem hy₁h₁, he₀k, hh₁k]
      omega
    have hs2_card : (e₀ \ h₂.erase y₂).card = 1 := by
      rw [Finset.card_sdiff_of_subset h2_er_sub, Finset.card_erase_of_mem hy₂h₂, he₀k, hh₂k]
      omega
    rcases Finset.card_eq_one.mp hs1_card with ⟨x₁, hx₁⟩
    rcases Finset.card_eq_one.mp hs2_card with ⟨x₂, hx₂⟩
    have h1_eq : h₁.erase y₁ = e₀.erase x₁ := by
      ext z
      constructor
      · intro hz
        refine Finset.mem_erase.mpr ⟨fun hzx => ?_, h1_er_sub hz⟩
        subst hzx
        exact (Finset.mem_sdiff.mp (hx₁.symm ▸ Finset.mem_singleton_self z)).2 hz
      · intro hz
        by_contra hnot
        have : z ∈ e₀ \ h₁.erase y₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz, hnot⟩
        rw [hx₁, Finset.mem_singleton] at this
        exact (Finset.mem_erase.mp hz).1 this
    have h2_eq : h₂.erase y₂ = e₀.erase x₂ := by
      ext z
      constructor
      · intro hz
        refine Finset.mem_erase.mpr ⟨fun hzx => ?_, h2_er_sub hz⟩
        subst hzx
        exact (Finset.mem_sdiff.mp (hx₂.symm ▸ Finset.mem_singleton_self z)).2 hz
      · intro hz
        by_contra hnot
        have : z ∈ e₀ \ h₂.erase y₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz, hnot⟩
        rw [hx₂, Finset.mem_singleton] at this
        exact (Finset.mem_erase.mp hz).1 this
    have hy₁_not_h₂ : y₁ ∉ h₂ := fun hm => by
      rcases Finset.mem_insert.mp (hh₂sub hm) with h | h
      · exact hyne h
      · exact hy₁_not h
    have hh12_ne : h₁ ≠ h₂ := fun heq => hy₁_not_h₂ (heq ▸ hy₁h₁)
    have hx₁e : x₁ ∈ e₀ := (Finset.mem_sdiff.mp (hx₁.symm ▸ Finset.mem_singleton_self x₁)).1
    have hrem_pos : 0 < ((e₀.erase x₁).erase x₂).card := by
      have h1 : (e₀.erase x₁).card = k - 1 := by rw [Finset.card_erase_of_mem hx₁e, he₀k]
      have h2 : ((e₀.erase x₁).erase x₂).card ≥ (e₀.erase x₁).card - 1 :=
        Finset.pred_card_le_card_erase
      omega
    rcases Finset.card_pos.mp hrem_pos with ⟨v, hv⟩
    have hv_h₁ : v ∈ h₁ :=
      Finset.mem_of_mem_erase (h1_eq.symm ▸ Finset.mem_of_mem_erase hv)
    have hv_h₂ : v ∈ h₂ := by
      have hvx₂ : v ≠ x₂ := (Finset.mem_erase.mp hv).1
      have hve₀ : v ∈ e₀ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
      exact Finset.mem_of_mem_erase (h2_eq.symm ▸ Finset.mem_erase.mpr ⟨hvx₂, hve₀⟩)
    have hinter_card := hex_inter h₁ hh₁E h₂ hh₂E hh12_ne.symm ⟨v, Finset.mem_inter.mpr ⟨hv_h₁, hv_h₂⟩⟩
    have hinter_sub : h₁ ∩ h₂ ⊆ (e₀.erase x₁).erase x₂ := by
      intro z hz
      have hz1 := (Finset.mem_inter.mp hz).1
      have hz2 := (Finset.mem_inter.mp hz).2
      have hzy₁ : z ≠ y₁ := fun h => hy₁_not_h₂ (h ▸ hz2)
      have hzy₂ : z ≠ y₂ := fun h => by
        subst h
        rcases Finset.mem_insert.mp (hh₁sub hz1) with h' | h'
        · exact hyne h'.symm
        · exact hy₂_not h'
      have hz_er1 : z ∈ e₀.erase x₁ := h1_eq ▸ Finset.mem_erase.mpr ⟨hzy₁, hz1⟩
      have hz_er2 : z ∈ e₀.erase x₂ := h2_eq ▸ Finset.mem_erase.mpr ⟨hzy₂, hz2⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_er2).1, hz_er1⟩
    have hx12_ne : x₁ ≠ x₂ := by
      intro hx12
      subst hx12
      have hvx₁ : v ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
      have hve₀ : v ∈ e₀ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
      let nbr : Fin (n + 1) → Finset (Fin (n + 1)) :=
        fun z => if hz : z ∈ e₀ then Classical.choose (hex_del e₀ he₀E z hz) else ∅
      have hnbr_spec : ∀ z ∈ e₀, nbr z ∈ E ∧ nbr z ≠ e₀ ∧ e₀.erase z ⊆ nbr z ∧ z ∉ nbr z := by
        intro z hz
        simp only [nbr, dif_pos hz]
        have hs := Classical.choose_spec (hex_del e₀ he₀E z hz)
        refine ⟨hs.1, hs.2.1, hs.2.2, fun hzin => ?_⟩
        have hesub : e₀ ⊆ Classical.choose (hex_del e₀ he₀E z hz) := fun u hu => by
          by_cases huz : u = z
          · exact huz.symm ▸ hzin
          · exact hs.2.2 (Finset.mem_erase.mpr ⟨huz, hu⟩)
        exact hs.2.1 (hC_cl e₀ (Finset.mem_filter.mp he₀E).1 _
          (Finset.mem_filter.mp hs.1).1 hesub).symm
      let R := (e₀.erase v).erase x₁
      let T := insert e₀ (insert h₁ (insert h₂ (R.image nbr)))
      have hT_sub : T ⊆ E.filter (fun f => v ∈ f) := by
        intro f hf
        simp only [T, Finset.mem_insert] at hf
        rcases hf with rfl | rfl | rfl | himg
        · exact Finset.mem_filter.mpr ⟨he₀E, hve₀⟩
        · exact Finset.mem_filter.mpr ⟨hh₁E, hv_h₁⟩
        · exact Finset.mem_filter.mpr ⟨hh₂E, hv_h₂⟩
        · rcases Finset.mem_image.mp himg with ⟨z, hz, rfl⟩
          have hzv : z ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hze : z ∈ e₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).2
          have hs := hnbr_spec z hze
          exact Finset.mem_filter.mpr ⟨hs.1, hs.2.2.1 (Finset.mem_erase.mpr ⟨hzv.symm, hve₀⟩)⟩
      have hx₁_not_h₁ : x₁ ∉ h₁ := fun hm => by
        have hne_y₁ : x₁ ≠ y₁ := fun h => hy₁_not (h ▸ hx₁e)
        have : x₁ ∈ e₀.erase x₁ := h1_eq ▸ Finset.mem_erase.mpr ⟨hne_y₁, hm⟩
        exact (Finset.mem_erase.mp this).1 rfl
      have hx₁_not_h₂ : x₁ ∉ h₂ := fun hm => by
        have hne_y₂ : x₁ ≠ y₂ := fun h => hy₂_not (h ▸ hx₁e)
        have : x₁ ∈ e₀.erase x₁ := h2_eq ▸ Finset.mem_erase.mpr ⟨hne_y₂, hm⟩
        exact (Finset.mem_erase.mp this).1 rfl
      have hnbr_has_x₁ : ∀ z ∈ R, x₁ ∈ nbr z := by
        intro z hz
        have hzx₁ : z ≠ x₁ := (Finset.mem_erase.mp hz).1
        have hze : z ∈ e₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).2
        exact (hnbr_spec z hze).2.2.1 (Finset.mem_erase.mpr ⟨hzx₁.symm, hx₁e⟩)
      have hnbr_inj : Set.InjOn nbr (↑R) := by
        intro z₁ hz₁ z₂ hz₂ heq_n
        have hz₁e : z₁ ∈ e₀ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hz₁))).2
        have hz₂e : z₂ ∈ e₀ :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hz₂))).2
        by_contra hne
        have : z₁ ∈ nbr z₂ := (hnbr_spec z₂ hz₂e).2.2.1 (Finset.mem_erase.mpr ⟨hne, hz₁e⟩)
        rw [← heq_n] at this
        exact (hnbr_spec z₁ hz₁e).2.2.2 this
      have hh₂_not : h₂ ∉ R.image nbr := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨z, hz, heq⟩
        exact hx₁_not_h₂ (heq ▸ hnbr_has_x₁ z hz)
      have hh₁_not : h₁ ∉ insert h₂ (R.image nbr) := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hh12_ne rfl
        · rcases Finset.mem_image.mp hm' with ⟨z, hz, heq⟩
          exact hx₁_not_h₁ (heq ▸ hnbr_has_x₁ z hz)
      have he₀_not : e₀ ∉ insert h₁ (insert h₂ (R.image nbr)) := by
        intro hm
        rcases Finset.mem_insert.mp hm with heq | hm1
        · exact hh₁ne heq.symm
        · rcases Finset.mem_insert.mp hm1 with heq | hm2
          · exact hh₂ne heq.symm
          · rcases Finset.mem_image.mp hm2 with ⟨z, hz, heq⟩
            exact (hnbr_spec z (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).2).2.1 heq
      have hR_card : R.card = k - 2 := by
        dsimp only [R]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvx₁.symm, hx₁e⟩),
          Finset.card_erase_of_mem hve₀, he₀k]
        omega
      have hT_card : T.card = k + 1 := by
        simp only [T]
        rw [Finset.card_insert_of_notMem he₀_not, Finset.card_insert_of_notMem hh₁_not,
          Finset.card_insert_of_notMem hh₂_not, Finset.card_image_of_injOn hnbr_inj, hR_card]
        omega
      have hle := Finset.card_le_card hT_sub
      have hdv : (E.filter (fun f => v ∈ f)).card = k := hall_deg_k v
      rw [hT_card, hdv] at hle
      omega
    have hx₂_in_er : x₂ ∈ e₀.erase x₁ :=
      Finset.mem_erase.mpr ⟨hx12_ne.symm,
        (Finset.mem_sdiff.mp (hx₂.symm ▸ Finset.mem_singleton_self x₂)).1⟩
    have hle_k2 : (h₁ ∩ h₂).card ≤ k - 2 := by
      have hle := Finset.card_le_card hinter_sub
      rw [Finset.card_erase_of_mem hx₂_in_er, Finset.card_erase_of_mem hx₁e, he₀k] at hle
      omega
    omega
  have hcomp_eq : (Finset.univ \ e₀).card = (n + 1) - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ e₀), Finset.card_univ,
      Fintype.card_fin, he₀k]
  have hkn : k = n := by omega
  exact Or.inr (Or.inl (rigidity_coS_of_k_eq_n hC_cl hk_le ⟨e₀, he₀E⟩ hm_eq hkn))

private lemma rigidity_k_eq_2 {n k : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hC_cl : IsClutter C) (hk_le : ∀ e ∈ C, k ≤ e.card) (hk_le_n : k ≤ n) (hk2 : k = 2)
    (hE_ne : (C.filter (fun e => e.card = k)).Nonempty)
    (hm_eq : (C.filter (fun e => e.card = k)).card = n + 1)
    (hall_deg_k : ∀ v, ((C.filter (fun e => e.card = k)).filter (fun f => v ∈ f)).card = k)
    (hout_reach : ∀ e ∈ C.filter (fun e => e.card = k), ∀ y, y ∉ e →
      ∃ h ∈ C.filter (fun e => e.card = k), h ≠ e ∧ y ∈ h ∧ h ⊆ insert y e) :
    IsExtremalClutter C := by
  classical
  set E : Finset (Finset (Fin (n + 1))) := C.filter (fun e => e.card = k)
  have hEC : E ⊆ C := Finset.filter_subset _ _
  rcases hE_ne with ⟨e₀, he₀E⟩
  have he₀k : e₀.card = 2 := by rw [(Finset.mem_filter.mp he₀E).2, hk2]
  rcases Finset.card_eq_two.mp he₀k with ⟨a, b, hab, rfl⟩
  have hout_sub :
      (Finset.univ \ ({a, b} : Finset (Fin (n + 1)))).card ≤ 2 := by
    let outSet := (Finset.univ : Finset (Fin (n + 1))) \ {a, b}
    let Ea := (E.filter (fun h => a ∈ h)).erase {a, b}
    let Eb := (E.filter (fun h => b ∈ h)).erase {a, b}
    have hEa_card : Ea.card = 1 := by
      dsimp only [Ea]
      have hda : (E.filter (fun h => a ∈ h)).card = k := hall_deg_k a
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀E, by simp⟩), hda, hk2]
    have hEb_card : Eb.card = 1 := by
      dsimp only [Eb]
      have hdb : (E.filter (fun h => b ∈ h)).card = k := hall_deg_k b
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he₀E, by simp⟩), hdb, hk2]
    have hy_ex : ∀ y ∈ outSet, ∃ h ∈ Ea ∪ Eb, y ∈ h := by
      intro y hy
      have hyn : y ∉ ({a, b} : Finset (Fin (n + 1))) := (Finset.mem_sdiff.mp hy).2
      rcases hout_reach {a, b} he₀E y hyn with ⟨h, hhE, hhne, hyh, hhsub⟩
      have hhk : h.card = 2 := by rw [(Finset.mem_filter.mp hhE).2, hk2]
      have her_card : (h.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyh, hhk]
      rcases Finset.card_eq_one.mp her_card with ⟨z, hz⟩
      have hzh : z ∈ h := Finset.mem_of_mem_erase (hz.symm ▸ Finset.mem_singleton_self z)
      have hzy : z ≠ y := (Finset.mem_erase.mp (hz.symm ▸ Finset.mem_singleton_self z)).1
      have hzab : z ∈ ({a, b} : Finset (Fin (n + 1))) := by
        rcases Finset.mem_insert.mp (hhsub hzh) with rfl | hmem
        · exact (hzy rfl).elim
        · exact hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzab
      rcases hzab with rfl | rfl
      · exact ⟨h, Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hhne, Finset.mem_filter.mpr ⟨hhE, hzh⟩⟩), hyh⟩
      · exact ⟨h, Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨hhne, Finset.mem_filter.mpr ⟨hhE, hzh⟩⟩), hyh⟩
    let φ : Fin (n + 1) → Finset (Fin (n + 1)) :=
      fun y => if hy : y ∈ outSet then Classical.choose (hy_ex y hy) else ∅
    have hφ_inj : Set.InjOn φ (↑outSet) := by
      intro y₁ hy₁ y₂ hy₂ heqφ
      have hy₁' : y₁ ∈ outSet := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ outSet := Finset.mem_coe.mp hy₂
      simp only [φ, dif_pos hy₁', dif_pos hy₂'] at heqφ
      let h := Classical.choose (hy_ex y₁ hy₁')
      have hs1 := Classical.choose_spec (hy_ex y₁ hy₁')
      have hs2 := Classical.choose_spec (hy_ex y₂ hy₂')
      have hy₁h : y₁ ∈ h := hs1.2
      have hy₂h : y₂ ∈ h := by dsimp only [h]; rw [heqφ]; exact hs2.2
      have hab_in_h : a ∈ h ∨ b ∈ h := by
        rcases Finset.mem_union.mp hs1.1 with hm | hm
        · exact Or.inl (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        · exact Or.inr (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
      have hhE : h ∈ E := by
        rcases Finset.mem_union.mp hs1.1 with hm | hm
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
      have hhk : h.card = 2 := by rw [(Finset.mem_filter.mp hhE).2, hk2]
      by_contra hyne
      rcases hab_in_h with ha_h | hb_h
      · have h1 : y₁ ≠ a := fun e => (Finset.mem_sdiff.mp hy₁').2 (by simp [e])
        have h2 : y₂ ≠ a := fun e => (Finset.mem_sdiff.mp hy₂').2 (by simp [e])
        have hsub3 : ({a, y₁, y₂} : Finset (Fin (n + 1))) ⊆ h := by
          intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({a, y₁, y₂} : Finset (Fin (n + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair hyne]
        have hle := Finset.card_le_card hsub3
        omega
      · have h1 : y₁ ≠ b := fun e => (Finset.mem_sdiff.mp hy₁').2 (by simp [e])
        have h2 : y₂ ≠ b := fun e => (Finset.mem_sdiff.mp hy₂').2 (by simp [e])
        have hsub3 : ({b, y₁, y₂} : Finset (Fin (n + 1))) ⊆ h := by
          intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({b, y₁, y₂} : Finset (Fin (n + 1))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]), Finset.card_pair hyne]
        have hle := Finset.card_le_card hsub3
        omega
    have hsub_u : outSet.image φ ⊆ Ea ∪ Eb := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
      simp only [φ, dif_pos hy]
      exact (Classical.choose_spec (hy_ex y hy)).1
    have hle := Finset.card_le_card hsub_u
    rw [Finset.card_image_of_injOn hφ_inj] at hle
    dsimp only [outSet] at hle
    have hu_le : (Ea ∪ Eb).card ≤ Ea.card + Eb.card := Finset.card_union_le Ea Eb
    omega
  have hcomp_eq : (Finset.univ \ ({a, b} : Finset (Fin (n + 1)))).card = (n + 1) - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  have hn_cases : n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl
  · exact Or.inr (Or.inl (rigidity_coS_of_k_eq_n hC_cl hk_le ⟨{a, b}, he₀E⟩ hm_eq hk2))
  · have hE_c4 : IsFourCycle E :=
      two_regular_four_isFourCycle hm_eq (fun e he => by rw [(Finset.mem_filter.mp he).2, hk2])
        (fun v => (hall_deg_k v).trans hk2)
    rcases hE_c4 with ⟨φ, hE_eq⟩
    have hC_eq_E : C = E := by
      refine Finset.Subset.antisymm (fun f hfC => ?_) hEC
      by_contra hf_not
      have hf_ge3 : 3 ≤ f.card := by
        have := hk_le f hfC
        have hne : f.card ≠ k := fun h => hf_not (Finset.mem_filter.mpr ⟨hfC, h⟩)
        omega
      have hhit : ∃ e ∈ E, e ⊆ f := by
        by_cases h0 : φ 0 ∈ f
        · by_cases h1 : φ 1 ∈ f
          · exact ⟨{φ 0, φ 1}, by rw [hE_eq]; simp, by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
          · have h3 : φ 3 ∈ f := by
              by_contra h3
              have hsub2 : f ⊆ ({φ 0, φ 2} : Finset (Fin 4)) := by
                intro z hz
                have h := φ.apply_symm_apply z
                rcases fin4_cases_rig (φ.symm z) with hm | hm | hm | hm <;> rw [hm] at h
                · simp [← h]
                · exact (h1 (h.symm ▸ hz)).elim
                · simp [← h]
                · exact (h3 (h.symm ▸ hz)).elim
              have hle := Finset.card_le_card hsub2
              have hc2 : ({φ 0, φ 2} : Finset (Fin 4)).card ≤ 2 :=
                (Finset.card_insert_le _ _).trans (by simp)
              omega
            exact ⟨{φ 3, φ 0}, by rw [hE_eq]; simp, by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
        · have h1 : φ 1 ∈ f := by
            by_contra h1
            have hsub2 : f ⊆ ({φ 2, φ 3} : Finset (Fin 4)) := by
              intro z hz
              have h := φ.apply_symm_apply z
              rcases fin4_cases_rig (φ.symm z) with hm | hm | hm | hm <;> rw [hm] at h
              · exact (h0 (h.symm ▸ hz)).elim
              · exact (h1 (h.symm ▸ hz)).elim
              · simp [← h]
              · simp [← h]
            have hle := Finset.card_le_card hsub2
            have hc2 : ({φ 2, φ 3} : Finset (Fin 4)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            omega
          have h2 : φ 2 ∈ f := by
            by_contra h2
            have hsub2 : f ⊆ ({φ 1, φ 3} : Finset (Fin 4)) := by
              intro z hz
              have h := φ.apply_symm_apply z
              rcases fin4_cases_rig (φ.symm z) with hm | hm | hm | hm <;> rw [hm] at h
              · exact (h0 (h.symm ▸ hz)).elim
              · simp [← h]
              · exact (h2 (h.symm ▸ hz)).elim
              · simp [← h]
            have hle := Finset.card_le_card hsub2
            have hc2 : ({φ 1, φ 3} : Finset (Fin 4)).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            omega
          exact ⟨{φ 1, φ 2}, by rw [hE_eq]; simp, by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption⟩
      rcases hhit with ⟨e, heE, hef⟩
      have heq_ef : e = f := hC_cl e (hEC heE) f hfC hef
      exact hf_not (heq_ef ▸ heE)
    exact Or.inr (Or.inr ⟨φ, hC_eq_E.trans hE_eq⟩)

private lemma necessity_clutter {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {C : Finset (Finset (Fin (n + 1)))} (hC_ne : C.Nonempty) (hC_cl : IsClutter C)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a)
    (heq : (isolatingSet C g).card = totalIsoBound n d) :
    IsExtremalClutter C := by
  classical
  have htwo := equality_forces_two_layers hn hd hC_ne hg_mono hg_pos heq
  let g₂ : Fin 2 → ℝ := fun a => g ⟨a.val + (d - 1), by have := a.isLt; omega⟩
  have hlast_not : ¬ IsIsolating C g (fun _ => Fin.last d) := htwo.1
  have hg₂_mono : StrictMono g₂ := htwo.2.1
  have hg₂_pos : ∀ a, 0 < g₂ a := htwo.2.2.1
  have hiso_card : (isoSets C g₂).card = n + 1 := htwo.2.2.2
  have ha_pos : 0 < g₂ 0 := hg₂_pos 0
  have hab_lt : g₂ 0 < g₂ 1 := hg₂_mono (by decide : (0 : Fin 2) < 1)
  -- Minimum edge size `k` and family `E` of minimum-size edges
  let k : ℕ := (C.image Finset.card).min' (hC_ne.image Finset.card)
  have hk_le : ∀ e ∈ C, k ≤ e.card := fun e he =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  let E : Finset (Finset (Fin (n + 1))) := C.filter (fun e => e.card = k)
  have hE_ne : E.Nonempty := by
    have hk_mem := Finset.min'_mem (C.image Finset.card) (hC_ne.image Finset.card)
    rcases Finset.mem_image.mp hk_mem with ⟨e, heC, hek⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨heC, hek⟩⟩
  have hEC : E ⊆ C := Finset.filter_subset _ _
  -- Layer `d` tie forces `2 ≤ E.card`, hence `1 ≤ k` and `k ≤ n`
  have hm_ge2 : 2 ≤ E.card := by
    by_contra hlt
    have hm1 : E.card = 1 := by
      have hpos := Finset.card_pos.mpr hE_ne
      omega
    rcases Finset.card_eq_one.mp hm1 with ⟨e₀, hE_eq⟩
    have he₀E : e₀ ∈ E := by rw [hE_eq]; simp
    have he₀C : e₀ ∈ C := (Finset.mem_filter.mp he₀E).1
    have he₀k : e₀.card = k := (Finset.mem_filter.mp he₀E).2
    apply hlast_not
    refine ⟨e₀, ⟨he₀C, fun f hfC => ?_⟩, fun f hf => ?_⟩
    · simp only [edgeWeight, Finset.sum_const, nsmul_eq_mul]
      have hkle : (k : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast hk_le f hfC
      rw [he₀k]
      exact mul_le_mul_of_nonneg_right hkle (hg_pos (Fin.last d)).le
    · have hle := hf.2 e₀ he₀C
      simp only [edgeWeight, Finset.sum_const, nsmul_eq_mul] at hle
      have hfle : (f.card : ℝ) ≤ (e₀.card : ℝ) :=
        le_of_mul_le_mul_right hle (hg_pos (Fin.last d))
      have hfk : f.card = k := le_antisymm (by exact_mod_cast (he₀k ▸ hfle)) (hk_le f hf.1)
      have hfE : f ∈ E := Finset.mem_filter.mpr ⟨hf.1, hfk⟩
      rw [hE_eq] at hfE
      exact Finset.mem_singleton.mp hfE
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hE_sub : E ⊆ {∅} := by
      intro e he
      have hc : e.card = 0 := by rw [(Finset.mem_filter.mp he).2, hk_eq0]
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hc)
    have hle := Finset.card_le_card hE_sub
    rw [Finset.card_singleton] at hle
    omega
  have hk_le_n : k ≤ n := by
    by_contra hgt
    have hk_univ : k = n + 1 := by
      rcases hE_ne with ⟨e, he⟩
      have hle : e.card ≤ n + 1 := by simpa using Finset.card_le_univ e
      rw [(Finset.mem_filter.mp he).2] at hle
      omega
    have hE_sub : E ⊆ {Finset.univ} := by
      intro e he
      have hc : e.card = n + 1 := by rw [(Finset.mem_filter.mp he).2, hk_univ]
      exact Finset.mem_singleton.mpr (Finset.eq_univ_of_card e (by simpa using hc))
    have hle := Finset.card_le_card hE_sub
    rw [Finset.card_singleton] at hle
    omega
  -- Vertex degrees `deg v` in `E`, unused vertices `U`, used vertices `Vpos`
  let deg : Fin (n + 1) → ℕ := fun v => (E.filter (fun e => v ∈ e)).card
  let U : Finset (Fin (n + 1)) := Finset.univ.filter (fun v => deg v = 0)
  let Vpos : Finset (Fin (n + 1)) := Finset.univ.filter (fun v => 0 < deg v)
  have hUV_card : Vpos.card + U.card = n + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun v => deg v = 0)
    have hU_eq : U = Finset.univ.filter (fun v => deg v = 0) := rfl
    have hV_eq : Vpos = Finset.univ.filter (fun v => ¬ deg v = 0) := by
      ext v; simp [Vpos, Nat.pos_iff_ne_zero]
    rw [← hU_eq, ← hV_eq, Finset.card_univ, Fintype.card_fin] at h
    omega
  -- Family `A₁ := E` (card `m`, sets of size `k`): every `e ∈ E` isolates `C`
  have hE_sub_iso : E ⊆ isoSets C g₂ := by
    intro e heE
    have heC := (Finset.mem_filter.mp heE).1
    have hek := (Finset.mem_filter.mp heE).2
    refine mem_isoSets_iff.mpr ⟨Finset.card_pos.mp (by omega), ⟨e, ?_, ?_⟩⟩
    · refine ⟨heC, fun f hfC => ?_⟩
      rw [edgeWeight_wOf g₂ e e, edgeWeight_wOf g₂ e f, Finset.sdiff_self, Finset.card_empty,
        Nat.cast_zero, zero_mul, add_zero]
      have hkle : (k : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast hk_le f hfC
      have hnonneg : (0 : ℝ) ≤ ((f \ e).card : ℝ) * (g₂ 1 - g₂ 0) := by
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [hek]
      nlinarith
    · intro f hf
      by_contra hfne
      have hle := hf.2 e heC
      rw [edgeWeight_wOf g₂ e e, edgeWeight_wOf g₂ e f, Finset.sdiff_self, Finset.card_empty,
        Nat.cast_zero, zero_mul, add_zero, hek] at hle
      have hfk_ge := hk_le f hf.1
      by_cases hfk : f.card = k
      · have hnsub : ¬ f ⊆ e := fun hsub => hfne (hC_cl f hf.1 e heC hsub)
        have hsdiff_pos : 1 ≤ (f \ e).card :=
          Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsub)
        have h1 : (1 : ℝ) ≤ ((f \ e).card : ℝ) := by exact_mod_cast hsdiff_pos
        rw [hfk] at hle
        nlinarith
      · have hf_gt : k + 1 ≤ f.card := by omega
        have hf_gtR : ((k : ℝ) + 1) ≤ (f.card : ℝ) := by exact_mod_cast hf_gt
        have hnonneg : (0 : ℝ) ≤ ((f \ e).card : ℝ) * (g₂ 1 - g₂ 0) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        nlinarith
  -- Family `A₂ := (E ×ˢ U).image (fun p => insert p.2 p.1)` (card `m * q`, sets of size `k + 1`)
  let A₂ : Finset (Finset (Fin (n + 1))) := (E ×ˢ U).image (fun p => insert p.2 p.1)
  have hA₂_card : A₂.card = E.card * U.card := by
    rw [← Finset.card_product]
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    simp only [Finset.mem_coe, Finset.mem_product] at hp hq
    have hp_not : p.2 ∉ p.1 := fun hmem => by
      have hpos : 0 < deg p.2 := Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hp.1, hmem⟩⟩
      have h0 : deg p.2 = 0 := (Finset.mem_filter.mp hp.2).2
      omega
    have hq_not : q.2 ∉ q.1 := fun hmem => by
      have hpos : 0 < deg q.2 := Finset.card_pos.mpr ⟨q.1, Finset.mem_filter.mpr ⟨hq.1, hmem⟩⟩
      have h0 : deg q.2 = 0 := (Finset.mem_filter.mp hq.2).2
      omega
    have hp2_mem : p.2 ∈ insert q.2 q.1 := heq ▸ Finset.mem_insert_self p.2 p.1
    rcases Finset.mem_insert.mp hp2_mem with h2 | h2
    · have h1 : p.1 = q.1 := by
        have := congrArg (fun s => s.erase p.2) heq
        rw [Finset.erase_insert hp_not, h2, Finset.erase_insert hq_not] at this
        exact this
      exact Prod.ext h1 h2
    · exfalso
      have hpos : 0 < deg p.2 := Finset.card_pos.mpr ⟨q.1, Finset.mem_filter.mpr ⟨hq.1, h2⟩⟩
      have h0 : deg p.2 = 0 := (Finset.mem_filter.mp hp.2).2
      omega
  have hA₂_sizes : ∀ S ∈ A₂, S.card = k + 1 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨e, x⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨heE, hxU⟩
    have hx_not : x ∉ e := fun hxe => by
      have hpos : 0 < deg x := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hxe⟩⟩
      have h0 : deg x = 0 := (Finset.mem_filter.mp hxU).2
      omega
    rw [Finset.card_insert_of_notMem hx_not, (Finset.mem_filter.mp heE).2]
  have hA₂_sub_iso : A₂ ⊆ isoSets C g₂ := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨⟨e, x⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨heE, hxU⟩
    have heC := (Finset.mem_filter.mp heE).1
    have hek := (Finset.mem_filter.mp heE).2
    have hx0 : deg x = 0 := (Finset.mem_filter.mp hxU).2
    have hes : e \ insert x e = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert x e)
    refine mem_isoSets_iff.mpr ⟨⟨x, Finset.mem_insert_self x e⟩, ⟨e, ?_, ?_⟩⟩
    · refine ⟨heC, fun f hfC => ?_⟩
      rw [edgeWeight_wOf g₂ (insert x e) e, edgeWeight_wOf g₂ (insert x e) f, hes,
        Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, hek]
      have hkle : (k : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast hk_le f hfC
      have hnonneg : (0 : ℝ) ≤ ((f \ insert x e).card : ℝ) * (g₂ 1 - g₂ 0) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    · intro f hf
      by_contra hfne
      have hle := hf.2 e heC
      rw [edgeWeight_wOf g₂ (insert x e) e, edgeWeight_wOf g₂ (insert x e) f, hes,
        Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, hek] at hle
      have hfk_ge := hk_le f hf.1
      by_cases hfk : f.card = k
      · have hfE : f ∈ E := Finset.mem_filter.mpr ⟨hf.1, hfk⟩
        have hx_not_f : x ∉ f := fun hxf => by
          have hpos : 0 < deg x := Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfE, hxf⟩⟩
          omega
        have hnsub : ¬ f ⊆ insert x e := fun hsub => by
          have hfe : f ⊆ e := fun v hvf => by
            rcases Finset.mem_insert.mp (hsub hvf) with rfl | hve
            · exact (hx_not_f hvf).elim
            · exact hve
          exact hfne (hC_cl f hf.1 e heC hfe)
        have hsdiff_pos : 1 ≤ (f \ insert x e).card :=
          Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hnsub)
        have h1 : (1 : ℝ) ≤ ((f \ insert x e).card : ℝ) := by exact_mod_cast hsdiff_pos
        rw [hfk] at hle
        nlinarith
      · have hf_gt : k + 1 ≤ f.card := by omega
        have hf_gtR : ((k : ℝ) + 1) ≤ (f.card : ℝ) := by exact_mod_cast hf_gt
        have hnonneg : (0 : ℝ) ≤ ((f \ insert x e).card : ℝ) * (g₂ 1 - g₂ 0) :=
          mul_nonneg (Nat.cast_nonneg _) (by linarith)
        nlinarith
  have hdisj_12 : Disjoint E A₂ := by
    refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
    have hc1 := (Finset.mem_filter.mp hS1).2
    have hc2 := hA₂_sizes S hS2
    omega
  -- Split: `k = 1` vs `2 ≤ k`
  by_cases hk1 : k = 1
  · -- Case `k = 1`: forces `q = 0`, `E = S_{n+1}`, and `C = S_{n+1}`
    have hsum_deg : ∑ v : Fin (n + 1), deg v = E.card := by
      have h1 : ∑ v : Fin (n + 1), deg v = ∑ e ∈ E, e.card := by
        simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      have hcongr : ∑ e ∈ E, e.card = ∑ _e ∈ E, 1 :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2, hk1]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hdeg_le1 : ∀ v : Fin (n + 1), deg v ≤ 1 := by
      intro v
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
      have he₁E := (Finset.mem_filter.mp he₁).1
      have hv₁ := (Finset.mem_filter.mp he₁).2
      have he₂E := (Finset.mem_filter.mp he₂).1
      have hv₂ := (Finset.mem_filter.mp he₂).2
      have h1 : e₁ = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₁, fun x hx => by
        by_contra hne
        have hge2 : 2 ≤ e₁.card := Finset.one_lt_card.mpr ⟨x, hx, v, hv₁, hne⟩
        have := (Finset.mem_filter.mp he₁E).2
        omega⟩
      have h2 : e₂ = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₂, fun x hx => by
        by_contra hne
        have hge2 : 2 ≤ e₂.card := Finset.one_lt_card.mpr ⟨x, hx, v, hv₂, hne⟩
        have := (Finset.mem_filter.mp he₂E).2
        omega⟩
      rw [h1, h2]
    have hVpos_eq_E : Vpos.card = E.card := by
      have h1 : ∑ v : Fin (n + 1), deg v = ∑ v ∈ Vpos, deg v := by
        refine (Finset.sum_subset (Finset.subset_univ Vpos) fun v _ hv => ?_).symm
        simp only [Vpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
        exact hv
      rw [h1] at hsum_deg
      have hcongr : ∑ v ∈ Vpos, deg v = ∑ _v ∈ Vpos, 1 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hpos : 0 < deg v := (Finset.mem_filter.mp hv).2
        have hle := hdeg_le1 v
        omega
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one] at hsum_deg
      exact hsum_deg
    have hcard_le : E.card + E.card * U.card ≤ n + 1 := by
      have hsub : E ∪ A₂ ⊆ isoSets C g₂ := Finset.union_subset hE_sub_iso hA₂_sub_iso
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_12, hA₂_card, hiso_card] at hle
      exact hle
    have hU0 : U.card = 0 := by nlinarith
    have hEm : E.card = n + 1 := by omega
    have hE_sub_S : E ⊆ singletonHypergraph (n + 1) := by
      intro e heE
      have hc : e.card = 1 := by rw [(Finset.mem_filter.mp heE).2, hk1]
      rcases Finset.card_eq_one.mp hc with ⟨v, rfl⟩
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hS_card : (singletonHypergraph (n + 1)).card = n + 1 := by
      rw [singletonHypergraph, Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_fin]
    have hE_eq_S : E = singletonHypergraph (n + 1) :=
      Finset.eq_of_subset_of_card_le hE_sub_S (by omega)
    have hC_eq_E : C = E := by
      refine Finset.Subset.antisymm (fun f hfC => ?_) hEC
      by_contra hf_not
      have hf_pos : 1 ≤ f.card := by have := hk_le f hfC; omega
      rcases Finset.card_pos.mp hf_pos with ⟨v, hvf⟩
      have hv_mem : ({v} : Finset (Fin (n + 1))) ∈ C :=
        hEC (hE_eq_S.symm ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      have hsub : ({v} : Finset (Fin (n + 1))) ⊆ f := Finset.singleton_subset_iff.mpr hvf
      have heq_f : ({v} : Finset (Fin (n + 1))) = f := hC_cl {v} hv_mem f hfC hsub
      rw [← heq_f] at hf_not
      exact hf_not (hE_eq_S.symm ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    exact Or.inl (hC_eq_E.trans hE_eq_S)
  · -- Case `2 ≤ k`: private `(k - 1)`-sets + double count + exchange-neighbor rigidity
    have hk_ge2 : 2 ≤ k := by omega
    let A₃ : Finset (Finset (Fin (n + 1))) :=
      (Finset.univ.powersetCard (k - 1)).filter (fun S => (E.filter (fun e => S ⊆ e)).card = 1)
    have hA₃_sub_iso : A₃ ⊆ isoSets C g₂ := by
      intro S hS
      simp only [A₃, Finset.mem_filter, Finset.mem_powersetCard] at hS
      rcases hS with ⟨⟨_, hScard⟩, huniqE⟩
      rcases Finset.card_eq_one.mp huniqE with ⟨e, hEfilt⟩
      have heE : e ∈ E := (Finset.mem_filter.mp (hEfilt.symm ▸ Finset.mem_singleton_self e)).1
      have hSe : S ⊆ e := (Finset.mem_filter.mp (hEfilt.symm ▸ Finset.mem_singleton_self e)).2
      have heC : e ∈ C := (Finset.mem_filter.mp heE).1
      have hek : e.card = k := (Finset.mem_filter.mp heE).2
      have hes_card : (e \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSe, hek, hScard]; omega
      have hwt_e : edgeWeight g₂ (wOf S) e = (k : ℝ) * g₂ 0 + (g₂ 1 - g₂ 0) := by
        rw [edgeWeight_wOf g₂ S e, hek, hes_card, Nat.cast_one, one_mul]
      have hstrict : ∀ f ∈ C, f ≠ e → edgeWeight g₂ (wOf S) e < edgeWeight g₂ (wOf S) f := by
        intro f hfC hfne
        rw [hwt_e, edgeWeight_wOf g₂ S f]
        have hfk_ge := hk_le f hfC
        by_cases hfk : f.card = k
        · have hfE : f ∈ E := Finset.mem_filter.mpr ⟨hfC, hfk⟩
          have hnSf : ¬ S ⊆ f := fun hSf => by
            have hf_in : f ∈ E.filter (fun h => S ⊆ h) := Finset.mem_filter.mpr ⟨hfE, hSf⟩
            rw [hEfilt, Finset.mem_singleton] at hf_in
            exact hfne hf_in
          have hinter_lt : (f ∩ S).card < S.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_right, fun h => hnSf (h ▸ Finset.inter_subset_left)⟩)
          have hadd := Finset.card_inter_add_card_sdiff f S
          have hsdiff_ge2 : 2 ≤ (f \ S).card := by omega
          have hsdiff_ge2R : (2 : ℝ) ≤ ((f \ S).card : ℝ) := by exact_mod_cast hsdiff_ge2
          rw [hfk]
          nlinarith
        · have hf_ge : k + 1 ≤ f.card := by omega
          have hinter_le : (f ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
          have hadd := Finset.card_inter_add_card_sdiff f S
          have hsdiff_ge2 : 2 ≤ (f \ S).card := by omega
          have hf_geR : ((k : ℝ) + 1) ≤ (f.card : ℝ) := by exact_mod_cast hf_ge
          have hsdiff_ge2R : (2 : ℝ) ≤ ((f \ S).card : ℝ) := by exact_mod_cast hsdiff_ge2
          nlinarith
      refine mem_isoSets_iff.mpr ⟨Finset.card_pos.mp (by omega), ⟨e, ?_, ?_⟩⟩
      · refine ⟨heC, fun f hfC => ?_⟩
        by_cases hfe : f = e
        · subst hfe; exact le_rfl
        · exact (hstrict f hfC hfe).le
      · intro f hf
        by_contra hfne
        have hlt := hstrict f hf.1 hfne
        have hle := hf.2 e heC
        linarith
    have hdisj_13 : Disjoint E A₃ := by
      refine Finset.disjoint_left.mpr fun S hS1 hS3 => ?_
      have hc1 := (Finset.mem_filter.mp hS1).2
      have hc3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS3).1).2
      omega
    have hdisj_23 : Disjoint A₂ A₃ := by
      refine Finset.disjoint_left.mpr fun S hS2 hS3 => ?_
      have hc2 := hA₂_sizes S hS2
      have hc3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS3).1).2
      omega
    have hdisj_12_3 : Disjoint (E ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩
    have hiso_ge_sum : E.card + E.card * U.card + A₃.card ≤ n + 1 := by
      have hsub : E ∪ A₂ ∪ A₃ ⊆ isoSets C g₂ :=
        Finset.union_subset (Finset.union_subset hE_sub_iso hA₂_sub_iso) hA₃_sub_iso
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_12_3, Finset.card_union_of_disjoint hdisj_12,
        hA₂_card, hiso_card] at hle
      exact hle
    -- Incidence sum: `∑ v ∈ Vpos, deg v = k * E.card`
    have hsum_deg : ∑ v ∈ Vpos, deg v = k * E.card := by
      have h0 : ∑ v : Fin (n + 1), deg v = ∑ v ∈ Vpos, deg v := by
        refine (Finset.sum_subset (Finset.subset_univ Vpos) fun v _ hv => ?_).symm
        simp only [Vpos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
        exact hv
      rw [← h0]
      have hswap : ∑ v : Fin (n + 1), deg v = ∑ e ∈ E, e.card := by
        simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hswap]
      have hcongr : ∑ e ∈ E, e.card = ∑ _e ∈ E, k :=
        Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    -- Double-counting bound: `∑ v ∈ Vpos, deg v * (k - deg v) ≤ (k - 1) * A₃.card`
    have hdouble : ∑ v ∈ Vpos, deg v * (k - deg v) ≤ (k - 1) * A₃.card := by
      have hA₃_sum : ∑ v : Fin (n + 1), (A₃.filter (fun S => v ∈ S)).card = (k - 1) * A₃.card := by
        have hswap : ∑ v : Fin (n + 1), (A₃.filter (fun S => v ∈ S)).card = ∑ S ∈ A₃, S.card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hswap]
        have hcongr : ∑ S ∈ A₃, S.card = ∑ _S ∈ A₃, (k - 1) :=
          Finset.sum_congr rfl fun S hS =>
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [← hA₃_sum]
      calc
        ∑ v ∈ Vpos, deg v * (k - deg v)
            ≤ ∑ v ∈ Vpos, (A₃.filter (fun S => v ∈ S)).card := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hv_pos : 0 < deg v := (Finset.mem_filter.mp hv).2
              let Ev := E.filter (fun e => v ∈ e)
              -- Partition `A₃.filter (v ∈ ·)` by the unique containing `e ∈ Ev`
              have hdisj_e :
                  Set.PairwiseDisjoint (↑Ev) (fun e => A₃.filter (fun S => v ∈ S ∧ S ⊆ e)) := by
                intro e₁ he₁ e₂ he₂ hne
                refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
                have hS3 := (Finset.mem_filter.mp hS1).1
                have huniq := (Finset.mem_filter.mp hS3).2
                rcases Finset.card_eq_one.mp huniq with ⟨e₀, he₀⟩
                have h1 : e₁ = e₀ := by
                  have : e₁ ∈ E.filter (fun e => S ⊆ e) :=
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₁).1, (Finset.mem_filter.mp hS1).2.2⟩
                  rw [he₀] at this; exact Finset.mem_singleton.mp this
                have h2 : e₂ = e₀ := by
                  have : e₂ ∈ E.filter (fun e => S ⊆ e) :=
                    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, (Finset.mem_filter.mp hS2).2.2⟩
                  rw [he₀] at this; exact Finset.mem_singleton.mp this
                exact hne (h1.trans h2.symm)
              have hbi_sub :
                  Ev.biUnion (fun e => A₃.filter (fun S => v ∈ S ∧ S ⊆ e)) ⊆
                    A₃.filter (fun S => v ∈ S) := by
                intro S hS
                rcases Finset.mem_biUnion.mp hS with ⟨e, _, hSe⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSe).1,
                  (Finset.mem_filter.mp hSe).2.1⟩
              have hpart_le :
                  ∑ e ∈ Ev, (A₃.filter (fun S => v ∈ S ∧ S ⊆ e)).card ≤
                    (A₃.filter (fun S => v ∈ S)).card := by
                rw [← Finset.card_biUnion hdisj_e]
                exact Finset.card_le_card hbi_sub
              -- For each `e ∈ Ev`, at least `k - deg v` deletions `e.erase x` (`x ∈ e.erase v`) lie in `A₃`
              have heach :
                  ∀ e ∈ Ev, k - deg v ≤ (A₃.filter (fun S => v ∈ S ∧ S ⊆ e)).card := by
                intro e hev
                have heE := (Finset.mem_filter.mp hev).1
                have hve := (Finset.mem_filter.mp hev).2
                have hek := (Finset.mem_filter.mp heE).2
                let goodX := (e.erase v).filter (fun x => e.erase x ∈ A₃)
                let badX := (e.erase v).filter (fun x => e.erase x ∉ A₃)
                have hsplit_X : goodX.card + badX.card = k - 1 := by
                  have h := Finset.card_filter_add_card_filter_not
                    (s := e.erase v) (p := fun x => e.erase x ∈ A₃)
                  rw [Finset.card_erase_of_mem hve, hek] at h
                  exact h
                -- Every `x ∈ badX` has some `e' ∈ Ev.erase e` containing `e.erase x`
                have hbad_ex : ∀ x ∈ badX, ∃ e' ∈ Ev.erase e, e.erase x ⊆ e' := by
                  intro x hx
                  have hx_er : x ∈ e.erase v := (Finset.mem_filter.mp hx).1
                  have hxv : x ≠ v := (Finset.mem_erase.mp hx_er).1
                  have hxe : x ∈ e := (Finset.mem_erase.mp hx_er).2
                  have hnot3 : e.erase x ∉ A₃ := (Finset.mem_filter.mp hx).2
                  have hpow : e.erase x ∈ Finset.univ.powersetCard (k - 1) := by
                    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
                    rw [Finset.card_erase_of_mem hxe, hek]
                  have hne1 : (E.filter (fun h => e.erase x ⊆ h)).card ≠ 1 := fun h1 =>
                    hnot3 (Finset.mem_filter.mpr ⟨hpow, h1⟩)
                  have he_in : e ∈ E.filter (fun h => e.erase x ⊆ h) :=
                    Finset.mem_filter.mpr ⟨heE, Finset.erase_subset x e⟩
                  have hgt1 : 1 < (E.filter (fun h => e.erase x ⊆ h)).card := by
                    have hpos := Finset.card_pos.mpr ⟨e, he_in⟩
                    omega
                  rcases Finset.one_lt_card.mp hgt1 with ⟨e₁, he₁, e₂, he₂, h12⟩
                  have hpick : ∃ e' ∈ E.filter (fun h => e.erase x ⊆ h), e' ≠ e := by
                    by_cases h1e : e₁ = e
                    · exact ⟨e₂, he₂, h1e ▸ h12.symm⟩
                    · exact ⟨e₁, he₁, h1e⟩
                  rcases hpick with ⟨e', he'f, he'ne⟩
                  have he'E := (Finset.mem_filter.mp he'f).1
                  have hsub' := (Finset.mem_filter.mp he'f).2
                  have hve' : v ∈ e' := hsub' (Finset.mem_erase.mpr ⟨hxv.symm, hve⟩)
                  exact ⟨e', Finset.mem_erase.mpr ⟨he'ne, Finset.mem_filter.mpr ⟨he'E, hve'⟩⟩, hsub'⟩
                -- Map `badX` injectively into `Ev.erase e`
                let ψ : Fin (n + 1) → Finset (Fin (n + 1)) :=
                  fun x => if hx : x ∈ badX then Classical.choose (hbad_ex x hx) else ∅
                have hψ_inj : Set.InjOn ψ (↑badX) := by
                  intro x₁ hx₁ x₂ hx₂ heqψ
                  have hx₁' : x₁ ∈ badX := Finset.mem_coe.mp hx₁
                  have hx₂' : x₂ ∈ badX := Finset.mem_coe.mp hx₂
                  simp only [ψ, dif_pos hx₁', dif_pos hx₂'] at heqψ
                  let e' := Classical.choose (hbad_ex x₁ hx₁')
                  have hs1 := Classical.choose_spec (hbad_ex x₁ hx₁')
                  have hs2 := Classical.choose_spec (hbad_ex x₂ hx₂')
                  have hsub1 : e.erase x₁ ⊆ e' := hs1.2
                  have hsub2 : e.erase x₂ ⊆ e' := by dsimp only [e']; rw [heqψ]; exact hs2.2
                  by_contra hne12
                  have he_sub : e ⊆ e' := by
                    intro z hze
                    by_cases hz1 : z = x₁
                    · subst hz1
                      exact hsub2 (Finset.mem_erase.mpr ⟨hne12, hze⟩)
                    · exact hsub1 (Finset.mem_erase.mpr ⟨hz1, hze⟩)
                  have he'E : e' ∈ E := (Finset.mem_filter.mp (Finset.mem_erase.mp hs1.1).2).1
                  have he_eq_e' : e = e' :=
                    hC_cl e (Finset.mem_filter.mp heE).1 e' (Finset.mem_filter.mp he'E).1 he_sub
                  exact (Finset.mem_erase.mp hs1.1).1 he_eq_e'.symm
                have hbad_le : badX.card ≤ deg v - 1 := by
                  have hsub_img : badX.image ψ ⊆ Ev.erase e := by
                    intro e' he'
                    rcases Finset.mem_image.mp he' with ⟨x, hx, rfl⟩
                    simp only [ψ, dif_pos hx]
                    exact (Classical.choose_spec (hbad_ex x hx)).1
                  have hle := Finset.card_le_card hsub_img
                  rw [Finset.card_image_of_injOn hψ_inj, Finset.card_erase_of_mem hev] at hle
                  exact hle
                have hgood_ge : k - deg v ≤ goodX.card := by omega
                -- Map `goodX` injectively into `A₃.filter (fun S => v ∈ S ∧ S ⊆ e)` via `x ↦ e.erase x`
                have hgood_le : goodX.card ≤ (A₃.filter (fun S => v ∈ S ∧ S ⊆ e)).card := by
                  have hinj_er : Set.InjOn (fun x => e.erase x) (↑goodX) := by
                    intro x₁ hx₁ x₂ hx₂ heq_er
                    dsimp only at heq_er
                    have hx₁e : x₁ ∈ e :=
                      (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).1).2
                    by_contra hne
                    have : x₁ ∈ e.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁e⟩
                    rw [← heq_er] at this
                    exact (Finset.mem_erase.mp this).1 rfl
                  have hsub_good :
                      goodX.image (fun x => e.erase x) ⊆ A₃.filter (fun S => v ∈ S ∧ S ⊆ e) := by
                    intro S hS
                    rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
                    have hx_er := (Finset.mem_filter.mp hx).1
                    have hxv : x ≠ v := (Finset.mem_erase.mp hx_er).1
                    exact Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp hx).2, Finset.mem_erase.mpr ⟨hxv.symm, hve⟩,
                        Finset.erase_subset x e⟩
                  have hle := Finset.card_le_card hsub_good
                  rwa [Finset.card_image_of_injOn hinj_er] at hle
                exact hgood_ge.trans hgood_le
              calc
                deg v * (k - deg v) = ∑ _e ∈ Ev, (k - deg v) := by
                  rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ e ∈ Ev, (A₃.filter (fun S => v ∈ S ∧ S ⊆ e)).card :=
                  Finset.sum_le_sum heach
                _ ≤ (A₃.filter (fun S => v ∈ S)).card := hpart_le
        _ ≤ ∑ v : Fin (n + 1), (A₃.filter (fun S => v ∈ S)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Vpos) (fun _ _ _ => Nat.zero_le _)
    -- Combine the pure `ℕ` degree inequality with the double count
    have hVpos_bound :
        k * (k - 1) * Vpos.card ≤
          ∑ v ∈ Vpos, (deg v * (k - 1) + k * (deg v * (k - deg v))) := by
      calc
        k * (k - 1) * Vpos.card = ∑ _v ∈ Vpos, k * (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ Vpos, (deg v * (k - 1) + k * (deg v * (k - deg v))) :=
          Finset.sum_le_sum fun v hv =>
            (nat_degree_ineq hk_ge2 (Finset.mem_filter.mp hv).2).1
    have hRHS_bound :
        ∑ v ∈ Vpos, (deg v * (k - 1) + k * (deg v * (k - deg v))) ≤
          k * (k - 1) * (E.card + A₃.card) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_deg]
      have h1 : k * ∑ v ∈ Vpos, deg v * (k - deg v) ≤ k * ((k - 1) * A₃.card) :=
        Nat.mul_le_mul_left k hdouble
      nlinarith
    have hkk_pos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    have hVpos_le_mL : Vpos.card ≤ E.card + A₃.card :=
      Nat.le_of_mul_le_mul_left (hVpos_bound.trans hRHS_bound) hkk_pos
    -- Force equality everywhere: `U.card = 0`, `∀ v, deg v = k`, `E.card = n + 1`, `A₃ = ∅`, `isoSets = E`
    have hU0 : U.card = 0 := by nlinarith
    have hVpos_univ : Vpos = Finset.univ := by
      exact Finset.eq_univ_of_card Vpos (by rw [Fintype.card_fin]; omega)
    have hVpos_eq_mL : Vpos.card = E.card + A₃.card := by omega
    have hsum_deg_eq :
        ∑ _v ∈ Vpos, k * (k - 1) =
          ∑ v ∈ Vpos, (deg v * (k - 1) + k * (deg v * (k - deg v))) := by
      have h1 : ∑ _v ∈ Vpos, k * (k - 1) = k * (k - 1) * Vpos.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have h2 : k * (k - 1) * (E.card + A₃.card) = k * (k - 1) * Vpos.card := by
        rw [hVpos_eq_mL]
      omega
    have hall_deg_k : ∀ v : Fin (n + 1), deg v = k := by
      intro v
      have hv : v ∈ Vpos := hVpos_univ.symm ▸ Finset.mem_univ v
      have hterm_eq := nat_sum_eq_implies_eq
        (fun x hx => (nat_degree_ineq hk_ge2 (Finset.mem_filter.mp hx).2).1) hsum_deg_eq v hv
      exact (nat_degree_ineq hk_ge2 (Finset.mem_filter.mp hv).2).2 hterm_eq.symm
    have hm_eq : E.card = n + 1 := by
      have h1 : ∑ v ∈ Vpos, deg v = (n + 1) * k := by
        rw [hVpos_univ]
        have hcongr : ∑ v : Fin (n + 1), deg v = ∑ _v : Fin (n + 1), k :=
          Finset.sum_congr rfl fun v _ => hall_deg_k v
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [h1] at hsum_deg
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by rw [← hsum_deg, Nat.mul_comm])
    have hA₃_card0 : A₃.card = 0 := by
      have h1 : E.card + A₃.card = n + 1 :=
        hVpos_eq_mL.symm.trans (by rw [hVpos_univ, Finset.card_univ, Fintype.card_fin])
      have h2 : E.card + A₃.card = E.card + 0 := h1.trans (hm_eq.symm.trans (Nat.add_zero _).symm)
      exact Nat.add_left_cancel h2
    have hA₃_empty : A₃ = ∅ := Finset.card_eq_zero.mp hA₃_card0
    have hiso_eq_E : isoSets C g₂ = E :=
      (Finset.eq_of_subset_of_card_le hE_sub_iso (by rw [hiso_card, hm_eq])).symm
    -- Exchange-neighbor exhaustion: every two distinct intersecting edges in `E` meet in `k - 1` vertices
    have hex_del : ∀ e ∈ E, ∀ x ∈ e, ∃ h ∈ E, h ≠ e ∧ e.erase x ⊆ h := by
      intro e heE x hxe
      have hpow : e.erase x ∈ Finset.univ.powersetCard (k - 1) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hxe, (Finset.mem_filter.mp heE).2]
      have hnot3 : e.erase x ∉ A₃ := by rw [hA₃_empty]; simp
      have hne1 : (E.filter (fun h => e.erase x ⊆ h)).card ≠ 1 := fun h1 =>
        hnot3 (Finset.mem_filter.mpr ⟨hpow, h1⟩)
      have he_in : e ∈ E.filter (fun h => e.erase x ⊆ h) :=
        Finset.mem_filter.mpr ⟨heE, Finset.erase_subset x e⟩
      have hgt1 : 1 < (E.filter (fun h => e.erase x ⊆ h)).card := by
        have hpos := Finset.card_pos.mpr ⟨e, he_in⟩
        omega
      rcases Finset.one_lt_card.mp hgt1 with ⟨h₁, hh₁, h₂, hh₂, h12⟩
      by_cases h1e : h₁ = e
      · exact ⟨h₂, (Finset.mem_filter.mp hh₂).1, h1e ▸ h12.symm, (Finset.mem_filter.mp hh₂).2⟩
      · exact ⟨h₁, (Finset.mem_filter.mp hh₁).1, h1e, (Finset.mem_filter.mp hh₁).2⟩
    have hex_inter : ∀ e ∈ E, ∀ h ∈ E, h ≠ e → (e ∩ h).Nonempty → (e ∩ h).card = k - 1 := by
      intro e heE h hhE hhe ⟨v, hv⟩
      have hve : v ∈ e := (Finset.mem_inter.mp hv).1
      have hvh : v ∈ h := (Finset.mem_inter.mp hv).2
      let nbr : Fin (n + 1) → Finset (Fin (n + 1)) :=
        fun x => if hx : x ∈ e then Classical.choose (hex_del e heE x hx) else ∅
      have hnbr_spec : ∀ x ∈ e, nbr x ∈ E ∧ nbr x ≠ e ∧ e.erase x ⊆ nbr x ∧ x ∉ nbr x := by
        intro x hx
        simp only [nbr, dif_pos hx]
        have hs := Classical.choose_spec (hex_del e heE x hx)
        refine ⟨hs.1, hs.2.1, hs.2.2, fun hx_in => ?_⟩
        have he_sub : e ⊆ Classical.choose (hex_del e heE x hx) := by
          intro z hz
          by_cases hzx : z = x
          · exact hzx.symm ▸ hx_in
          · exact hs.2.2 (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        exact hs.2.1 (hC_cl e (Finset.mem_filter.mp heE).1 _
          (Finset.mem_filter.mp hs.1).1 he_sub).symm
      have hnbr_inj : Set.InjOn nbr (↑(e.erase v)) := by
        intro x₁ hx₁ x₂ hx₂ heq_n
        have hx₁e : x₁ ∈ e := (Finset.mem_erase.mp (Finset.mem_coe.mp hx₁)).2
        have hx₂e : x₂ ∈ e := (Finset.mem_erase.mp (Finset.mem_coe.mp hx₂)).2
        by_contra hne
        have : x₁ ∈ nbr x₂ := (hnbr_spec x₂ hx₂e).2.2.1 (Finset.mem_erase.mpr ⟨hne, hx₁e⟩)
        rw [← heq_n] at this
        exact (hnbr_spec x₁ hx₁e).2.2.2 this
      let S_v : Finset (Finset (Fin (n + 1))) := insert e ((e.erase v).image nbr)
      have hSv_sub : S_v ⊆ E.filter (fun f => v ∈ f) := by
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hmem
        · exact Finset.mem_filter.mpr ⟨heE, hve⟩
        · rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
          have hs := hnbr_spec x hxe
          exact Finset.mem_filter.mpr ⟨hs.1, hs.2.2.1 (Finset.mem_erase.mpr ⟨hxv.symm, hve⟩)⟩
      have he_not_img : e ∉ (e.erase v).image nbr := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
        exact (hnbr_spec x (Finset.mem_erase.mp hx).2).2.1 hxe
      have hSv_card : S_v.card = k := by
        dsimp only [S_v]
        rw [Finset.card_insert_of_notMem he_not_img, Finset.card_image_of_injOn hnbr_inj,
          Finset.card_erase_of_mem hve, (Finset.mem_filter.mp heE).2]
        omega
      have hSv_eq : S_v = E.filter (fun f => v ∈ f) := by
        have hdv : (E.filter (fun f => v ∈ f)).card = k := hall_deg_k v
        exact Finset.eq_of_subset_of_card_le hSv_sub (by rw [hSv_card, hdv])
      have hh_in : h ∈ S_v := hSv_eq.symm ▸ Finset.mem_filter.mpr ⟨hhE, hvh⟩
      rcases Finset.mem_insert.mp hh_in with rfl | himg
      · exact (hhe rfl).elim
      · rcases Finset.mem_image.mp himg with ⟨x, hx, rfl⟩
        have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
        have hs := hnbr_spec x hxe
        have hinter_eq : e ∩ nbr x = e.erase x := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hze, hzn⟩
            exact ⟨fun hzx => hs.2.2.2 (hzx ▸ hzn), hze⟩
          · rintro ⟨hzx, hze⟩
            exact ⟨hze, hs.2.2.1 (Finset.mem_erase.mpr ⟨hzx, hze⟩)⟩
        rw [hinter_eq, Finset.card_erase_of_mem hxe, (Finset.mem_filter.mp heE).2]
    have hout_reach := rigidity_out_reach hC_cl hk_le ha_pos hab_lt hiso_eq_E
    by_cases hk3 : 3 ≤ k
    · exact rigidity_k_ge_3 hC_cl hk_le hk_le_n hk3 hE_ne hm_eq hall_deg_k hex_del hex_inter hout_reach
    · have hk2 : k = 2 := by omega
      exact rigidity_k_eq_2 hC_cl hk_le hk_le_n hk2 hE_ne hm_eq hall_deg_k hout_reach

theorem isolation_equality_classification {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet H g).card = totalIsoBound n d ↔ IsExtremalClutter (minEdges H) := by
  rcases isolatingSet_minEdges H g hg_pos with ⟨hcl, hne, heq⟩
  rw [← heq]
  constructor
  · intro hcard
    exact necessity_clutter hn hd (hne hH) hcl hg_mono hg_pos hcard
  · intro hExt
    exact extremalClutters_attain_bound hn hd (minEdges H) hExt g hg_mono hg_pos

end IsolationExtremals
