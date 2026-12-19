/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IsolationExtremals.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Faber–Harris Fractional Charging, Layer Bounds, and Universal Restriction `X`

Self-contained pure-kernel proofs of:
1. Reduction to the clutter of inclusion-minimal edges (`isolatingSet_minEdges`).
2. Faber–Harris Lemma 6, Lemma 7, Theorem 5 + §5 (`faber_harris_layerOne_bound`).
3. Universal restriction `X = W_1 \ {0^N}` lower bound
   (`strictLayerOne_isolation_lower_bound`).
4. Faber–Harris Theorem 1 + §5 total bound (`faber_harris_total_bound`).
-/

@[expose] public section

namespace IsolationExtremals

/-! ### Part A: Reduction to Inclusion-Minimal Edges -/

private lemma mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p}
    {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma mem_minEdges_iff {n : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} :
    e ∈ minEdges H ↔ e ∈ H ∧ ∀ f ∈ H, f ⊆ e → f = e := by
  unfold minEdges
  exact mem_filter_any

private lemma mem_isolatingSet_iff {n d : ℕ} {H : Finset (Finset (Fin n))} {g : Fin d → ℝ}
    {w : Fin n → Fin d} :
    w ∈ isolatingSet H g ↔ IsIsolating H g w := by
  unfold isolatingSet
  exact mem_filter_any.trans (and_iff_right (Finset.mem_univ w))

private lemma edgeWeight_lt_of_ssubset {n d : ℕ} {g : Fin d → ℝ}
    (hg_pos : ∀ a, 0 < g a) (w : Fin n → Fin d)
    {e f : Finset (Fin n)} (hef : e ⊂ f) :
    edgeWeight g w e < edgeWeight g w f := by
  unfold edgeWeight
  have hsub : e ⊆ f := hef.subset
  have hdiff_ne : (f \ e).Nonempty := Finset.sdiff_nonempty.mpr hef.not_subset
  have hsum_pos : 0 < ∑ i ∈ f \ e, g (w i) :=
    Finset.sum_pos (fun i _ => hg_pos (w i)) hdiff_ne
  have hdecomp : ∑ i ∈ f, g (w i) = ∑ i ∈ f \ e, g (w i) + ∑ i ∈ e, g (w i) :=
    (Finset.sum_sdiff hsub).symm
  linarith

private lemma exists_minEdge_subset {n : ℕ} (H : Finset (Finset (Fin n)))
    {e : Finset (Fin n)} (he : e ∈ H) :
    ∃ e' ∈ minEdges H, e' ⊆ e := by
  classical
  induction hcard : e.card using Nat.strong_induction_on generalizing e with
  | h k ih =>
    by_cases hmin : ∀ f ∈ H, f ⊆ e → f = e
    · exact ⟨e, mem_minEdges_iff.mpr ⟨he, hmin⟩, Finset.Subset.refl e⟩
    · push Not at hmin
      rcases hmin with ⟨f, hfH, hfe, hfne⟩
      have hss : f ⊂ e := Finset.ssubset_iff_subset_ne.mpr ⟨hfe, hfne⟩
      have hlt : f.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hss
      rcases ih f.card hlt hfH rfl with ⟨e', he'min, he'f⟩
      exact ⟨e', he'min, he'f.trans hfe⟩

private lemma isMinEdge_minEdges_iff {n d : ℕ}
    (H : Finset (Finset (Fin n))) (g : Fin d → ℝ) (hg_pos : ∀ a, 0 < g a)
    (w : Fin n → Fin d) (e : Finset (Fin n)) :
    IsMinEdge (minEdges H) g w e ↔ IsMinEdge H g w e := by
  constructor
  · rintro ⟨heM, hle⟩
    have heH : e ∈ H := (mem_minEdges_iff.mp heM).1
    refine ⟨heH, fun f hfH => ?_⟩
    rcases exists_minEdge_subset H hfH with ⟨f', hf'M, hf'f⟩
    have h1 : edgeWeight g w e ≤ edgeWeight g w f' := hle f' hf'M
    by_cases heq : f' = f
    · simpa [heq] using h1
    · have hlt := edgeWeight_lt_of_ssubset hg_pos w
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf'f, heq⟩)
      linarith
  · rintro ⟨heH, hle⟩
    have heM : e ∈ minEdges H := by
      refine mem_minEdges_iff.mpr ⟨heH, fun f hfH hfe => ?_⟩
      by_contra hne
      have hlt := edgeWeight_lt_of_ssubset hg_pos w
        (Finset.ssubset_iff_subset_ne.mpr ⟨hfe, hne⟩)
      have hge := hle f hfH
      linarith
    exact ⟨heM, fun f hfM => hle f (mem_minEdges_iff.mp hfM).1⟩

theorem isolatingSet_minEdges {n d : ℕ}
    (H : Finset (Finset (Fin n))) (g : Fin d → ℝ)
    (hg_pos : ∀ a, 0 < g a) :
    IsClutter (minEdges H) ∧
      (H.Nonempty → (minEdges H).Nonempty) ∧
      isolatingSet (minEdges H) g = isolatingSet H g := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hef
    have heH : e ∈ H := (mem_minEdges_iff.mp he).1
    exact (mem_minEdges_iff.mp hf).2 e heH hef
  · rintro ⟨e, he⟩
    rcases exists_minEdge_subset H he with ⟨e', he', _⟩
    exact ⟨e', he'⟩
  · ext w
    simp only [mem_isolatingSet_iff, IsIsolating]
    exact existsUnique_congr (fun e => isMinEdge_minEdges_iff H g hg_pos w e)

/-! ### Part B: Faber–Harris Lemmas 6 & 7 (Private-Pair Counting in `ℚ`) -/

private lemma card_superset_fiber {α : Type*} [DecidableEq α]
    {T A : Finset α} (hTA : T ⊆ A) {k : ℕ} (hkT : T.card ≤ k) :
    ((A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k)).card =
      (A.card - T.card).choose (k - T.card) := by
  have hbij :
      ((A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k)).card =
        ((A \ T).powersetCard (k - T.card)).card := by
    refine Finset.card_nbij' (fun S => S \ T) (fun U => U ∪ T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨⟨hSA, hTS⟩, hScard⟩
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hSA (Finset.Subset.refl T), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hScard]
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
      rcases hU with ⟨hUsub, hUcard⟩
      have hdisj : Disjoint U T :=
        Finset.disjoint_left.mpr fun x hxU hxT => (Finset.mem_sdiff.mp (hUsub hxU)).2 hxT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.union_subset (hUsub.trans Finset.sdiff_subset) hTA,
        Finset.subset_union_right⟩, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hUcard, Nat.sub_add_cancel hkT]
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.sdiff_union_of_subset hS.1.2
    · intro U hU
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
      have hdisj : Disjoint U T :=
        Finset.disjoint_left.mpr fun x hxU hxT => (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxT
      exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTA]

/-- Faber–Harris Lemma 6: for finite sets `T ⊆ A`,
`∑_{T ⊆ S ⊆ A} 1 / choose |A| |S| = (|A| + 1) / (|T| + 1)`. -/
private lemma sum_inv_choose_superset {α : Type*} [DecidableEq α]
    {T A : Finset α} (hTA : T ⊆ A) :
    ∑ S ∈ A.powerset.filter (fun S => T ⊆ S),
        (1 : ℚ) / (A.card.choose S.card : ℚ) =
      ((A.card + 1 : ℕ) : ℚ) / ((T.card + 1 : ℕ) : ℚ) := by
  have hmaps : ∀ S ∈ A.powerset.filter (fun S => T ⊆ S),
      S.card ∈ Finset.Icc T.card A.card := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.mem_Icc.mpr ⟨Finset.card_le_card hS.2, Finset.card_le_card hS.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun S => (1 : ℚ) / (A.card.choose S.card : ℚ))]
  have hfiber :
      ∀ k ∈ Finset.Icc T.card A.card,
        ∑ S ∈ (A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k),
            (1 : ℚ) / (A.card.choose S.card : ℚ) =
          (k.choose T.card : ℚ) / (A.card.choose T.card : ℚ) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hkT, hkA⟩
    have hconst :
        ∑ S ∈ (A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k),
            (1 : ℚ) / (A.card.choose S.card : ℚ) =
          (((A.card - T.card).choose (k - T.card) : ℕ) : ℚ) / (A.card.choose k : ℚ) := by
      have hcongr :
          ∑ S ∈ (A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k),
              (1 : ℚ) / (A.card.choose S.card : ℚ) =
            ∑ _S ∈ (A.powerset.filter (fun S => T ⊆ S)).filter (fun S => S.card = k),
              (1 : ℚ) / (A.card.choose k : ℚ) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      rw [hcongr, Finset.sum_const, card_superset_fiber hTA hkT, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    have hpos1 : (0 : ℚ) < (A.card.choose k : ℚ) := by
      exact_mod_cast Nat.choose_pos hkA
    have hpos2 : (0 : ℚ) < (A.card.choose T.card : ℚ) := by
      exact_mod_cast Nat.choose_pos (Finset.card_le_card hTA)
    have hnat : A.card.choose k * k.choose T.card =
        A.card.choose T.card * (A.card - T.card).choose (k - T.card) :=
      Nat.choose_mul hkT
    have hq : (A.card.choose k : ℚ) * (k.choose T.card : ℚ) =
        (A.card.choose T.card : ℚ) * ((A.card - T.card).choose (k - T.card) : ℚ) := by
      exact_mod_cast hnat
    rw [div_eq_div_iff hpos1.ne' hpos2.ne']
    linarith
  have hdiv_sum :
      (∑ k ∈ Finset.Icc T.card A.card, (k.choose T.card : ℚ) / (A.card.choose T.card : ℚ)) =
        (∑ k ∈ Finset.Icc T.card A.card, (k.choose T.card : ℚ)) / (A.card.choose T.card : ℚ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl hfiber, hdiv_sum]
  have hsum :
      ∑ k ∈ Finset.Icc T.card A.card, (k.choose T.card : ℚ) =
        ((A.card + 1).choose (T.card + 1) : ℚ) := by
    exact_mod_cast Nat.sum_Icc_choose A.card T.card
  rw [hsum]
  have hposA : (0 : ℚ) < (A.card.choose T.card : ℚ) := by
    exact_mod_cast Nat.choose_pos (Finset.card_le_card hTA)
  have hposT : (0 : ℚ) < ((T.card + 1 : ℕ) : ℚ) := by positivity
  have hnat2 : (A.card + 1) * A.card.choose T.card =
      (A.card + 1).choose (T.card + 1) * (T.card + 1) :=
    Nat.add_one_mul_choose_eq A.card T.card
  have hq2 : ((A.card + 1 : ℕ) : ℚ) * (A.card.choose T.card : ℚ) =
      ((A.card + 1).choose (T.card + 1) : ℚ) * ((T.card + 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat2
  rw [div_eq_div_iff hposA.ne' hposT.ne']
  linarith

/-- Faber–Harris Lemma 7: for any nonempty clutter `𝒜`, the fractional
private-pair sum is at least `1`. -/
private lemma antichain_privatePair_sum_ge_one {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_cl : ∀ e ∈ 𝒜, ∀ f ∈ 𝒜, e ⊆ f → e = f) :
    (1 : ℚ) ≤
      ∑ e ∈ 𝒜,
        ∑ S ∈ e.powerset.filter (fun S => ∀ f ∈ 𝒜, f ≠ e → ¬ S ⊆ f),
          (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) := by
  classical
  have hterm :
      ∀ e ∈ 𝒜,
        (1 : ℚ) / (𝒜.card : ℚ) ≤
          ∑ S ∈ e.powerset.filter (fun S => ∀ f ∈ 𝒜, f ≠ e → ¬ S ⊆ f),
            (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) := by
    intro e he
    have hex : ∀ f ∈ 𝒜.erase e, ∃ x ∈ e, x ∉ f := by
      intro f hf
      have hfne : f ≠ e := (Finset.mem_erase.mp hf).1
      have hfA : f ∈ 𝒜 := (Finset.mem_erase.mp hf).2
      have hnsub : ¬ e ⊆ f := fun hsub => hfne (h𝒜_cl e he f hfA hsub).symm
      exact Finset.not_subset.mp hnsub
    let T : Finset α :=
      (𝒜.erase e).attach.image (fun p => Classical.choose (hex p.1 p.2))
    have hTe : T ⊆ e := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact (Classical.choose_spec (hex p.1 p.2)).1
    have hTcard : T.card + 1 ≤ 𝒜.card := by
      have h1 : T.card ≤ (𝒜.erase e).attach.card := Finset.card_image_le
      rw [Finset.card_attach, Finset.card_erase_of_mem he] at h1
      have hpos : 1 ≤ 𝒜.card := Finset.card_pos.mpr h𝒜_ne
      omega
    have hsub_priv :
        e.powerset.filter (fun S => T ⊆ S) ⊆
          e.powerset.filter (fun S => ∀ f ∈ 𝒜, f ≠ e → ¬ S ⊆ f) := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨hS.1, fun f hfA hfne hSf => ?_⟩
      have hfer : f ∈ 𝒜.erase e := Finset.mem_erase.mpr ⟨hfne, hfA⟩
      let x := Classical.choose (hex f hfer)
      have hx_mem : x ∈ T :=
        Finset.mem_image.mpr ⟨⟨f, hfer⟩, Finset.mem_attach _ _, rfl⟩
      have hx_not : x ∉ f := (Classical.choose_spec (hex f hfer)).2
      exact hx_not (hSf (hS.2 hx_mem))
    have hsum_le :
        ∑ S ∈ e.powerset.filter (fun S => T ⊆ S),
            (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) ≤
          ∑ S ∈ e.powerset.filter (fun S => ∀ f ∈ 𝒜, f ≠ e → ¬ S ⊆ f),
            (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_priv fun S _ _ => ?_
      positivity
    have hfact :
        ∑ S ∈ e.powerset.filter (fun S => T ⊆ S),
            (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) =
          ((1 : ℚ) / ((e.card + 1 : ℕ) : ℚ)) *
            ∑ S ∈ e.powerset.filter (fun S => T ⊆ S),
              (1 : ℚ) / (e.card.choose S.card : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hfact, sum_inv_choose_superset hTe] at hsum_le
    have hcancel :
        ((1 : ℚ) / ((e.card + 1 : ℕ) : ℚ)) *
            (((e.card + 1 : ℕ) : ℚ) / ((T.card + 1 : ℕ) : ℚ)) =
          (1 : ℚ) / ((T.card + 1 : ℕ) : ℚ) := by
      have hne : ((e.card + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hcancel] at hsum_le
    have hinv_le : (1 : ℚ) / (𝒜.card : ℚ) ≤ (1 : ℚ) / ((T.card + 1 : ℕ) : ℚ) := by
      have hposT : (0 : ℚ) < ((T.card + 1 : ℕ) : ℚ) := by positivity
      have hleQ : ((T.card + 1 : ℕ) : ℚ) ≤ (𝒜.card : ℚ) := by exact_mod_cast hTcard
      exact one_div_le_one_div_of_le hposT hleQ
    exact hinv_le.trans hsum_le
  calc
    (1 : ℚ) = ∑ _e ∈ 𝒜, (1 : ℚ) / (𝒜.card : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hne : (𝒜.card : ℚ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr h𝒜_ne).ne'
      field_simp [hne]
    _ ≤ ∑ e ∈ 𝒜,
          ∑ S ∈ e.powerset.filter (fun S => ∀ f ∈ 𝒜, f ≠ e → ¬ S ⊆ f),
            (1 : ℚ) / (((e.card + 1 : ℕ) : ℚ) * (e.card.choose S.card : ℚ)) :=
      Finset.sum_le_sum hterm

/-! ### Part C: Sources, Decrements, and the Layer-One Charging Scheme -/

private def zeroSet {n d : ℕ} (w : Fin (n + 1) → Fin (d + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => w i = 0)

private def sources (n d : ℕ) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => (zeroSet w).card = 1)

private lemma mem_sources_iff {n d : ℕ} {w : Fin (n + 1) → Fin (d + 1)} :
    w ∈ sources n d ↔ ∃ i, zeroSet w = {i} := by
  simp only [sources, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]

private lemma card_sources (n d : ℕ) :
    (sources n d).card = layerOneIsoBound n d := by
  classical
  have hpart :
      (sources n d).card =
        ∑ i : Fin (n + 1), (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) =>
          zeroSet w = {i})).card := by
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1))))
          (fun i => Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSet w = {i})) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun w hwi hwj => ?_
      have hi : zeroSet w = {i} := (Finset.mem_filter.mp hwi).2
      have hj : zeroSet w = {j} := (Finset.mem_filter.mp hwj).2
      have : ({i} : Finset (Fin (n + 1))) = {j} := hi.symm.trans hj
      exact hij (Finset.singleton_injective this)
    have hunion :
        sources n d =
          Finset.univ.biUnion
            (fun i => Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSet w = {i})) := by
      ext w
      simp only [mem_sources_iff, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
        true_and]
    rw [hunion, Finset.card_biUnion hdisj]
  rw [hpart]
  have hfiber :
      ∀ i : Fin (n + 1),
        (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSet w = {i})).card =
          d ^ n := by
    intro i
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hn0 : n = 0
      · subst hn0
        have heq : Finset.univ.filter (fun w : Fin 1 → Fin 1 => zeroSet w = {i}) = Finset.univ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          ext k
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => Fin.ext (by omega), fun _ => Fin.ext (by omega)⟩
        rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp
      · have hempty : Finset.univ.filter (fun w : Fin (n + 1) → Fin 1 => zeroSet w = {i}) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hzs
          have hall : zeroSet w = Finset.univ := by
            ext k
            simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Fin.ext (by omega)
          have hc := congrArg Finset.card (hall.symm.trans hzs)
          simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
          omega
        rw [hempty, Finset.card_empty, Nat.zero_pow (by omega)]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hcard_eq :
          (Finset.univ.filter (fun w : Fin (n + 1) → Fin (d + 1) => zeroSet w = {i})).card =
            (Finset.univ : Finset ({j : Fin (n + 1) // j ≠ i} → Fin d)).card := by
        refine Finset.card_nbij'
          (fun w (j : {j : Fin (n + 1) // j ≠ i}) =>
            (⟨(w j.1).val - 1, by
              have := (w j.1).isLt
              omega⟩ : Fin d))
          (fun f k => if hk : k = i then 0 else (f ⟨k, hk⟩).succ)
          ?_ ?_ ?_ ?_
        · intro w _
          simp
        · intro f _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          ext k
          simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hk : k = i
          · simp [hk]
          · simp [hk, Fin.succ_ne_zero]
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          funext k
          by_cases hk : k = i
          · subst hk
            have hmem : k ∈ zeroSet w := by rw [hw]; simp
            simp [(Finset.mem_filter.mp hmem).2]
          · have hnot : k ∉ zeroSet w := by rw [hw]; simp [hk]
            have hne0 : w k ≠ 0 := by simpa [zeroSet] using hnot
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

private def decOn {n d : ℕ} (w : Fin (n + 1) → Fin (d + 1))
    (S : Finset (Fin (n + 1))) : Fin (n + 1) → Fin (d + 1) :=
  fun k =>
    if k ∈ S then
      ⟨(w k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w k).isLt⟩
    else w k

private lemma decOn_lt_of_mem {n d : ℕ} {w : Fin (n + 1) → Fin (d + 1)}
    {S : Finset (Fin (n + 1))} (hpos : ∀ k ∈ S, 0 < w k) {k : Fin (n + 1)} (hk : k ∈ S) :
    decOn w S k < w k := by
  simp only [decOn, hk, ↓reduceIte, Fin.lt_def]
  have h0 : 0 < (w k).val := hpos k hk
  omega

private lemma decOn_eq_of_notMem {n d : ℕ} (w : Fin (n + 1) → Fin (d + 1))
    {S : Finset (Fin (n + 1))} {k : Fin (n + 1)} (hk : k ∉ S) :
    decOn w S k = w k := by
  simp [decOn, hk]

private lemma decOn_le {n d : ℕ} (w : Fin (n + 1) → Fin (d + 1))
    (S : Finset (Fin (n + 1))) (k : Fin (n + 1)) :
    decOn w S k ≤ w k := by
  by_cases hk : k ∈ S
  · simp [decOn, hk, Fin.le_def]
  · simp [decOn, hk]

private lemma decOn_injective_source {n d : ℕ}
    {w₁ w₂ : Fin (n + 1) → Fin (d + 1)} {S : Finset (Fin (n + 1))}
    (h1 : ∀ k ∈ S, 0 < w₁ k) (h2 : ∀ k ∈ S, 0 < w₂ k)
    (heq : decOn w₁ S = decOn w₂ S) : w₁ = w₂ := by
  funext k
  have hk := congrFun heq k
  by_cases hmem : k ∈ S
  · simp only [decOn, hmem, ↓reduceIte] at hk
    have hval : (w₁ k).val - 1 = (w₂ k).val - 1 := congrArg Fin.val hk
    have hp1 : 0 < (w₁ k).val := h1 k hmem
    have hp2 : 0 < (w₂ k).val := h2 k hmem
    exact Fin.ext (by omega)
  · simpa [decOn, hmem] using hk

private lemma edgeWeight_decOn_sub {n d : ℕ} {g : Fin (d + 1) → ℝ}
    (w : Fin (n + 1) → Fin (d + 1)) (S f : Finset (Fin (n + 1))) :
    edgeWeight g (decOn w S) f =
      edgeWeight g w f - ∑ k ∈ f ∩ S, (g (w k) - g (decOn w S k)) := by
  unfold edgeWeight
  have hsplit :
      ∑ k ∈ f, g (decOn w S k) =
        ∑ k ∈ f ∩ S, g (decOn w S k) + ∑ k ∈ f \ S, g (decOn w S k) :=
    (Finset.sum_inter_add_sum_sdiff f S (fun k => g (decOn w S k))).symm
  have hsplitw :
      ∑ k ∈ f, g (w k) =
        ∑ k ∈ f ∩ S, g (w k) + ∑ k ∈ f \ S, g (w k) :=
    (Finset.sum_inter_add_sum_sdiff f S (fun k => g (w k))).symm
  have hdiff : ∑ k ∈ f \ S, g (decOn w S k) = ∑ k ∈ f \ S, g (w k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [decOn_eq_of_notMem w (Finset.mem_sdiff.mp hk).2]
  rw [hsplit, hsplitw, hdiff, Finset.sum_sub_distrib]
  ring

/-- Generalized Proposition 4 of Faber–Harris (`arXiv:2607.06171v1`, §2 & §5):
decrementing a private subset `S ⊆ e` of `M(w)` (with `w > 0` on `S`) under any
strictly increasing score `g` produces an isolating vector with isolated edge `e`. -/
private lemma decOn_privatePair_isolates {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g)
    {w : Fin (n + 1) → Fin (d + 1)} {e S : Finset (Fin (n + 1))}
    (he : IsMinEdge H g w e) (hSe : S ⊆ e) (hpos : ∀ k ∈ S, 0 < w k)
    (hpriv : ∀ f ∈ H, IsMinEdge H g w f → f ≠ e → ¬ S ⊆ f) :
    IsMinEdge H g (decOn w S) e ∧
      ∀ f ∈ H, f ≠ e → edgeWeight g (decOn w S) e < edgeWeight g (decOn w S) f := by
  have hstrict : ∀ f ∈ H, f ≠ e → edgeWeight g (decOn w S) e < edgeWeight g (decOn w S) f := by
    intro f hfH hfne
    rw [edgeWeight_decOn_sub w S e, edgeWeight_decOn_sub w S f]
    have heS : e ∩ S = S := Finset.inter_eq_right.mpr hSe
    rw [heS]
    have hsplitS :
        ∑ k ∈ S, (g (w k) - g (decOn w S k)) =
          ∑ k ∈ S ∩ f, (g (w k) - g (decOn w S k)) +
            ∑ k ∈ S \ f, (g (w k) - g (decOn w S k)) :=
      (Finset.sum_inter_add_sum_sdiff S f _).symm
    have hcomm : f ∩ S = S ∩ f := Finset.inter_comm f S
    rw [hcomm, hsplitS]
    have hnonneg : 0 ≤ ∑ k ∈ S \ f, (g (w k) - g (decOn w S k)) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
      have hlt : g (decOn w S k) < g (w k) := hg_mono (decOn_lt_of_mem hpos hkS)
      linarith
    have hwle : edgeWeight g w e ≤ edgeWeight g w f := he.2 f hfH
    by_cases hfm : IsMinEdge H g w f
    · have hnsub : ¬ S ⊆ f := hpriv f hfH hfm hfne
      have hne : (S \ f).Nonempty := Finset.sdiff_nonempty.mpr hnsub
      have hpos_sum : 0 < ∑ k ∈ S \ f, (g (w k) - g (decOn w S k)) := by
        refine Finset.sum_pos (fun k hk => ?_) hne
        have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
        have hlt : g (decOn w S k) < g (w k) := hg_mono (decOn_lt_of_mem hpos hkS)
        linarith
      linarith
    · have hwlt : edgeWeight g w e < edgeWeight g w f := by
        rcases lt_or_eq_of_le hwle with hlt | heq
        · exact hlt
        · exfalso
          apply hfm
          refine ⟨hfH, fun h hhH => ?_⟩
          rw [← heq]
          exact he.2 h hhH
      linarith
  refine ⟨⟨he.1, fun f hfH => ?_⟩, hstrict⟩
  by_cases hfe : f = e
  · subst hfe; exact le_rfl
  · exact (hstrict f hfH hfe).le

private lemma exists_minEdge {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (w : Fin (n + 1) → Fin (d + 1)) :
    ∃ e, IsMinEdge H g w e := by
  obtain ⟨e, heH, hle⟩ := H.exists_min_image (edgeWeight g w) hH
  exact ⟨e, heH, hle⟩

private noncomputable def minEdgeFamily {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (g : Fin (d + 1) → ℝ)
    (w : Fin (n + 1) → Fin (d + 1)) : Finset (Finset (Fin (n + 1))) :=
  open Classical in
  H.filter (fun e => IsMinEdge H g w e)

/-- The Faber–Harris fractional charge `a(w, u)` from `w ∈ sources n d` to
`u : Fin (n + 1) → Fin (d + 1)` for a nonempty clutter `H` and strictly
increasing score `g`. -/
private noncomputable def fhCharge {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (g : Fin (d + 1) → ℝ)
    (w u : Fin (n + 1) → Fin (d + 1)) : ℚ :=
  open Classical in
  if hw : ∃ i, zeroSet w = {i} then
    let i := Classical.choose hw
    let M := minEdgeFamily H g w
    if hI : ∃ e ∈ M, i ∉ e then
      let e₀ := Classical.choose hI
      if u = decOn w e₀ then 1 else 0
    else
      if hII : ∃ e ∈ M, ∃ S ∈ (e.erase i).powerset,
          (∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i) ∧ u = decOn w S then
        let e := Classical.choose hII
        let S := Classical.choose (Classical.choose_spec hII).2
        (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ))
      else 0
  else 0

private lemma fhCharge_eq_zero_of_not_source {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} {g : Fin (d + 1) → ℝ}
    {w u : Fin (n + 1) → Fin (d + 1)} (hno : ¬ ∃ i, zeroSet w = {i}) :
    fhCharge H g w u = 0 := by
  simp only [fhCharge, hno, ↓reduceDIte]

private lemma fhCharge_eq_caseI {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} {g : Fin (d + 1) → ℝ}
    {w u : Fin (n + 1) → Fin (d + 1)}
    (hw : ∃ i, zeroSet w = {i})
    (hI : ∃ e ∈ minEdgeFamily H g w, Classical.choose hw ∉ e) :
    fhCharge H g w u = if u = decOn w (Classical.choose hI) then 1 else 0 := by
  simp only [fhCharge, hw, ↓reduceDIte]
  simp only [hI, ↓reduceDIte]

private lemma fhCharge_eq_caseII {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} {g : Fin (d + 1) → ℝ}
    {w u : Fin (n + 1) → Fin (d + 1)}
    (hw : ∃ i, zeroSet w = {i})
    (hI : ¬ ∃ e ∈ minEdgeFamily H g w, Classical.choose hw ∉ e)
    (hII : ∃ e ∈ minEdgeFamily H g w,
      ∃ S ∈ (e.erase (Classical.choose hw)).powerset,
        (∀ f ∈ minEdgeFamily H g w, f ≠ e → ¬ S ⊆ f.erase (Classical.choose hw)) ∧
        u = decOn w S) :
    fhCharge H g w u =
      (1 : ℚ) / (((Classical.choose hII).card : ℚ) *
        (((Classical.choose hII).card - 1).choose
          (Classical.choose (Classical.choose_spec hII).2).card : ℚ)) := by
  simp only [fhCharge, hw, ↓reduceDIte]
  simp only [hI, ↓reduceDIte]
  simp only [hII, ↓reduceDIte]

private lemma fhCharge_eq_caseII_zero {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} {g : Fin (d + 1) → ℝ}
    {w u : Fin (n + 1) → Fin (d + 1)}
    (hw : ∃ i, zeroSet w = {i})
    (hI : ¬ ∃ e ∈ minEdgeFamily H g w, Classical.choose hw ∉ e)
    (hno : ¬ ∃ e ∈ minEdgeFamily H g w,
      ∃ S ∈ (e.erase (Classical.choose hw)).powerset,
        (∀ f ∈ minEdgeFamily H g w, f ≠ e → ¬ S ⊆ f.erase (Classical.choose hw)) ∧
        u = decOn w S) :
    fhCharge H g w u = 0 := by
  simp only [fhCharge, hw, ↓reduceDIte]
  simp only [hI, ↓reduceDIte]
  simp only [hno, ↓reduceDIte]

private lemma fhCharge_nonneg {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (g : Fin (d + 1) → ℝ)
    (w u : Fin (n + 1) → Fin (d + 1)) :
    0 ≤ fhCharge H g w u := by
  by_cases hw : ∃ i, zeroSet w = {i}
  · by_cases hI : ∃ e ∈ minEdgeFamily H g w, Classical.choose hw ∉ e
    · rw [fhCharge_eq_caseI hw hI]
      by_cases hu : u = decOn w (Classical.choose hI)
      · simp only [hu, ↓reduceIte]; exact zero_le_one
      · simp only [hu, ↓reduceIte]; exact le_refl 0
    · by_cases hII : ∃ e ∈ minEdgeFamily H g w,
          ∃ S ∈ (e.erase (Classical.choose hw)).powerset,
            (∀ f ∈ minEdgeFamily H g w, f ≠ e → ¬ S ⊆ f.erase (Classical.choose hw)) ∧
            u = decOn w S
      · rw [fhCharge_eq_caseII hw hI hII]
        exact div_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg (α := ℚ) _) (Nat.cast_nonneg (α := ℚ) _))
      · rw [fhCharge_eq_caseII_zero hw hI hII]
  · rw [fhCharge_eq_zero_of_not_source hw]

private lemma zeroSet_eq_singleton_spec {n d : ℕ} {w : Fin (n + 1) → Fin (d + 1)}
    {i : Fin (n + 1)} (h : zeroSet w = {i}) :
    w i = 0 ∧ ∀ k, k ≠ i → 0 < w k := by
  have hi : w i = 0 := by
    have : i ∈ zeroSet w := by rw [h]; simp
    exact (Finset.mem_filter.mp this).2
  refine ⟨hi, fun k hki => ?_⟩
  have hk : k ∉ zeroSet w := by rw [h]; simp [hki]
  have hne : w k ≠ 0 := by simpa [zeroSet] using hk
  exact Fin.pos_of_ne_zero hne

private lemma decOn_mem_layerOne_of_zero {n d : ℕ} {w : Fin (n + 1) → Fin (d + 1)}
    {i : Fin (n + 1)} (hi : w i = 0) (S : Finset (Fin (n + 1))) :
    decOn w S ∈ layerOne n d := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, ?_⟩⟩
  by_cases hmem : i ∈ S
  · simp [decOn, hmem, hi]
  · simp [decOn, hmem, hi]

private lemma fhCharge_outgoing_ge_one {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hH_ne : H.Nonempty) (hH_cl : IsClutter H)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g)
    {w : Fin (n + 1) → Fin (d + 1)} (hw : w ∈ sources n d) :
    (1 : ℚ) ≤ ∑ u ∈ isolatingSet H g ∩ layerOne n d, fhCharge H g w u := by
  classical
  have hw' : ∃ i, zeroSet w = {i} := mem_sources_iff.mp hw
  let i := Classical.choose hw'
  have hi_eq : zeroSet w = {i} := Classical.choose_spec hw'
  have ⟨hwi0, hwpos⟩ := zeroSet_eq_singleton_spec hi_eq
  let M := minEdgeFamily H g w
  have hM_ne : M.Nonempty := by
    rcases exists_minEdge hH_ne g w with ⟨e, he⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he.1, he⟩⟩
  by_cases hI : ∃ e ∈ M, i ∉ e
  · let e₀ := Classical.choose hI
    have he₀M : e₀ ∈ M := (Classical.choose_spec hI).1
    have hi_not : i ∉ e₀ := (Classical.choose_spec hI).2
    have he₀_min : IsMinEdge H g w e₀ := (Finset.mem_filter.mp he₀M).2
    have hpos_e₀ : ∀ k ∈ e₀, 0 < w k := fun k hk =>
      hwpos k (fun hki => hi_not (hki ▸ hk))
    have hpriv_e₀ : ∀ f ∈ H, IsMinEdge H g w f → f ≠ e₀ → ¬ e₀ ⊆ f := fun f hfH _ hfne hsub =>
      hfne (hH_cl e₀ he₀_min.1 f hfH hsub).symm
    have hiso_e₀ := decOn_privatePair_isolates hg_mono he₀_min (Finset.Subset.refl e₀)
      hpos_e₀ hpriv_e₀
    let u₀ := decOn w e₀
    have hu₀_mem : u₀ ∈ isolatingSet H g ∩ layerOne n d := by
      refine Finset.mem_inter.mpr ⟨?_, decOn_mem_layerOne_of_zero hwi0 e₀⟩
      refine mem_isolatingSet_iff.mpr ⟨e₀, hiso_e₀.1, fun f hf => ?_⟩
      by_contra hfne
      have hlt := hiso_e₀.2 f hf.1 hfne
      have hle := hf.2 e₀ he₀_min.1
      linarith
    have hval : fhCharge H g w u₀ = 1 := by
      rw [fhCharge_eq_caseI hw' hI]
      simp [u₀, e₀]
    have hle_sum : fhCharge H g w u₀ ≤
        ∑ u ∈ isolatingSet H g ∩ layerOne n d, fhCharge H g w u :=
      Finset.single_le_sum (fun u _ => fhCharge_nonneg H g w u) hu₀_mem
    linarith
  · -- Case II: every minimum edge contains `i`
    have hall_i : ∀ e ∈ M, i ∈ e := by
      intro e he
      by_contra hni
      exact hI ⟨e, he, hni⟩
    let 𝒜 : Finset (Finset (Fin (n + 1))) := M.image (fun e => e.erase i)
    have h𝒜_ne : 𝒜.Nonempty := hM_ne.image _
    have h𝒜_cl : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ⊆ b → a = b := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨e, heM, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨f, hfM, rfl⟩
      have heH : e ∈ H := (Finset.mem_filter.mp heM).1
      have hfH : f ∈ H := (Finset.mem_filter.mp hfM).1
      have hef : e ⊆ f := by
        intro x hx
        by_cases hxi : x = i
        · subst hxi; exact hall_i f hfM
        · exact Finset.mem_of_mem_erase (hab (Finset.mem_erase.mpr ⟨hxi, hx⟩))
      rw [hH_cl e heH f hfH hef]
    have hlem7 := antichain_privatePair_sum_ge_one h𝒜_ne h𝒜_cl
    -- Rewrite the Lemma 7 sum over `𝒜` as a sum over `M`
    have h𝒜_to_M :
        ∑ a ∈ 𝒜,
            ∑ S ∈ a.powerset.filter (fun S => ∀ b ∈ 𝒜, b ≠ a → ¬ S ⊆ b),
              (1 : ℚ) / (((a.card + 1 : ℕ) : ℚ) * (a.card.choose S.card : ℚ)) =
          ∑ e ∈ M,
            ∑ S ∈ (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i),
              (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun e heM => ?_
        have hcard_er : (e.erase i).card = e.card - 1 := Finset.card_erase_of_mem (hall_i e heM)
        have hcard_add : (e.erase i).card + 1 = e.card :=
          Finset.card_erase_add_one (hall_i e heM)
        have hfilt :
            (e.erase i).powerset.filter (fun S => ∀ b ∈ 𝒜, b ≠ e.erase i → ¬ S ⊆ b) =
              (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨hSe, hpriv⟩
            refine ⟨hSe, fun f hfM hfne => ?_⟩
            have hne_er : f.erase i ≠ e.erase i := fun heq => by
              apply hfne
              have : insert i (f.erase i) = insert i (e.erase i) := congrArg (insert i) heq
              rwa [Finset.insert_erase (hall_i f hfM), Finset.insert_erase (hall_i e heM)] at this
            exact hpriv (f.erase i) (Finset.mem_image.mpr ⟨f, hfM, rfl⟩) hne_er
          · rintro ⟨hSe, hpriv⟩
            refine ⟨hSe, fun b hb hne => ?_⟩
            rcases Finset.mem_image.mp hb with ⟨f, hfM, rfl⟩
            exact hpriv f hfM (fun hfe => hne (congrArg (fun s => s.erase i) hfe))
        rw [hfilt]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hcard_add, hcard_er]
      · intro e heM f hfM heq
        have : insert i (e.erase i) = insert i (f.erase i) := congrArg (insert i) heq
        rwa [Finset.insert_erase (hall_i e heM), Finset.insert_erase (hall_i f hfM)] at this
    have hlem7_M :
        (1 : ℚ) ≤
          ∑ e ∈ M,
            ∑ S ∈ (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i),
              (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) := by
      rw [← h𝒜_to_M]
      exact hlem7.trans_eq (Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr (by ext S; rw [mem_filter_any, mem_filter_any]) fun _ _ => rfl)
    -- Show each `(e, S)` maps to a distinct `u = decOn w S ∈ isolatingSet H g ∩ layerOne n d`
    -- with `fhCharge H g w u = 1 / (e.card * (e.card - 1).choose S.card)`.
    have hmap_good :
        ∀ e ∈ M, ∀ S ∈ (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i),
          decOn w S ∈ isolatingSet H g ∩ layerOne n d ∧
            IsMinEdge H g (decOn w S) e ∧
            (∀ f ∈ H, f ≠ e → edgeWeight g (decOn w S) e < edgeWeight g (decOn w S) f) := by
      intro e heM S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSe : S ⊆ e := hS.1.trans (Finset.erase_subset i e)
      have hiS : i ∉ S := fun hi => (Finset.mem_erase.mp (hS.1 hi)).1 rfl
      have hposS : ∀ k ∈ S, 0 < w k := fun k hk => hwpos k (fun hki => hiS (hki ▸ hk))
      have hpriv : ∀ f ∈ H, IsMinEdge H g w f → f ≠ e → ¬ S ⊆ f := by
        intro f hfH hfmin hfne hSf
        have hfM : f ∈ M := Finset.mem_filter.mpr ⟨hfH, hfmin⟩
        have hSfer : S ⊆ f.erase i := fun k hk =>
          Finset.mem_erase.mpr ⟨fun hki => hiS (hki ▸ hk), hSf hk⟩
        exact hS.2 f hfM hfne hSfer
      have hiso := decOn_privatePair_isolates hg_mono (Finset.mem_filter.mp heM).2 hSe hposS hpriv
      refine ⟨Finset.mem_inter.mpr ⟨?_, decOn_mem_layerOne_of_zero hwi0 S⟩, hiso.1, hiso.2⟩
      refine mem_isolatingSet_iff.mpr ⟨e, hiso.1, fun f hf => ?_⟩
      by_contra hfne
      have hlt := hiso.2 f hf.1 hfne
      have hle := hf.2 e (Finset.mem_filter.mp heM).1
      linarith
    -- Rewrite the double sum over `M` as a sigma sum and compare via `sum_nbij'` / `sum_le_sum_of_subset`
    let Pset := M.sigma (fun e =>
      (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i))
    have hsigma :
        ∑ e ∈ M,
            ∑ S ∈ (e.erase i).powerset.filter (fun S => ∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i),
              (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) =
          ∑ p ∈ Pset,
            (1 : ℚ) / ((p.1.card : ℚ) * ((p.1.card - 1).choose p.2.card : ℚ)) := by
      dsimp only [Pset]
      rw [Finset.sum_sigma]
      all_goals
        refine Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr (by ext S; rw [mem_filter_any, mem_filter_any]) fun _ _ => rfl
    rw [hsigma] at hlem7_M
    have hinj : Set.InjOn (fun p : Sigma (fun _ : Finset (Fin (n + 1)) => Finset (Fin (n + 1))) =>
        decOn w p.2) (↑Pset) := by
      intro p hp q hq heq
      dsimp only at heq
      simp only [Pset, Finset.mem_coe, Finset.mem_sigma] at hp hq
      have hgp := hmap_good p.1 hp.1 p.2 hp.2
      have hgq := hmap_good q.1 hq.1 q.2 hq.2
      -- Unique isolated edge of `decOn w p.2 = decOn w q.2` forces `p.1 = q.1`
      have h1 : p.1 = q.1 := by
        by_contra hne
        have hlt := hgp.2.2 q.1 (Finset.mem_filter.mp hq.1).1 (Ne.symm hne)
        have hle : edgeWeight g (decOn w p.2) q.1 ≤ edgeWeight g (decOn w p.2) p.1 := by
          rw [heq]
          exact hgq.2.1.2 p.1 (Finset.mem_filter.mp hp.1).1
        linarith
      -- `decOn w p.2 = decOn w q.2` with `p.2, q.2` avoiding `i` forces `p.2 = q.2`
      have h2 : p.2 = q.2 := by
        ext k
        have hkp : k ∈ p.2 ↔ decOn w p.2 k ≠ w k := by
          constructor
          · intro hk
            have hi_not : i ∉ p.2 := fun hi =>
              (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hp.2).1) hi)).1 rfl
            have hpos : ∀ j ∈ p.2, 0 < w j := fun j hj => hwpos j (fun hji => hi_not (hji ▸ hj))
            exact (decOn_lt_of_mem hpos hk).ne
          · intro hne
            by_contra hnot
            exact hne (decOn_eq_of_notMem w hnot)
        have hkq : k ∈ q.2 ↔ decOn w q.2 k ≠ w k := by
          constructor
          · intro hk
            have hi_not : i ∉ q.2 := fun hi =>
              (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hq.2).1) hi)).1 rfl
            have hpos : ∀ j ∈ q.2, 0 < w j := fun j hj => hwpos j (fun hji => hi_not (hji ▸ hj))
            exact (decOn_lt_of_mem hpos hk).ne
          · intro hne
            by_contra hnot
            exact hne (decOn_eq_of_notMem w hnot)
        rw [hkp, hkq, heq]
      cases p; cases q
      simp only at h1 h2
      subst h1; subst h2; rfl
    have hval_p :
        ∀ p ∈ Pset,
          fhCharge H g w (decOn w p.2) =
            (1 : ℚ) / ((p.1.card : ℚ) * ((p.1.card - 1).choose p.2.card : ℚ)) := by
      intro p hp
      simp only [Pset, Finset.mem_sigma] at hp
      have hII : ∃ e ∈ M, ∃ S ∈ (e.erase i).powerset,
          (∀ f ∈ M, f ≠ e → ¬ S ⊆ f.erase i) ∧ decOn w p.2 = decOn w S :=
        ⟨p.1, hp.1, p.2, (Finset.mem_filter.mp hp.2).1, (Finset.mem_filter.mp hp.2).2, rfl⟩
      have hch_eq := fhCharge_eq_caseII (u := decOn w p.2) hw' hI hII
      rw [hch_eq]
      let e' := Classical.choose hII
      have he'M : e' ∈ M := (Classical.choose_spec hII).1
      let S' := Classical.choose (Classical.choose_spec hII).2
      have hS'spec := Classical.choose_spec (Classical.choose_spec hII).2
      have hq_mem : Sigma.mk e' S' ∈ Pset := by
        simp only [Pset, Finset.mem_sigma, Finset.mem_filter]
        exact ⟨he'M, hS'spec.1, hS'spec.2.1⟩
      have hpeq : p = Sigma.mk e' S' :=
        hinj (Finset.mem_coe.mpr (by simpa [Pset] using hp)) (Finset.mem_coe.mpr hq_mem) hS'spec.2.2
      exact congrArg
        (fun x : Sigma (fun _ : Finset (Fin (n + 1)) => Finset (Fin (n + 1))) =>
          (1 : ℚ) / ((x.1.card : ℚ) * ((x.1.card - 1).choose x.2.card : ℚ)))
        hpeq.symm
    have himg_sub : Pset.image (fun p => decOn w p.2) ⊆ isolatingSet H g ∩ layerOne n d := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      simp only [Pset, Finset.mem_sigma] at hp
      exact (hmap_good p.1 hp.1 p.2 hp.2).1
    calc
      (1 : ℚ) ≤ ∑ p ∈ Pset,
          (1 : ℚ) / ((p.1.card : ℚ) * ((p.1.card - 1).choose p.2.card : ℚ)) := hlem7_M
      _ = ∑ p ∈ Pset, fhCharge H g w (decOn w p.2) :=
        Finset.sum_congr rfl fun p hp => (hval_p p hp).symm
      _ = ∑ u ∈ Pset.image (fun p => decOn w p.2), fhCharge H g w u :=
        (Finset.sum_image hinj).symm
      _ ≤ ∑ u ∈ isolatingSet H g ∩ layerOne n d, fhCharge H g w u :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u _ _ => fhCharge_nonneg H g w u

/-- Key structural characterization of positive `fhCharge H g w u`:
recovers Case I vs Case II from `zeroSet u ⊆ e` (where `e` is the unique minimum
edge of `u`) and identifies the decremented set `S` and source `w`. -/
private lemma fhCharge_pos_cases {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hH_cl : IsClutter H)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g)
    {w u : Fin (n + 1) → Fin (d + 1)} {e : Finset (Fin (n + 1))}
    (hu_min : IsMinEdge H g u e)
    (hu_uniq : ∀ f, IsMinEdge H g u f → f = e)
    (hpos : 0 < fhCharge H g w u) :
    (¬ zeroSet u ⊆ e ∧ u = decOn w e ∧ (∀ k ∈ e, 0 < w k) ∧ fhCharge H g w u = 1) ∨
      (zeroSet u ⊆ e ∧
        ∃ i ∈ zeroSet u,
          zeroSet w = {i} ∧
          ∃ S ∈ (e.erase i).powerset,
            (zeroSet u).erase i ⊆ S ∧
            u = decOn w S ∧
            (∀ k ∈ S, 0 < w k) ∧
            fhCharge H g w u = (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ))) := by
  classical
  have hw' : ∃ i, zeroSet w = {i} := by
    by_contra hno
    rw [fhCharge_eq_zero_of_not_source hno] at hpos
    exact lt_irrefl 0 hpos
  let i := Classical.choose hw'
  have hi_eq : zeroSet w = {i} := Classical.choose_spec hw'
  have ⟨hwi0, hwpos⟩ := zeroSet_eq_singleton_spec hi_eq
  let M := minEdgeFamily H g w
  by_cases hI : ∃ e' ∈ M, i ∉ e'
  · left
    let e₀ := Classical.choose hI
    have he₀M : e₀ ∈ M := (Classical.choose_spec hI).1
    have hi_not : i ∉ e₀ := (Classical.choose_spec hI).2
    have hu_eq : u = decOn w e₀ := by
      by_contra hne
      dsimp only [e₀] at hne
      rw [fhCharge_eq_caseI hw' hI] at hpos
      simp only [hne, ↓reduceIte] at hpos
      exact lt_irrefl 0 hpos
    have hpos_e₀ : ∀ k ∈ e₀, 0 < w k := fun k hk => hwpos k (fun hki => hi_not (hki ▸ hk))
    have he₀_min : IsMinEdge H g w e₀ := (Finset.mem_filter.mp he₀M).2
    have hpriv_e₀ : ∀ f ∈ H, IsMinEdge H g w f → f ≠ e₀ → ¬ e₀ ⊆ f := fun f hfH _ hfne hsub =>
      hfne (hH_cl e₀ he₀_min.1 f hfH hsub).symm
    have hiso_e₀ := decOn_privatePair_isolates hg_mono he₀_min (Finset.Subset.refl e₀)
      hpos_e₀ hpriv_e₀
    have he_eq : e₀ = e := hu_uniq e₀ (hu_eq.symm ▸ hiso_e₀.1)
    rw [← he_eq]
    have hi_u : i ∈ zeroSet u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hu_eq, decOn_eq_of_notMem w hi_not, hwi0]
    have hnsub : ¬ zeroSet u ⊆ e₀ := fun hsub => hi_not (hsub hi_u)
    have hch1 : fhCharge H g w u = 1 := by
      rw [fhCharge_eq_caseI hw' hI]
      simp [hu_eq, e₀]
    exact ⟨hnsub, hu_eq, hpos_e₀, hch1⟩
  · right
    have hall_i : ∀ e' ∈ M, i ∈ e' := by
      intro e' he'
      by_contra hni
      exact hI ⟨e', he', hni⟩
    have hII : ∃ e' ∈ M, ∃ S ∈ (e'.erase i).powerset,
        (∀ f ∈ M, f ≠ e' → ¬ S ⊆ f.erase i) ∧ u = decOn w S := by
      by_contra hno
      rw [fhCharge_eq_caseII_zero hw' hI hno] at hpos
      exact lt_irrefl 0 hpos
    let e' := Classical.choose hII
    have he'M : e' ∈ M := (Classical.choose_spec hII).1
    let S := Classical.choose (Classical.choose_spec hII).2
    have hSspec := Classical.choose_spec (Classical.choose_spec hII).2
    have hS_sub_er : S ⊆ e'.erase i := Finset.mem_powerset.mp hSspec.1
    have hS_sub : S ⊆ e' := hS_sub_er.trans (Finset.erase_subset i e')
    have hi_not_S : i ∉ S := fun hi => (Finset.mem_erase.mp (hS_sub_er hi)).1 rfl
    have hpos_S : ∀ k ∈ S, 0 < w k := fun k hk => hwpos k (fun hki => hi_not_S (hki ▸ hk))
    have hpriv_S : ∀ f ∈ H, IsMinEdge H g w f → f ≠ e' → ¬ S ⊆ f := by
      intro f hfH hfmin hfne hSf
      have hfM : f ∈ M := Finset.mem_filter.mpr ⟨hfH, hfmin⟩
      exact hSspec.2.1 f hfM hfne fun k hk =>
        Finset.mem_erase.mpr ⟨fun hki => hi_not_S (hki ▸ hk), hSf hk⟩
    have hiso_S := decOn_privatePair_isolates hg_mono (Finset.mem_filter.mp he'M).2
      hS_sub hpos_S hpriv_S
    have he_eq : e' = e := hu_uniq e' (hSspec.2.2.symm ▸ hiso_S.1)
    have hzu_sub : zeroSet u ⊆ e := by
      intro k hk
      have huk0 : u k = 0 := (Finset.mem_filter.mp hk).2
      rw [hSspec.2.2] at huk0
      by_cases hkS : k ∈ S
      · rw [← he_eq]; exact hS_sub hkS
      · rw [decOn_eq_of_notMem w hkS] at huk0
        have hki : k = i := by
          have : k ∈ zeroSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huk0⟩
          rw [hi_eq] at this
          exact Finset.mem_singleton.mp this
        subst hki
        rw [← he_eq]
        exact hall_i e' he'M
    have hi_zu : i ∈ zeroSet u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hSspec.2.2, decOn_eq_of_notMem w hi_not_S, hwi0]
    have hzu_er_sub : (zeroSet u).erase i ⊆ S := by
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have huk0 : u k = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
      by_contra hkS
      rw [hSspec.2.2, decOn_eq_of_notMem w hkS] at huk0
      have hposk : 0 < w k := hwpos k hki
      rw [huk0] at hposk
      exact lt_irrefl 0 hposk
    have hch_eq :
        fhCharge H g w u = (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) := by
      rw [fhCharge_eq_caseII hw' hI hII]
      change (1 : ℚ) / ((e'.card : ℚ) * ((e'.card - 1).choose S.card : ℚ)) = _
      rw [he_eq]
    refine ⟨hzu_sub, i, hi_zu, hi_eq, S, ?_, hzu_er_sub, hSspec.2.2, hpos_S, hch_eq⟩
    rw [← he_eq]
    exact hSspec.1

private lemma fhCharge_incoming_le_one {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hH_cl : IsClutter H)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g)
    {u : Fin (n + 1) → Fin (d + 1)} (hu : u ∈ isolatingSet H g ∩ layerOne n d) :
    ∑ w ∈ sources n d, fhCharge H g w u ≤ (1 : ℚ) := by
  classical
  have hu_iso : IsIsolating H g u := mem_isolatingSet_iff.mp (Finset.mem_inter.mp hu).1
  have hu_l1 : ∃ i, u i = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  rcases hu_iso with ⟨e, hu_min, hu_uniq⟩
  let Wpos := (sources n d).filter (fun w => 0 < fhCharge H g w u)
  have hsum_eq :
      ∑ w ∈ sources n d, fhCharge H g w u = ∑ w ∈ Wpos, fhCharge H g w u := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => ?_).symm
    have hle : fhCharge H g w u ≤ 0 := by
      simp only [Finset.mem_filter, hw, true_and, not_lt] at hnot
      exact hnot
    exact le_antisymm hle (fhCharge_nonneg H g w u)
  rw [hsum_eq]
  by_cases hsub : zeroSet u ⊆ e
  · -- Case B: `zeroSet u ⊆ e`
    have hzu_ne : (zeroSet u).Nonempty := by
      rcases hu_l1 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    -- Map each `w ∈ Wpos` injectively to `(i, S)` in `Σ i ∈ zeroSet u, {S ⊆ e.erase i | (zeroSet u).erase i ⊆ S}`
    let Tset := (zeroSet u).sigma (fun i =>
      (e.erase i).powerset.filter (fun S => (zeroSet u).erase i ⊆ S))
    have hspec : ∀ w ∈ Wpos,
        ∃ p ∈ Tset,
          u = decOn w p.2 ∧
          (∀ k ∈ p.2, 0 < w k) ∧
          fhCharge H g w u = (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose p.2.card : ℚ)) := by
      intro w hw
      have hpos : 0 < fhCharge H g w u := (Finset.mem_filter.mp hw).2
      rcases fhCharge_pos_cases hH_cl hg_mono hu_min hu_uniq hpos with
        ⟨hnsub, _, _, _⟩ | ⟨_, i, hi_zu, _, S, hS_pow, hS_sup, hu_dec, hpos_S, hch⟩
      · exact (hnsub hsub).elim
      · refine ⟨⟨i, S⟩, ?_, hu_dec, hpos_S, hch⟩
        simp only [Tset, Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hi_zu, hS_pow, hS_sup⟩
    let φ : (Fin (n + 1) → Fin (d + 1)) → Sigma (fun _ : Fin (n + 1) => Finset (Fin (n + 1))) :=
      fun w => if hw : w ∈ Wpos then Classical.choose (hspec w hw) else ⟨0, ∅⟩
    have hφ_mem : ∀ w ∈ Wpos, φ w ∈ Tset := by
      intro w hw
      simp only [φ, dif_pos hw]
      exact (Classical.choose_spec (hspec w hw)).1
    have hφ_inj : Set.InjOn φ (↑Wpos) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hw₁' : w₁ ∈ Wpos := Finset.mem_coe.mp hw₁
      have hw₂' : w₂ ∈ Wpos := Finset.mem_coe.mp hw₂
      simp only [φ, dif_pos hw₁', dif_pos hw₂'] at heq
      have hs1 := (Classical.choose_spec (hspec w₁ hw₁')).2
      have hs2 := (Classical.choose_spec (hspec w₂ hw₂')).2
      have hS : (Classical.choose (hspec w₁ hw₁')).2 = (Classical.choose (hspec w₂ hw₂')).2 :=
        congrArg Sigma.snd heq
      have hdec : decOn w₁ (Classical.choose (hspec w₁ hw₁')).2 =
          decOn w₂ (Classical.choose (hspec w₁ hw₁')).2 := by
        rw [← hs1.1, hS, ← hs2.1]
      exact decOn_injective_source hs1.2.1 (hS.symm ▸ hs2.2.1) hdec
    have hle_T :
        ∑ w ∈ Wpos, fhCharge H g w u ≤
          ∑ p ∈ Tset, (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose p.2.card : ℚ)) := by
      have hcongr :
          ∑ w ∈ Wpos, fhCharge H g w u =
            ∑ w ∈ Wpos, (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose (φ w).2.card : ℚ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        simp only [φ, dif_pos hw]
        exact (Classical.choose_spec (hspec w hw)).2.2.2
      have himg_sum :
          ∑ w ∈ Wpos, (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose (φ w).2.card : ℚ)) =
            ∑ p ∈ Wpos.image φ, (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose p.2.card : ℚ)) :=
        (Finset.sum_image (f := fun p : Sigma (fun _ : Fin (n + 1) => Finset (Fin (n + 1))) =>
          (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose p.2.card : ℚ))) hφ_inj).symm
      rw [hcongr, himg_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
      exact hφ_mem w hw
    -- Evaluate the sum over `Tset` using Faber–Harris Lemma 6!
    have heval :
        ∑ p ∈ Tset, (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose p.2.card : ℚ)) = 1 := by
      rw [Finset.sum_sigma]
      have hinner :
          ∀ i ∈ zeroSet u,
            ∑ S ∈ (e.erase i).powerset.filter (fun S => (zeroSet u).erase i ⊆ S),
                (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) =
              (1 : ℚ) / ((zeroSet u).card : ℚ) := by
        intro i hi
        have hie : i ∈ e := hsub hi
        have hcard_er : (e.erase i).card = e.card - 1 := Finset.card_erase_of_mem hie
        have hcard_add : (e.erase i).card + 1 = e.card := Finset.card_erase_add_one hie
        have hzu_add : ((zeroSet u).erase i).card + 1 = (zeroSet u).card :=
          Finset.card_erase_add_one hi
        have hsub_er : (zeroSet u).erase i ⊆ e.erase i := Finset.erase_subset_erase i hsub
        have hfact :
            ∑ S ∈ (e.erase i).powerset.filter (fun S => (zeroSet u).erase i ⊆ S),
                (1 : ℚ) / ((e.card : ℚ) * ((e.card - 1).choose S.card : ℚ)) =
              ((1 : ℚ) / (e.card : ℚ)) *
                ∑ S ∈ (e.erase i).powerset.filter (fun S => (zeroSet u).erase i ⊆ S),
                  (1 : ℚ) / ((e.erase i).card.choose S.card : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [hcard_er]
          ring
        rw [hfact, sum_inv_choose_superset hsub_er, hcard_add, hzu_add]
        have he_ne : (e.card : ℚ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr ⟨i, hie⟩).ne'
        field_simp [he_ne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hzu_ne_q : ((zeroSet u).card : ℚ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hzu_ne).ne'
      field_simp [hzu_ne_q]
    linarith
  · -- Case A: `¬ zeroSet u ⊆ e` — at most one source `w` sends charge `1`
    have hcard_le_one : Wpos.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      rcases fhCharge_pos_cases hH_cl hg_mono hu_min hu_uniq (Finset.mem_filter.mp hw₁).2 with
        ⟨_, hdec1, hpos1, _⟩ | ⟨hsub1, _⟩
      · rcases fhCharge_pos_cases hH_cl hg_mono hu_min hu_uniq (Finset.mem_filter.mp hw₂).2 with
          ⟨_, hdec2, hpos2, _⟩ | ⟨hsub2, _⟩
        · exact decOn_injective_source hpos1 hpos2 (hdec1.symm.trans hdec2)
        · exact (hsub hsub2).elim
      · exact (hsub hsub1).elim
    have hval1 : ∀ w ∈ Wpos, fhCharge H g w u = 1 := by
      intro w hw
      rcases fhCharge_pos_cases hH_cl hg_mono hu_min hu_uniq (Finset.mem_filter.mp hw).2 with
        ⟨_, _, _, h1⟩ | ⟨hsub1, _⟩
      · exact h1
      · exact (hsub hsub1).elim
    rw [Finset.sum_congr rfl hval1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard_le_one

private lemma layerOne_bound_of_clutter {n d : ℕ}
    {H : Finset (Finset (Fin (n + 1)))} (hH_ne : H.Nonempty) (hH_cl : IsClutter H)
    {g : Fin (d + 1) → ℝ} (hg_mono : StrictMono g) :
    layerOneIsoBound n d ≤ (isolatingSet H g ∩ layerOne n d).card := by
  have h1 :
      ((sources n d).card : ℚ) ≤
        ∑ w ∈ sources n d, ∑ u ∈ isolatingSet H g ∩ layerOne n d, fhCharge H g w u := by
    calc
      ((sources n d).card : ℚ) = ∑ _w ∈ sources n d, (1 : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ w ∈ sources n d, ∑ u ∈ isolatingSet H g ∩ layerOne n d, fhCharge H g w u :=
        Finset.sum_le_sum fun w hw => fhCharge_outgoing_ge_one hH_ne hH_cl hg_mono hw
  have h2 :
      ∑ u ∈ isolatingSet H g ∩ layerOne n d, ∑ w ∈ sources n d, fhCharge H g w u ≤
        ((isolatingSet H g ∩ layerOne n d).card : ℚ) := by
    calc
      ∑ u ∈ isolatingSet H g ∩ layerOne n d, ∑ w ∈ sources n d, fhCharge H g w u
          ≤ ∑ _u ∈ isolatingSet H g ∩ layerOne n d, (1 : ℚ) :=
        Finset.sum_le_sum fun u hu => fhCharge_incoming_le_one hH_cl hg_mono hu
      _ = ((isolatingSet H g ∩ layerOne n d).card : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm] at h1
  have hq : ((sources n d).card : ℚ) ≤ ((isolatingSet H g ∩ layerOne n d).card : ℚ) :=
    h1.trans h2
  have hnat : (sources n d).card ≤ (isolatingSet H g ∩ layerOne n d).card := by
    exact_mod_cast hq
  rwa [card_sources] at hnat

theorem faber_harris_layerOne_bound {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    layerOneIsoBound n d ≤ (isolatingSet H g ∩ layerOne n d).card := by
  rcases isolatingSet_minEdges H g hg_pos with ⟨hcl, hne, heq⟩
  rw [← heq]
  exact layerOne_bound_of_clutter (hne hH) hcl hg_mono

/-! ### Part D: Universal Restriction `X = W_1 \ {0^N}` (Part 2 Lower Bound) -/

private lemma layerOne_eq_insert_strictLayerOne (n d : ℕ) :
    layerOne n d = insert (fun _ => (0 : Fin (d + 1))) (strictLayerOne n d) := by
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

private lemma allZero_notMem_strictLayerOne (n d : ℕ) :
    (fun _ : Fin (n + 1) => (0 : Fin (d + 1))) ∉ strictLayerOne n d := by
  simp [strictLayerOne]

private lemma sources_subset_strictLayerOne {n d : ℕ} (hn : 1 ≤ n) :
    sources n d ⊆ strictLayerOne n d := by
  intro w hw
  rcases mem_sources_iff.mp hw with ⟨i, hi⟩
  have ⟨hwi0, hwpos⟩ := zeroSet_eq_singleton_spec hi
  have hj : ∃ j : Fin (n + 1), j ≠ i := by
    by_cases h0 : i = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      subst h0
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · exact ⟨0, Ne.symm h0⟩
  rcases hj with ⟨j, hji⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hwi0⟩, ⟨j, hwpos j hji⟩⟩

theorem strictLayerOne_isolation_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    layerOneIsoBound n d ≤ (isolatingSet H g ∩ strictLayerOne n d).card := by
  rcases isolatingSet_minEdges H g hg_pos with ⟨hcl, hne, heq⟩
  rw [← heq]
  set C := minEdges H
  have hC_ne : C.Nonempty := hne hH
  let z0 : Fin (n + 1) → Fin (d + 1) := fun _ => 0
  by_cases hz0 : z0 ∈ isolatingSet C g
  · have hz0_iso : IsIsolating C g z0 := mem_isolatingSet_iff.mp hz0
    rcases hz0_iso with ⟨e, he_min, he_uniq⟩
    -- At `z0`, `edgeWeight g z0 f = f.card * g 0`, so `e` is the unique smallest edge of `C`.
    have he_lt_card : ∀ f ∈ C, f ≠ e → e.card < f.card := by
      intro f hfC hfne
      have hle : edgeWeight g z0 e ≤ edgeWeight g z0 f := he_min.2 f hfC
      have hlt : edgeWeight g z0 e < edgeWeight g z0 f := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          apply hfne
          apply he_uniq f ⟨hfC, fun h' hh' => ?_⟩
          rw [← h]
          exact he_min.2 h' hh'
      have hwe : edgeWeight g z0 e = (e.card : ℝ) * g 0 := by
        simp [edgeWeight, z0, nsmul_eq_mul]
      have hwf : edgeWeight g z0 f = (f.card : ℝ) * g 0 := by
        simp [edgeWeight, z0, nsmul_eq_mul]
      rw [hwe, hwf] at hlt
      have hltR : (e.card : ℝ) < (f.card : ℝ) := lt_of_mul_lt_mul_right hlt (hg_pos 0).le
      exact_mod_cast hltR
    by_cases hbig : n ≤ e.card
    · -- Subcase `|e| ≥ N - 1`: `C = {e}`, so every vector in `X` isolates `C`
      have hC_sing : C = {e} := by
        ext f
        simp only [Finset.mem_singleton]
        constructor
        · intro hfC
          by_contra hfne
          have hlt := he_lt_card f hfC hfne
          have hle_univ : f.card ≤ n + 1 := by
            simpa using Finset.card_le_univ f
          have hf_card : f.card = n + 1 := by omega
          have hf_univ : f = Finset.univ :=
            Finset.eq_univ_of_card f (by simpa using hf_card)
          have hef : e ⊆ f := by rw [hf_univ]; exact Finset.subset_univ e
          exact hfne (hcl e he_min.1 f hfC hef).symm
        · rintro rfl; exact he_min.1
      have hsub : strictLayerOne n d ⊆ isolatingSet C g ∩ strictLayerOne n d := by
        intro w hw
        refine Finset.mem_inter.mpr ⟨?_, hw⟩
        refine mem_isolatingSet_iff.mpr ⟨e, ?_, ?_⟩
        · refine ⟨he_min.1, fun f hf => ?_⟩
          rw [hC_sing, Finset.mem_singleton] at hf
          subst hf; exact le_rfl
        · intro f hf
          have hf' := hf.1
          rwa [hC_sing, Finset.mem_singleton] at hf'
      calc
        layerOneIsoBound n d = (sources n d).card := (card_sources n d).symm
        _ ≤ (strictLayerOne n d).card := Finset.card_le_card (sources_subset_strictLayerOne hn)
        _ ≤ (isolatingSet C g ∩ strictLayerOne n d).card := Finset.card_le_card hsub
    · -- Subcase `|e| ≤ N - 2`: `z0` receives zero charge from every source `w ∈ sources n d`
      have hzero_charge : ∀ w ∈ sources n d, fhCharge C g w z0 = 0 := by
        intro w hw
        by_contra hne0
        have hpos : 0 < fhCharge C g w z0 :=
          lt_of_le_of_ne (fhCharge_nonneg C g w z0) (Ne.symm hne0)
        rcases mem_sources_iff.mp hw with ⟨i₀, hi₀⟩
        -- Both Case I and Case II only decrement coordinates inside `e`
        have hcomp_zero : ∀ k, k ∉ e → w k = 0 := by
          rcases fhCharge_pos_cases hcl hg_mono he_min he_uniq hpos with
            ⟨_, hdec, _, _⟩ | ⟨_, i, _, _, S, hS_pow, _, hdec, _, _⟩
          · intro k hke
            have hk := congrFun hdec k
            simpa [z0, decOn, hke] using hk.symm
          · intro k hke
            have hkS : k ∉ S := fun hkS =>
              hke (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hS_pow hkS))
            have hk := congrFun hdec k
            simpa [z0, decOn, hkS] using hk.symm
        have hcompl_sub : Finset.univ \ e ⊆ zeroSet w := by
          intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_zero k (Finset.mem_sdiff.mp hk).2⟩
        have hcard_le : (Finset.univ \ e).card ≤ (zeroSet w).card :=
          Finset.card_le_card hcompl_sub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ,
          Fintype.card_fin, hi₀, Finset.card_singleton] at hcard_le
        omega
      have hpart_inter :
          isolatingSet C g ∩ layerOne n d =
            insert z0 (isolatingSet C g ∩ strictLayerOne n d) := by
        rw [layerOne_eq_insert_strictLayerOne]
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hwC, rfl | hwX⟩
          · left; rfl
          · right; exact ⟨hwC, hwX⟩
        · rintro (rfl | ⟨hwC, hwX⟩)
          · exact ⟨hz0, Or.inl rfl⟩
          · exact ⟨hwC, Or.inr hwX⟩
      have hz0_not_X : z0 ∉ isolatingSet C g ∩ strictLayerOne n d := fun h =>
        allZero_notMem_strictLayerOne n d (Finset.mem_inter.mp h).2
      have hout_X :
          ∀ w ∈ sources n d,
            (1 : ℚ) ≤ ∑ u ∈ isolatingSet C g ∩ strictLayerOne n d, fhCharge C g w u := by
        intro w hw
        have h1 := fhCharge_outgoing_ge_one hC_ne hcl hg_mono hw
        rw [hpart_inter, Finset.sum_insert hz0_not_X, hzero_charge w hw, zero_add] at h1
        exact h1
      have hin_X :
          ∀ u ∈ isolatingSet C g ∩ strictLayerOne n d,
            ∑ w ∈ sources n d, fhCharge C g w u ≤ (1 : ℚ) := by
        intro u hu
        have hu1 : u ∈ isolatingSet C g ∩ layerOne n d := by
          rw [hpart_inter]; exact Finset.mem_insert_of_mem hu
        exact fhCharge_incoming_le_one hcl hg_mono hu1
      have hsum1 :
          ((sources n d).card : ℚ) ≤
            ∑ w ∈ sources n d, ∑ u ∈ isolatingSet C g ∩ strictLayerOne n d, fhCharge C g w u := by
        calc
          ((sources n d).card : ℚ) = ∑ _w ∈ sources n d, (1 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ _ := Finset.sum_le_sum hout_X
      have hsum2 :
          ∑ u ∈ isolatingSet C g ∩ strictLayerOne n d, ∑ w ∈ sources n d, fhCharge C g w u ≤
            ((isolatingSet C g ∩ strictLayerOne n d).card : ℚ) := by
        calc
          _ ≤ ∑ _u ∈ isolatingSet C g ∩ strictLayerOne n d, (1 : ℚ) :=
            Finset.sum_le_sum hin_X
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_comm] at hsum1
      have hnat : (sources n d).card ≤ (isolatingSet C g ∩ strictLayerOne n d).card := by
        exact_mod_cast (hsum1.trans hsum2)
      rwa [card_sources] at hnat
  · -- `z0` does not isolate `C`, so `Z ∩ W_1 = Z ∩ X`
    have heq_inter :
        isolatingSet C g ∩ strictLayerOne n d = isolatingSet C g ∩ layerOne n d := by
      rw [layerOne_eq_insert_strictLayerOne]
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hwC, hwX⟩; exact ⟨hwC, Or.inr hwX⟩
      · rintro ⟨hwC, rfl | hwX⟩
        · exact (hz0 hwC).elim
        · exact ⟨hwC, hwX⟩
    rw [heq_inter]
    exact layerOne_bound_of_clutter hC_ne hcl hg_mono

/-! ### Part E: Layer Decomposition and Total Bound (Faber–Harris Theorem 1 + §5) -/

private def layerAt (n d : ℕ) (j : Fin (d + 1)) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => (∀ i, j ≤ w i) ∧ (∃ i, w i = j))

private lemma layerAt_card_eq_layerOne {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (g : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    let gj : Fin (d - j.val + 1) → ℝ :=
      fun a => g ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    (isolatingSet H g ∩ layerAt n d j).card =
      (isolatingSet H gj ∩ layerOne n (d - j.val)).card := by
  classical
  intro gj
  refine Finset.card_nbij'
    (fun w i => ⟨(w i).val - j.val, by have := (w i).isLt; omega⟩)
    (fun w' i => ⟨(w' i).val + j.val, by have := (w' i).isLt; have := j.isLt; omega⟩)
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, isolatingSet, layerAt, layerOne,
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
    simp only [Finset.mem_coe, Finset.mem_inter, isolatingSet, layerAt, layerOne,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rcases hw' with ⟨hw'_iso, ⟨i₀, hi₀⟩⟩
    have hwt : ∀ e, edgeWeight g
        (fun i => ⟨(w' i).val + j.val, by have := (w' i).isLt; have := j.isLt; omega⟩) e =
        edgeWeight gj w' e := by
      intro e
      rfl
    refine ⟨?_, fun i => by simp [Fin.le_def], ⟨i₀, Fin.ext (by simp [hi₀])⟩⟩
    exact existsUnique_congr (fun e => by simp [IsMinEdge, hwt]) |>.mpr hw'_iso
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_inter, layerAt, Finset.mem_filter, Finset.mem_univ,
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

private lemma sum_layerOneIsoBound_eq_total (n d : ℕ) :
    ∑ j : Fin (d + 1), layerOneIsoBound n (d - j.val) = totalIsoBound n d := by
  simp only [layerOneIsoBound, totalIsoBound, ← Finset.mul_sum]
  congr 1
  have hrev :
      ∑ j : Fin (d + 1), (d - j.val) ^ n = ∑ j : Fin (d + 1), (Fin.rev j).val ^ n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.rev j).val = d - j.val := by
      rw [Fin.val_rev]
      omega
    rw [hj]
  rw [hrev]
  have hperm : ∑ j : Fin (d + 1), (Fin.rev j).val ^ n = ∑ j : Fin (d + 1), j.val ^ n :=
    Equiv.sum_comp (Fin.revPerm (n := d + 1)) (fun j : Fin (d + 1) => j.val ^ n)
  rw [hperm, Fin.sum_univ_eq_sum_range (fun k => k ^ n) (d + 1)]

private lemma card_eq_sum_layerAt {n d : ℕ} (S : Finset (Fin (n + 1) → Fin (d + 1))) :
    S.card = ∑ j : Fin (d + 1), (S ∩ layerAt n d j).card := by
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))))
        (fun j => S ∩ layerAt n d j) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2
    rcases h1.2 with ⟨i₁, hi₁⟩
    rcases h2.2 with ⟨i₂, hi₂⟩
    have h12 : j₁ ≤ j₂ := hi₂ ▸ h1.1 i₂
    have h21 : j₂ ≤ j₁ := hi₁ ▸ h2.1 i₁
    exact hne (le_antisymm h12 h21)
  have hunion : S = Finset.univ.biUnion (fun j => S ∩ layerAt n d j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, layerAt,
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

theorem faber_harris_total_bound {n d : ℕ}
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    totalIsoBound n d ≤ (isolatingSet H g).card := by
  rw [← sum_layerOneIsoBound_eq_total n d, card_eq_sum_layerAt (isolatingSet H g)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [layerAt_card_eq_layerOne H g j]
  let gj : Fin (d - j.val + 1) → ℝ :=
    fun a => g ⟨a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
  have hgj_mono : StrictMono gj := fun a b hab =>
    hg_mono (Fin.lt_def.mpr (by dsimp only; exact Nat.add_lt_add_right hab j.val))
  have hgj_pos : ∀ a, 0 < gj a := fun a => hg_pos _
  exact faber_harris_layerOne_bound H hH gj hgj_mono hgj_pos

end IsolationExtremals
