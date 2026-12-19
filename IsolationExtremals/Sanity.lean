/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`IsolationExtremals.Sanity`)

Standalone tests against `Challenge.lean` (zero extra imports):
* Hypothesis-satisfiability witnesses for all eight compared theorems.
* Affirmative and negative tests covering all 14 project-local specification
  definitions in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace IsolationExtremals.Sanity

open IsolationExtremals

/-- Standard strictly increasing positive vertex score `g(a) = a + 1`. -/
def gStd (D : ℕ) : Fin D → ℝ := fun a => (a.val : ℝ) + 1

private lemma gStd_strictMono (D : ℕ) : StrictMono (gStd D) := by
  intro a b hab
  dsimp only [gStd]
  exact add_lt_add_left (Nat.cast_lt.mpr hab) 1

private lemma gStd_pos (D : ℕ) : ∀ a : Fin D, 0 < gStd D a := by
  intro a
  dsimp only [gStd]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

private lemma singletonHypergraph_nonempty (N : ℕ) (hN : 1 ≤ N) :
    (singletonHypergraph N).Nonempty :=
  ⟨{⟨0, hN⟩}, Finset.mem_image.mpr ⟨⟨0, hN⟩, Finset.mem_univ _, rfl⟩⟩

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- Hypothesis-satisfiability witness for `isolatingSet_minEdges`. -/
theorem isolatingSet_minEdges_nonvacuous :
    ∃ (n d : ℕ) (_ : Finset (Finset (Fin n))) (g : Fin d → ℝ)
      (_ : ∀ a, 0 < g a), True :=
  ⟨2, 2, singletonHypergraph 2, gStd 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `faber_harris_layerOne_bound`. -/
theorem faber_harris_layerOne_bound_nonvacuous :
    ∃ (n d : ℕ) (H : Finset (Finset (Fin (n + 1)))) (_ : H.Nonempty)
      (g : Fin (d + 1) → ℝ) (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, singletonHypergraph 2, singletonHypergraph_nonempty 2 (by omega),
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `faber_harris_total_bound`. -/
theorem faber_harris_total_bound_nonvacuous :
    ∃ (n d : ℕ) (H : Finset (Finset (Fin (n + 1)))) (_ : H.Nonempty)
      (g : Fin (d + 1) → ℝ) (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, singletonHypergraph 2, singletonHypergraph_nonempty 2 (by omega),
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `extremalClutters_attain_bound`. -/
theorem extremalClutters_attain_bound_nonvacuous :
    ∃ (n d : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ d) (H : Finset (Finset (Fin (n + 1))))
      (_ : IsExtremalClutter H) (g : Fin (d + 1) → ℝ)
      (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, le_refl 1, le_refl 1, singletonHypergraph 2, Or.inl rfl,
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `isolation_equality_classification`. -/
theorem isolation_equality_classification_nonvacuous :
    ∃ (n d : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ d) (H : Finset (Finset (Fin (n + 1))))
      (_ : H.Nonempty) (g : Fin (d + 1) → ℝ)
      (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, le_refl 1, le_refl 1, singletonHypergraph 2,
    singletonHypergraph_nonempty 2 (by omega),
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `strictLayerOne_isolation_lower_bound`. -/
theorem strictLayerOne_isolation_lower_bound_nonvacuous :
    ∃ (n d : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ d) (H : Finset (Finset (Fin (n + 1))))
      (_ : H.Nonempty) (g : Fin (d + 1) → ℝ)
      (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, le_refl 1, le_refl 1, singletonHypergraph 2,
    singletonHypergraph_nonempty 2 (by omega),
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `singleton_attains_layerOne_and_strictLayerOne`. -/
theorem singleton_attains_layerOne_and_strictLayerOne_nonvacuous :
    ∃ (n d : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ d) (g : Fin (d + 1) → ℝ)
      (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, le_refl 1, le_refl 1, gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-- Hypothesis-satisfiability witness for `strictLayerOne_improves_conditioning`. -/
theorem strictLayerOne_improves_conditioning_nonvacuous :
    ∃ (n d : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ d) (H : Finset (Finset (Fin (n + 1))))
      (_ : H.Nonempty) (g : Fin (d + 1) → ℝ)
      (_ : StrictMono g) (_ : ∀ a, 0 < g a), True :=
  ⟨1, 1, le_refl 1, le_refl 1, singletonHypergraph 2,
    singletonHypergraph_nonempty 2 (by omega),
    gStd 2, gStd_strictMono 2, gStd_pos 2, trivial⟩

/-! ### Affirmative and Negative Tests Covering All 14 Definitions -/

/-- Test weight vector `(0, 1)` on `Fin 2 → Fin 2`. -/
def w01 : Fin 2 → Fin 2 := fun i => i

theorem sanity_pos_edgeWeight_singleton :
    edgeWeight (gStd 2) w01 ({0} : Finset (Fin 2)) = 1 := by
  simp [edgeWeight, gStd, w01]

theorem sanity_neg_edgeWeight_nonzero :
    edgeWeight (gStd 2) w01 ({1} : Finset (Fin 2)) ≠ 1 := by
  have hlt : edgeWeight (gStd 2) w01 ({0} : Finset (Fin 2)) <
      edgeWeight (gStd 2) w01 ({1} : Finset (Fin 2)) := by
    simp only [edgeWeight, Finset.sum_singleton]
    exact gStd_strictMono 2 (by decide : (0 : Fin 2) < 1)
  rw [sanity_pos_edgeWeight_singleton] at hlt
  exact ne_of_gt hlt

theorem sanity_pos_isMinEdge_S2 :
    IsMinEdge (singletonHypergraph 2) (gStd 2) w01 {0} := by
  refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, ?_⟩
  intro f hf
  rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
  simp only [edgeWeight, Finset.sum_singleton]
  exact (gStd_strictMono 2).monotone (Fin.zero_le (w01 j))

theorem sanity_neg_isMinEdge_S2 :
    ¬ IsMinEdge (singletonHypergraph 2) (gStd 2) w01 {1} := by
  rintro ⟨_, hle⟩
  have h := hle {0} (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have hlt : edgeWeight (gStd 2) w01 {0} < edgeWeight (gStd 2) w01 {1} := by
    simp only [edgeWeight, Finset.sum_singleton]
    exact gStd_strictMono 2 (by decide : (0 : Fin 2) < 1)
  exact not_lt_of_ge h hlt

theorem sanity_pos_isIsolating_S2 :
    IsIsolating (singletonHypergraph 2) (gStd 2) w01 := by
  refine ⟨{0}, sanity_pos_isMinEdge_S2, ?_⟩
  intro f hf
  rcases Finset.mem_image.mp hf.1 with ⟨j, _, rfl⟩
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.cases with
    | zero => exact absurd hf sanity_neg_isMinEdge_S2
    | succ m => exact Fin.elim0 m

theorem sanity_neg_isIsolating_S2_tie :
    ¬ IsIsolating (singletonHypergraph 2) (gStd 2) (fun _ => (0 : Fin 2)) := by
  rintro ⟨e, _, huniq⟩
  have h0 : IsMinEdge (singletonHypergraph 2) (gStd 2) (fun _ => (0 : Fin 2)) {0} := by
    refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, fun f hf => ?_⟩
    rcases Finset.mem_image.mp hf with ⟨_, _, rfl⟩
    simp [edgeWeight]
  have h1 : IsMinEdge (singletonHypergraph 2) (gStd 2) (fun _ => (0 : Fin 2)) {1} := by
    refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, fun f hf => ?_⟩
    rcases Finset.mem_image.mp hf with ⟨_, _, rfl⟩
    simp [edgeWeight]
  have heq : ({0} : Finset (Fin 2)) = {1} := (huniq {0} h0).trans (huniq {1} h1).symm
  exact absurd heq (by decide)

theorem sanity_pos_isClutter_S2 :
    IsClutter (singletonHypergraph 2) := by
  intro e he f hf hef
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
  have hij : i = j := Finset.mem_singleton.mp (hef (Finset.mem_singleton_self i))
  rw [hij]

theorem sanity_neg_isClutter_nested :
    ¬ IsClutter ({{0}, {0, 1}} : Finset (Finset (Fin 2))) := by
  intro hcl
  have heq := hcl {0} (by decide) {0, 1} (by decide) (by decide)
  exact absurd heq (by decide)

theorem sanity_pos_minEdges_drops_superset :
    minEdges ({{0}, {0, 1}} : Finset (Finset (Fin 2))) = {{0}} := by
  decide

theorem sanity_neg_minEdges_excludes_superset :
    ({0, 1} : Finset (Fin 2)) ∉ minEdges ({{0}, {0, 1}} : Finset (Finset (Fin 2))) := by
  decide

theorem sanity_pos_isolatingSet_mem :
    w01 ∈ isolatingSet (singletonHypergraph 2) (gStd 2) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sanity_pos_isIsolating_S2⟩

theorem sanity_neg_isolatingSet_notMem :
    (fun _ : Fin 2 => (0 : Fin 2)) ∉ isolatingSet (singletonHypergraph 2) (gStd 2) := by
  classical
  intro hm
  exact sanity_neg_isIsolating_S2_tie (Finset.mem_filter.mp hm).2

theorem sanity_pos_layerOne_allZero :
    (fun _ : Fin 2 => (0 : Fin 2)) ∈ layerOne 1 1 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩

theorem sanity_neg_layerOne_allOne :
    (fun _ : Fin 2 => (1 : Fin 2)) ∉ layerOne 1 1 := by
  intro hm
  rcases (Finset.mem_filter.mp hm).2 with ⟨_, h⟩
  dsimp only at h
  exact absurd h (by decide)

theorem sanity_pos_strictLayerOne_w01 :
    w01 ∈ strictLayerOne 1 1 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩, ⟨1, by decide⟩⟩

theorem sanity_neg_strictLayerOne_allZero :
    (fun _ : Fin 2 => (0 : Fin 2)) ∉ strictLayerOne 1 1 := by
  intro hm
  rcases (Finset.mem_filter.mp hm).2.2 with ⟨_, h⟩
  dsimp only at h
  exact absurd h (by decide)

theorem sanity_pos_totalIsoBound_n4_d3 :
    totalIsoBound 3 2 = 36 := by
  decide

theorem sanity_neg_totalIsoBound_ne :
    totalIsoBound 1 1 ≠ 3 := by
  decide

theorem sanity_pos_layerOneIsoBound_n3_d3 :
    layerOneIsoBound 2 2 = 12 := by
  decide

theorem sanity_neg_layerOneIsoBound_ne :
    layerOneIsoBound 1 1 ≠ 1 := by
  decide

theorem sanity_pos_singletonHypergraph_mem :
    ({0} : Finset (Fin 2)) ∈ singletonHypergraph 2 := by
  decide

theorem sanity_neg_singletonHypergraph_notMem :
    ({0, 1} : Finset (Fin 2)) ∉ singletonHypergraph 2 := by
  decide

theorem sanity_pos_coSingletonHypergraph_eq_S2 :
    coSingletonHypergraph 2 = singletonHypergraph 2 := by
  decide

theorem sanity_neg_coSingletonHypergraph_S3 :
    ({0} : Finset (Fin 3)) ∉ coSingletonHypergraph 3 := by
  decide

theorem sanity_pos_isFourCycle_canonical :
    IsFourCycle ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) :=
  ⟨Equiv.refl (Fin 4), rfl⟩

private lemma not_equiv_fin4_fin3 (e : Fin 4 ≃ Fin 3) : False := by
  have h01 : (e 0).val ≠ (e 1).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have h02 : (e 0).val ≠ (e 2).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have h03 : (e 0).val ≠ (e 3).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have h12 : (e 1).val ≠ (e 2).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have h13 : (e 1).val ≠ (e 3).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have h23 : (e 2).val ≠ (e 3).val := fun h => absurd (e.injective (Fin.ext h)) (by decide)
  have l0 := (e 0).isLt; have l1 := (e 1).isLt; have l2 := (e 2).isLt; have l3 := (e 3).isLt
  omega

theorem sanity_neg_isFourCycle_S3 :
    ¬ IsFourCycle (singletonHypergraph 3) := by
  rintro ⟨e, _⟩
  exact not_equiv_fin4_fin3 e

theorem sanity_pos_isExtremalClutter_C4 :
    IsExtremalClutter ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) :=
  Or.inr (Or.inr sanity_pos_isFourCycle_canonical)

theorem sanity_neg_isExtremalClutter_singleEdge :
    ¬ IsExtremalClutter ({{0}} : Finset (Finset (Fin 3))) := by
  rintro (h1 | h2 | ⟨e, _⟩)
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact not_equiv_fin4_fin3 e

end IsolationExtremals.Sanity
