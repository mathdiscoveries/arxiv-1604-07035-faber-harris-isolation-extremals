/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

/-!
# Challenge Specification: All-d, General-Weight Isolation Lemma Extremals

Palomar challenge specification for Faber–Harris bounds (`arXiv:2607.06171v1`), all-`d`
general-weight equality classification (`{S_N, \bar{S}_N, C_4}`, extending Faber–Streib
`arXiv:1602.01770v1`), and affirmative resolution of Faber–Harris (`arXiv:1604.07035v4`, §7(3)).
-/

@[expose] public section

namespace IsolationExtremals

/-- Total edge weight `∑_{i ∈ e} g(w(i))`. -/
def edgeWeight {n d : ℕ} (g : Fin d → ℝ) (w : Fin n → Fin d) (e : Finset (Fin n)) : ℝ :=
  ∑ i ∈ e, g (w i)

/-- `e` is a minimum-weight edge of `H` under `(g, w)`. -/
def IsMinEdge {n d : ℕ} (H : Finset (Finset (Fin n))) (g : Fin d → ℝ)
    (w : Fin n → Fin d) (e : Finset (Fin n)) : Prop :=
  e ∈ H ∧ ∀ f ∈ H, edgeWeight g w e ≤ edgeWeight g w f

/-- Weight assignment `w` isolates `H` under `g` (unique minimum-weight edge). -/
def IsIsolating {n d : ℕ} (H : Finset (Finset (Fin n))) (g : Fin d → ℝ)
    (w : Fin n → Fin d) : Prop :=
  ∃! e, IsMinEdge H g w e

/-- `H` is a clutter (antichain / Sperner family): no edge is a proper subset of another. -/
def IsClutter {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ⊆ f → e = f

/-- Clutter of inclusion-minimal edges of `H`. -/
def minEdges {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.filter (fun e => ∀ f ∈ H, f ⊆ e → f = e)

/-- Set `Z(H, d, g)` of all isolating weight assignments `w : Fin n → Fin d`. -/
noncomputable def isolatingSet {n d : ℕ} (H : Finset (Finset (Fin n)))
    (g : Fin d → ℝ) : Finset (Fin n → Fin d) :=
  open Classical in
  Finset.univ.filter (fun w => IsIsolating H g w)

/-- Layer one `W_1 = {w : Fin (n + 1) → Fin (d + 1) | ∃ i, w i = 0}`. -/
def layerOne (n d : ℕ) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => ∃ i, w i = 0)

/-- Universal restriction `X = W_1 \ {0^(n+1)}`. -/
def strictLayerOne (n d : ℕ) : Finset (Fin (n + 1) → Fin (d + 1)) :=
  Finset.univ.filter (fun w => (∃ i, w i = 0) ∧ (∃ j, 0 < w j))

/-- Sharp Faber–Harris total bound `(n + 1) * ∑_{j=0}^d j^n`. -/
def totalIsoBound (n d : ℕ) : ℕ :=
  (n + 1) * ∑ j ∈ Finset.range (d + 1), j ^ n

/-- Sharp Faber–Harris layer-one bound `(n + 1) * d^n`. -/
def layerOneIsoBound (n d : ℕ) : ℕ :=
  (n + 1) * d ^ n

/-- Singleton clutter `S_N = {{i} : i ∈ Fin N}`. -/
def singletonHypergraph (N : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.image (fun i : Fin N => ({i} : Finset (Fin N)))

/-- Co-singleton clutter `\bar{S}_N = {Fin N \ {i} : i ∈ Fin N}`. -/
def coSingletonHypergraph (N : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.image (fun i : Fin N => Finset.univ.erase i)

/-- `H` is a vertex relabeling of the four-cycle `C_4 = K_{2,2}` (forcing `N = 4`). -/
def IsFourCycle {N : ℕ} (H : Finset (Finset (Fin N))) : Prop :=
  ∃ e : Fin 4 ≃ Fin N,
    H = ({ {e 0, e 1}, {e 1, e 2}, {e 2, e 3}, {e 3, e 0} } : Finset (Finset (Fin N)))

/-- Extremal clutter families: `S_N`, `\bar{S}_N`, or (at `N = 4`) a relabeling of `C_4`. -/
def IsExtremalClutter {N : ℕ} (H : Finset (Finset (Fin N))) : Prop :=
  H = singletonHypergraph N ∨ H = coSingletonHypergraph N ∨ IsFourCycle H

/-- Reduction to the clutter of inclusion-minimal edges for `g > 0`. -/
theorem isolatingSet_minEdges {n d : ℕ} (H : Finset (Finset (Fin n))) (g : Fin d → ℝ)
    (hg_pos : ∀ a, 0 < g a) :
    IsClutter (minEdges H) ∧ (H.Nonempty → (minEdges H).Nonempty) ∧
      isolatingSet (minEdges H) g = isolatingSet H g := by sorry

/-- Faber–Harris layer-one bound (`arXiv:2607.06171v1`, Thm. 5 & §5). -/
theorem faber_harris_layerOne_bound {n d : ℕ} (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    layerOneIsoBound n d ≤ (isolatingSet H g ∩ layerOne n d).card := by sorry

/-- Faber–Harris total bound (`arXiv:2607.06171v1`, Thm. 1 & §5). -/
theorem faber_harris_total_bound {n d : ℕ} (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    totalIsoBound n d ≤ (isolatingSet H g).card := by sorry

/-- Every extremal clutter (`S_N`, `\bar{S}_N`, `C_4`) attains `totalIsoBound n d`. -/
theorem extremalClutters_attain_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hExt : IsExtremalClutter H)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet H g).card = totalIsoBound n d := by sorry

/-- Main Theorem (Part 1): All-`d`, general-weight Isolation Lemma equality classification. -/
theorem isolation_equality_classification {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet H g).card = totalIsoBound n d ↔ IsExtremalClutter (minEdges H) := by sorry

/-- Universal lower bound on `X = W_1 \ {0^N}` for all nonempty `H` and strictly increasing `g > 0`. -/
theorem strictLayerOne_isolation_lower_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    layerOneIsoBound n d ≤ (isolatingSet H g ∩ strictLayerOne n d).card := by sorry

/-- `S_N` attains `layerOneIsoBound n d` on both `W_1` and `X = W_1 \ {0^N}`. -/
theorem singleton_attains_layerOne_and_strictLayerOne {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d).card = layerOneIsoBound n d ∧
      (isolatingSet (singletonHypergraph (n + 1)) g ∩ strictLayerOne n d).card =
        layerOneIsoBound n d := by sorry

/-- Main Theorem (Part 2): Affirmative resolution of Faber–Harris (`arXiv:1604.07035v4`, §7(3)):
exact cardinalities of `W_1`, `X = W_1 \ {0^N}` and strict conditioning improvement over `W_1`. -/
theorem strictLayerOne_improves_conditioning {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (H : Finset (Finset (Fin (n + 1)))) (hH : H.Nonempty)
    (g : Fin (d + 1) → ℝ) (hg_mono : StrictMono g) (hg_pos : ∀ a, 0 < g a) :
    0 < (strictLayerOne n d).card ∧ (strictLayerOne n d).card + 1 = (layerOne n d).card ∧
      (layerOne n d).card + d ^ (n + 1) = (d + 1) ^ (n + 1) ∧
      (strictLayerOne n d).card + d ^ (n + 1) + 1 = (d + 1) ^ (n + 1) ∧
      (isolatingSet (singletonHypergraph (n + 1)) g ∩ layerOne n d).card *
          (strictLayerOne n d).card <
        (isolatingSet H g ∩ strictLayerOne n d).card * (layerOne n d).card := by sorry

end IsolationExtremals
