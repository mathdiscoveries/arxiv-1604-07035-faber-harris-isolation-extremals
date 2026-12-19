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
# Definitions for All-d, General-Weight Isolation Lemma Extremals

Pure term-mode definitions for hypergraph isolation under a common strictly increasing positive
vertex score `g : Fin d → ℝ` (zero edge offsets), layer-one `W_1`, restriction `X = W_1 \ {0^N}`,
Faber–Harris bounds, and `{S_N, \bar{S}_N, C_4}` (`Fin (n + 1)` has `N = n + 1` vertices,
`Fin (d + 1)` has `D = d + 1` levels with minimum `0`).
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

end IsolationExtremals
