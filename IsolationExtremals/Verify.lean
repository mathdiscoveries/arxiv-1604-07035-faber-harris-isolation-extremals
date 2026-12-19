/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IsolationExtremals

/-!
# Axiom Verification (`IsolationExtremals.Verify`)

Audits the 8 compared theorems in `IsolationExtremals` matching `Challenge.lean`
and `comparator.json` via `#print axioms` (excluding compiler-generated
definitional equation lemmas), verifying only the standard axioms
`{propext, Classical.choice, Quot.sound}` with zero `sorry` and zero
`native_decide`.
-/

#print axioms IsolationExtremals.isolatingSet_minEdges
#print axioms IsolationExtremals.faber_harris_layerOne_bound
#print axioms IsolationExtremals.faber_harris_total_bound
#print axioms IsolationExtremals.extremalClutters_attain_bound
#print axioms IsolationExtremals.isolation_equality_classification
#print axioms IsolationExtremals.strictLayerOne_isolation_lower_bound
#print axioms IsolationExtremals.singleton_attains_layerOne_and_strictLayerOne
#print axioms IsolationExtremals.strictLayerOne_improves_conditioning
