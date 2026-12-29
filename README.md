# All-$d$, General-Weight Equality Classification for the Isolation Lemma and Affirmative Resolution of Faber–Harris §7(3)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization proving **8 of 8** compared theorems unconditionally (`0 sorry` in `Solution.lean` and the proved library `IsolationExtremals`, `0 native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 8 Palomar Comparator `sorry` placeholders).

## Main Results Formalized

Let $N = n + 1 \ge 2$, $D = d + 1 \ge 2$, let $H$ be a nonempty simple hypergraph on $\operatorname{Fin} N$, and let $g : \operatorname{Fin} D \to \mathbb{R}$ be a common strictly increasing positive vertex score function (zero edge offsets).

1. **Self-contained Faber–Harris Bounds (`IsolationExtremals.Charging`):**
   - `isolatingSet_minEdges`: passing to the clutter `minEdges H` preserves nonemptiness and the isolating set `isolatingSet H g`.
   - `faber_harris_layerOne_bound` (`arXiv:2607.06171v1`, Theorem 5 & §5): fractional charging proves $|Z(H, D, g) \cap W_1| \ge N(D - 1)^{N - 1}$.
   - `faber_harris_total_bound` (`arXiv:2607.06171v1`, Theorem 1 & §5): layer decomposition proves $|Z(H, D, g)| \ge N \sum_{j=0}^{D-1} j^{N-1}$.

2. **Part 1 — All-$d$, General-Weight Equality Classification (`IsolationExtremals.Extremals`, `IsolationExtremals.Rigidity`):**
   - `extremalClutters_attain_bound`: $S_N$, $\bar S_N$, and (for $N = 4$) $C_4 = K_{2,2}$ attain exact equality for every $D \ge 2$ and every strictly increasing positive $g$ (using Nicomachus's identity $4\sum_{j=0}^{D-1} j^3 = D^2(D-1)^2$ for $C_4$).
   - `isolation_equality_classification`: equality $|Z(H, D, g)| = N \sum_{j=0}^{D-1} j^{N-1}$ holds if and only if `minEdges H` is $S_N$, $\bar S_N$, or $C_4$ (extending Vance Faber and Noah Streib, *Hypergraph Versals*, `arXiv:1602.01770v1`, 2016, which proved the $D = 2$ ordinary-weight case, to all $D \ge 2$ and all strictly increasing positive $g$).

3. **Part 2 — Affirmative Resolution of Faber–Harris `arXiv:1604.07035v4` §7(3) (`IsolationExtremals.Charging`, `IsolationExtremals.Extremals`):**
   - `strictLayerOne_isolation_lower_bound`: restricting uniformly to $X = W_1 \setminus \{0^N\}$ satisfies $|Z(H, D, g) \cap X| \ge N(D - 1)^{N - 1}$ for all $N, D \ge 2$, nonempty $H$, and strictly increasing positive $g$.
   - `singleton_attains_layerOne_and_strictLayerOne`: $S_N$ attains exact count $N(D - 1)^{N - 1}$ on both $W_1$ and $X$.
   - `strictLayerOne_improves_conditioning`: exact cardinalities $|W_1| = D^N - (D - 1)^N$, $|X| = D^N - (D - 1)^N - 1 > 0$, and strict worst-case probability improvement $|Z_1(S_N)| \cdot |X| < |Z(H) \cap X| \cdot |W_1|$ for every $N, D \ge 2$ (settling the intended prose question of `arXiv:1604.07035v4` §7(3) separately from its printed formula defects, without claiming global optimality of $X$ over all subsets).

## Package Layout

- `Challenge.lean` — Palomar challenge specification (14 pure term-mode definitions + 8 theorem signatures with intentional `sorry` placeholders).
- `IsolationExtremals/Defs.lean` — Byte-identical specification definitions.
- `IsolationExtremals/Charging.lean` — Minimal-edge reduction, Faber–Harris Lemmas 6 & 7, fractional charging, layer-one/total bounds, and `X` lower bound.
- `IsolationExtremals/Extremals.lean` — Exact counts for $S_N$, $\bar S_N$, $C_4$ (Nicomachus), and Part 2 conditioning improvement.
- `IsolationExtremals/Rigidity.lean` — Two-layer rigidity, private $(k-1)$-set double count, exchange-neighbor exhaustion, and full equality classification.
- `IsolationExtremals/Sanity.lean` — 8 hypothesis-satisfiability witnesses and 28 affirmative/negative definition tests against `Challenge.lean`.
- `IsolationExtremals/Verify.lean` — `#print axioms` audit on all 8 compared theorems.
- `Solution.lean` and `comparator.json` — Palomar comparator entrypoints.

## Verification Commands

To rebuild the full library, check all 8 hypothesis-satisfiability witnesses and 28 definition tests, and print the axioms of every compared theorem:

```bash
lake build Challenge IsolationExtremals
lake env lean IsolationExtremals/Sanity.lean
lake env lean IsolationExtremals/Verify.lean
```

## Prior Work and Antecedents

- **Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani**, *Matching is as easy as matrix inversion*, Combinatorica **7** (1987), no. 1, 105–113 (`doi:10.1007/BF02579206`, Zbl `0632.68041`): original Isolation Lemma (metadata and zbMATH summary verified; paywalled publisher PDF not read directly).
- **Suresh Chari, Pankaj Rohatgi, and Aravind Srinivasan**, *Randomness-optimal unique element isolation with applications to perfect matching and related problems*, SIAM J. Comput. **24** (1995), no. 5, 1036–1050 (`doi:10.1137/S0097539793250330`, Zbl `0845.68052`): randomness-complexity background for the Isolation Lemma (metadata and zbMATH summary verified; paywalled publisher PDF not read directly).
- **Louis J. Billera, Ning Jia, and Victor Reiner**, *A quasisymmetric function for matroids*, European J. Combin. **30** (2009), no. 8, 1727–1757 (`doi:10.1016/j.ejc.2008.12.007`; `arxiv:math/0606646v4`, 2020, pp. 1–10 of open-access arXiv PDF read directly; paywalled journal version not read directly): Proposition 2.1, Definition 2.3, and Theorem 3.1 yield unique-minimum matroid-basis counts and direct-sum multiplicativity (recovering $[D(D-1)]^2$ for $C_4$ with $D$ weight levels as the bases of $U_{1,2} \oplus U_{1,2}$).
- **Vance Faber and Noah Streib**, *Hypergraph Versals* (`arxiv:1602.01770`, posted 2016-02-04): critical prior art establishing the $\{S_N, \bar S_N, C_4\}$ equality classification in the $D = 2$ ordinary-weight case, extended here to all $D \ge 2$ and general strictly increasing positive $g$. The extended classification can also be deduced from Lemma 1 and Theorems 2 and 7 of this paper together with the two papers of Faber and Harris below (Theorem 5 and §5 of `arXiv:2607.06171v1`; Observation 2.1 and Proposition 4.2 of `arXiv:1604.07035v4`); the proof formalized here is direct.
- **Vance Faber and David G. Harris**, *The singleton hypergraph is extremal for the Isolation Lemma* (`arxiv:2607.06171`, posted 2026-07-07): Theorems 1, 5, and §5 layer-one and total Isolation Lemma bounds formalized from scratch here via fractional charging.
- **Vance Faber and David G. Harris**, *Tight bounds and conjectures for the isolation lemma* (`arxiv:1604.07035`, revised 2017-10-18, preprint read in full text): §7 Question 3 settled affirmatively here via $X = W_1 \setminus \{0^N\}$.
- Companion finding page: https://mathdiscoveries.org/results/arxiv-1604-07035-faber-harris-isolation-extremals

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
