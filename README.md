# Simple Cubic Graphs with Divisorial Gonality 4 and Multiplicity-Free Gonality 5: Complete Order Characterization

Pure core Lean 4 (zero Mathlib imports, `leanprover/lean4:v4.35.0`) formalization settling Question 5.9 of Frances Dean, Max Everett, and Ralph Morrison (*Electronic Journal of Graph Theory and Applications* 11(2), 2023, 357–380; `doi:10.5614/ejgta.2023.11.2.2`, `arXiv:2107.12955`) with a complete order characterization for finite simple connected 3-regular (cubic) graphs.

- **Author / Maintainer:** Tyler B. Hughes
- **Main result coverage:** Main results: 6 of 6 in Lean (100%); abstract claims: 6 of 6 in Lean (100%) · 0 by certificate · 0 by written proof only (`256` explicitly listed public theorems audited in `CubicGonalityGap45/Verify.lean`, zero `sorry` in `Solution.lean` and the proved library while `Challenge.lean` intentionally holds `6` `sorry` specification stubs, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Companion page:** https://mathdiscoveries.org/results/cubic-gonality-gap-4-5
- **Repository:** https://github.com/mathdiscoveries/cubic-gonality-gap-4-5
- **License:** Apache-2.0

## Main Formalized Theorems (`Challenge.lean` <-> `Solution.lean`)

`Challenge.lean` is the frozen specification, `Solution.lean` re-exports `CubicGonalityGap45` directly, and `CubicGonalityGap45/Sanity.lean` holds `51` public theorems (`23` affirmative and `23` negative definition calibration tests plus `5` hypothesis-satisfiability witnesses, including the `K_4` witness for `claim4_no_gap_below_12`). All six compared theorems live in `namespace CubicGonalityGap45` and are paired between `Challenge.lean` and `Solution.lean` via `comparator.json`:

1. `CubicGonalityGap45.claim1_witness_W`: The 12-vertex simple graph `graphW 0` is connected and 3-regular, with `gon(W_0) = 4` and `mfgon(W_0) = 5`.
2. `CubicGonalityGap45.claim2_family_W`: For every natural number `t`, the diamond-chain graph `graphW t` on `12 + 4t` vertices is connected and 3-regular, with `gon(W_t) = 4` and `mfgon(W_t) = 5`.
3. `CubicGonalityGap45.claim3_family_X`: For every natural number `t`, the diamond-chain graph `graphX t` on `14 + 4t` vertices is connected and 3-regular, with `gon(X_t) = 4` and `mfgon(X_t) = 5`.
4. `CubicGonalityGap45.claim4_no_gap_below_12`: Every simple connected 3-regular graph on fewer than 12 vertices satisfies `gon(G) = mfgon(G) <= 4` (verified exhaustively across all 27 isomorphism classes on `n in {4, 6, 8, 10}`).
5. `CubicGonalityGap45.claim5_order_char_4_5`: There exists a simple connected 3-regular graph on `n` vertices with `gon(G) = 4` and `mfgon(G) = 5` if and only if `n` is even and `n >= 12`.
6. `CubicGonalityGap45.claim6_order_char_any_gap`: There exists a simple connected 3-regular graph on `n` vertices with `gon(G) < mfgon(G)` if and only if `n` is even and `n >= 12`.

## Scope, Related Formalizations, and Open Questions

This formalization covers finite simple connected 3-regular graphs on `Fin n`. Separate from this package (and not counted among its Lean results), the companion manuscript reports an exhaustive computation over all 120 isomorphism classes of connected loopless cubic multigraphs on at most 10 vertices (`93` non-simple), finding `gon(G) = mfgon(G) <= 4` on every class. A Lean proof of that multigraph extension, cubic gap families with `gon(G) >= 5`, whether `mfgon(G) <= gon(G) + 1` holds for all 3-regular graphs, and uniqueness of the positive-rank degree-4 class outside `W_t` and `X_t` remain open.

An earlier public Lean 4 benchmark statement of Dean–Everett–Morrison Question 5.9 (left unproved with `sorry`) appears in `cmu-l3/reuF2F` (`https://github.com/cmu-l3/reuF2F/blob/main/lean/reuF2F/dean2023multiplicity.lean`). This package proves the question affirmatively in its own self-contained pure-core definitions (`claim1_witness_W`, `claim6_order_char_any_gap`) and has not been checked against the `reuF2F` statement or definitions.

## Build and Verification

```bash
lake build
lake env lean CubicGonalityGap45/Verify.lean
lake env lean CubicGonalityGap45/Sanity.lean
```

## Prior Work and Antecedents

- **Frances Dean, Max Everett, and Ralph Morrison**, *"Multiplicity-free gonality on graphs"* (`doi:10.5614/ejgta.2023.11.2.2`, `arXiv:2107.12955`) — Electronic Journal of Graph Theory and Applications 11(2) (2023), 357-380. Defines divisorial gonality gon(G) and multiplicity-free gonality mfgon(G) (Sections 1-2) and poses Question 5.9 (Section 5.4; p. 15 of arXiv:2107.12955v1) asking whether there exists a 3-regular graph with `gon(G) < mfgon(G)`.
- **Matthew Baker and Serguei Norine**, *"Riemann–Roch and Abel–Jacobi theory on a finite graph"* (`doi:10.1016/j.aim.2007.04.012`, `arXiv:math/0608360`) — Advances in Mathematics 215 (2007), no. 2, 766-788. Foundational graph divisor theory, linear equivalence, rank, and Riemann–Roch theorem.
- **Deepak Dhar**, *"The Abelian sandpile and related models"* (`doi:10.1016/S0378-4371(98)00493-2`, `arXiv:cond-mat/9808047`) — Physica A 263 (1999), no. 1-4, 4-25. Dhar's burning algorithm for certifying `q`-reducedness and rank bounds.
- **Lisa Cenek, Lizzie Ferguson, Eyobel Gebre, Cassandra Marcussen, Jason Meintjes, Ralph Morrison, Liz Ostermeyer, and Shefali Ramakrishna**, *"Bounds on higher graph gonality"* (`arXiv:2206.06907`, 2022) and *"The gonality of circulant graphs"* (`arXiv:2508.05761`, 2025). Higher multiplicity-free gonality NP-hardness and circulant/Möbius-ladder gonality bounds.
- **David Jensen and Doel Rivera Laboy**, *"Fibonacci sumsets and the gonality of strip graphs"* (`doi:10.1137/24M1691612`, `arXiv:2408.09247`) — SIAM Journal on Discrete Mathematics 40 (2026), no. 3, 1206-1228. Strip-graph gonality, maximal outerplanar Jacobians (Corollary 3.2), and unbounded `mfgon - gon` on triangulated simple planar graphs (Lemma 3.4).
- **Neelav Dutta and David Jensen**, *"Gonality of Expander Graphs"* (`https://arxiv.org/abs/1608.08957`, arXiv:1608.08957 (2016)) — Lower bounds on the gonality of 3-regular graphs: a random 3-regular graph on n vertices has gonality at least 0.072n asymptotically almost surely (Theorem 1.2). It bears on the open question about gap graphs of larger gonality; multiplicity-free gonality is not treated. Introduction and Sections 4-5 read.
- **Marchelle Beougher, Kexin Ding, Max Everett, Robin Huang, Chan Lee, Ralph Morrison, and Ben Weber**, *"Chip-firing on the Platonic solids: a primer for studying graph gonality"* (`https://doi.org/10.2140/involve.2026.19.843`, Involve 19 (2026), 843; arXiv:2407.05158) — Gives the gonality of two 3-regular graphs, 4 for the cube and 6 for the dodecahedron. The cube is one of the graphs in the companion computation on at most 10 vertices. Multiplicity-free gonality is not treated. Searched in full for 3-regular graphs and multiplicity-free divisors.
- **Zeyu Zheng, Yiyang Liu, Yuyang Zhao et al.**, *"ReuF2F: Benchmarking Coding Agents on Formalized Undergraduate Research Problems"* (`https://arxiv.org/abs/2610.27046`, arXiv:2610.27046 (2026); https://github.com/cmu-l3/reuF2F) — Benchmark that states Question 5.9 of Dean, Everett and Morrison in Lean 4 as the task dean2023multiplicity, without a proof (sorry). The paper names no solved task. Results and limitations sections read.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline (v1 registered as `PALOMAR-2026-12-03-000116`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
