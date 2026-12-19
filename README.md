# Erdos Problem 827 (`n 4 <= 9` and `7 <= n 4`), in Lean 4

This repository contains a machine-checked Lean 4 (`v4.37.0-rc1`) proof of the solved `k = 4` upper-bound variant of [Erdos Problem 827](https://www.erdosproblems.com/827) stated in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a/FormalConjectures/ErdosProblems/827.lean) (`FormalConjectures/ErdosProblems/827.lean`, blob `9c47d558079630eaef0761d87c22bc16f34fc1c4`), together with a companion formal proof of the integer antipodal hyperbola lower bound:

- **`Erdos827.erdos_827.variants.n_four_le : n 4 ≤ 9`** (Martinez & Roldan-Pensado 2015, Theorem 1.2): every 9-point set in `ℝ²` in general position (no three collinear, no four concyclic) contains a 4-point subset whose four triangles determine pairwise distinct circumradii.
- **`Erdos827.n_four_ge_seven : 7 ≤ n 4`** and **`Erdos827.seven_le_n_four_and_n_four_le_nine : 7 ≤ n 4 ∧ n 4 ≤ 9`**: the centrally symmetric 6-point integer antipodal configuration `{(2, 3), (-2, -3), (1, 1), (-1, -1), (1, 0), (-1, 0)}` (`±(2, 3), ±(1, 1), ±(1, 0)`) on the hyperbola `x² + x y - y² = 1` lies in general position in `ℝ²`, has equal squared circumradius `R² = 25/2` across all 8 transversal triangles, and repeats a circumradius in every 4-point subset.

All upstream definitions (`Set.Triplewise`, `EuclideanGeometry.NonTrilinear`, `EuclideanGeometry.NoFourConcyclic`, `EuclideanGeometry.InGeneralPosition`, `Erdos827.OnCircleOfRadius`, `Erdos827.HasDistinctCircumradii`, and `Erdos827.n`) and the target theorem signature `Erdos827.erdos_827.variants.n_four_le` match `google-deepmind/formal-conjectures` character-for-character.

## Proof overview

1. **Algebraic circle uniqueness & two-center rigidity (`unique_circle_of_noncollinear`, `at_most_two_centers`, `no_three_same_radius_on_edge`)**: Reduces `EuclideanSpace ℝ (Fin 2)` metric equations to polynomial coordinate identities, proving that non-collinear triples have a unique circumradius and at most two circles of radius `r` pass through a fixed edge `{A, B}`, so three equal-radius triangles on `{A, B}` would force four concyclic points.
2. **Double pigeonhole upper bound (`nine_good`, `erdos_827.variants.n_four_le`)**: If a 9-point general-position set `X` had no good 4-subset, each of the `C(9, 4) = 126` four-subsets `G` would assign to a shared 2-element edge `P ⊆ G` of two equal-radius triangles inside `G`. Since `126 > 3 * 36 = 3 * C(9, 2)` (evaluated definitionally by `rfl`, with zero `decide` or `native_decide` calls in `n_four_le`), some edge `P = {A, B}` receives at least 4 four-subsets `G`; their 2-element complements `G \ P` inside the 7-point set `X \ P` cannot be pairwise disjoint (`2 * 4 > 7`), yielding distinct `D ≠ E` and shared `C` such that `{A, B, C}`, `{A, B, D}`, and `{A, B, E}` all have equal circumradius, contradiction.
3. **Antipodal hyperbola 6-point lower bound (`n_four_ge_seven`)**: Certifies non-collinearity of all `C(6, 3) = 20` triples via 2x2 integer determinants, non-concyclicity of all `C(6, 4) = 15` quadruples via 3x3 lifted paraboloid difference determinants, and equal-circumradius triangle pairs with explicit half-integer circumcenters across all 15 four-subsets (using finite integer `decide` checks on `Fin 6` and `Fin 15`).

## Layout

- `Challenge.lean`: verbatim definitions and target theorem statement with `sorry` and 4 targeted `public import` Mathlib submodules.
- `Solution.lean`: module-encapsulated proof (4 `public import` signature submodules + 7 private `import` proof-only submodules) of `Erdos827.erdos_827.variants.n_four_le`, `Erdos827.n_four_ge_seven`, and `Erdos827.seven_le_n_four_and_n_four_le_nine`.
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and v0.4 metadata.
- `Dockerfile`: digest-pinned clean-room container environment (`debian:bookworm@sha256:1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75`).
- `scripts/verify-comparator.sh`, `scripts/verify-print-axioms.sh`, `scripts/verify-slsa-provenance.py`: reproducible 3-kernel comparator, `#print axioms`, and Ed25519 DSSE SLSA v1.0 / in-toto provenance checks executed in GitHub Actions CI.
- `attestations/`: Ed25519-signed SLSA v1.0 / in-toto DSSE provenance envelope (`slsa_provenance_v1.intoto.jsonl`) and public verification key (`slsa_ed25519_pub.pem`).

## Checking

```text
lake exe cache get
lake build
./scripts/verify-print-axioms.sh
./scripts/verify-comparator.sh
python3 ./scripts/verify-slsa-provenance.py
```

Built with Lean `v4.37.0-rc1` and Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030` pinned in `lake-manifest.json`. Both `Erdos827.erdos_827.variants.n_four_le` and `Erdos827.n_four_ge_seven` depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and disclosure

All Lean source code was written by AI coding agents and mechanically checked by Lean, NanoDa, and `con-ron` via `lake comparator`; no human edited the Lean source or reviewed the proof line by line. Full provenance metadata (including toolchain binary digests and container image SHA-256 digests) is recorded in `formalization.yaml` and `attestations/slsa_provenance_v1.intoto.jsonl`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- L. Martinez and E. Roldan-Pensado, *Points defining triangles with distinct circumradii*, Acta Mathematica Hungarica 145 (2015), no. 1, 136-141, <https://doi.org/10.1007/s10474-014-0443-z> (<https://arxiv.org/abs/1402.6276>).
- T. Bloom, *Erdos Problem 827*, <https://www.erdosproblems.com/827>.
