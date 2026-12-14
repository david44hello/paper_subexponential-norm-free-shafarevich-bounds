# Reading the support-compression, compositum, and slice-descent theorem

[SubexpShafarevich.support_compression_compositum_slice_descent](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the unconditional Section 6 (Step E) engine of [*Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free*](https://doi.org/10.5281/zenodo.25155114) (also available at [Hexagon 2612.01683](https://hexagonmath.org/2612.01683)). See the [public v1.05 source](https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/blob/v1.05/shafarevich_bounds_subexponential_norm_free_v1.05.tex), Section 6 lines 849–1035 (Lemma 6.1 lines 855–878, Lemma 6.3 lines 937–964, Lemma 6.4 lines 968–993 with prefix argument lines 984–992, and the Step E finite height-trapping deduction lines 995–1035, specifically lines 998–1014 and 1020–1034).

## Setting and notation

For a finite pool `P : Finset ι` with a weight function `w : ι → ℝ`, define the total weight of a subset `A : Finset ι` by
```text
supportWeight w A = ∑ p ∈ A, w p
```
For finite prime sets `primes, U : Finset ℕ`, local place sets `W, W_contact : ℕ → Finset ω`, local exponents `e, f, vD : ω → ℕ`, and degree `m : ℕ`, define the normalized root-discriminant sum and truncated contact sum:
```text
rootDiscSum primes W f vD m = (1 / m) * ∑ p ∈ primes, ∑ w ∈ W p, f w * vD w * log p
truncatedContactSum U W_contact f m = (1 / m) * ∑ p ∈ U, ∑ w ∈ W_contact p, f w * log p
```
For `k ≤ n`, a tuple `z : Fin n → Y` satisfies `extendsPrefix hk x z` if its first `k` coordinates agree with `x : Fin k → Y`.

## Structure of the theorem

The single compared theorem proves three coupled, unconditional pure-Mathlib parts with zero custom interface structures and zero custom axioms:

1. **Support compression by finite-pool pruning (Lemma 6.1, Eq. (6.1)).** For any finite pool `P` with nonnegative weights `w`, any finite nonempty set `X` with positive heights `H(x) > 0`, any `C₀ > 0`, supports `B(x) ⊆ P` obeying `supportWeight w (B x) ≤ C₀ * H x`, and any `0 < δ < 1/2`, iterative pruning on `|X.biUnion B|` drops every pool element appearing in fewer than a `δ`-fraction of remaining supports while retaining at least `(1 - δ)^|P| #X` elements; extracting the top `⌊(δ/2) N₁⌋ + 1` elements by height and double-counting weighted incidences over the bottom segment produces a nonempty subset `X_* ⊆ X` with `#X_* ≥ (δ / 2)(1 - δ)^|P| #X` and `supportWeight w (X_*.biUnion B) ≤ (2 C₀ / δ) H x` for every `x ∈ X_*`.
2. **Compositum root-discriminant and truncated-contact bounds (Lemma 6.3, Eqs. (6.5)–(6.6)).**
   - For finite prime sets `U, S_n`, degree `1 ≤ m ≤ D_n`, and local data `(W, e, f, vD)` satisfying `e w ≥ 1`, `∑_{w ∈ W p} e w * f w = m`, and Serre's tame-and-wild local different inequality `vD w ≤ e w - 1 + e w * (e w).factorization p`, proves `rootDiscSum (U ∪ S_n) W f vD m ≤ ∑_{p ∈ U} log p + ∑_{p ∈ S_n} log p + D_n * log D_n` (terms with `f w = 0` vanish; for the remaining terms `e w ≤ m`, so `p^{v_p(e_w)} ≤ e_w ≤ m` for wild primes `p ≤ m`, `v_p(e_w) = 0` for `p > m`, and at most `m ≤ D_n` primes satisfy `p ≤ m`).
   - Separately, from `1 ≤ m`, `e w ≥ 1`, `∑_{w ∈ W p} e w * f w = m`, and contact inclusion `W_contact p ⊆ W p` alone (requiring neither `S_n`, `D_n`, nor Serre's local inequality), proves `truncatedContactSum U W_contact f m ≤ ∑_{p ∈ U} log p`.
3. **Universal longest-proper-slice descent and Step E finite-set height-trapping deduction (Lemma 6.4 and Section 6.4, Eqs. (6.7)–(6.8) and the finite height trap).**
   - Universally, for `n ≥ 1`, any proper `Z_n ⊂neq Y^n`, and any `S ⊆ Y` with `S^n ⊆ Z_n`, choosing a maximal `k < n` admitting a prefix `x : Fin k → S` extendable outside `Z_n` produces a proper slice `W = {y ∈ Y | ∀ z extending (x, y), Z_n z}` satisfying `S ⊆ W` and `W ⊂neq Y`.
   - Quantitatively, for any `ε₀, c', C₀, C_B > 0` and `n₀ : ℕ`, setting `δ := min (1/4) (ε₀/4)` gives `1 - δ ≥ exp (-ε₀/2)` and some `n ≥ max n₀ 1` with `max (4 C₀ / δ) (2 C_B) + 1 < c' * n` such that for any finite weighted pool `(P, w)` (`w ≥ 0`), finite nonempty `X ⊆ Y`, heights `H ≥ 1` on `X`, supports `B(y) ⊆ P` (`supportWeight w (B y) ≤ C₀ * H y`), base terms `h_B ≥ 0` and `w_base ≤ C_B * (1 + h_B)`, additive error `C'_n`, and proper `Z_n ⊂neq Y^n` assuming the combined outside-`Z_n` height inequality `c' ∑ (H (z i) + h_B) ≤ 2 w_base + 2 supportWeight w (⋃ B (z i)) + C'_n` on all `n`-tuples in `X^n \ Z_n`, support compression yields a nonempty `X_* ⊆ X` partitioned disjointly into `S_hi = {y ∈ X_* | C'_n + 2 C_B < H y}` and `S_lo = {y ∈ X_* | H y ≤ C'_n + 2 C_B}` such that every all-high tuple in `S_hi^n` belongs to `Z_n`, a prefix `x : Fin k → S_hi` (`k < n`) defines a proper slice `W ⊂neq Y` (obtained by the longest-prefix argument) containing all of `S_hi`, and `(δ / 2) exp (-(ε₀ / 2) |P|) |X| ≤ |S_hi| + |S_lo|`.

## Scope boundary and supporting library

This comparison covers the standalone Section 6 Step E engine (Lemmas 6.1, 6.3, 6.4, and the finite-set height-trapping deduction of Section 6.4). All geometric and arithmetic steps of the paper — Steps A–D (canonical Shimura models, adjoint reduction, André normality, minimal Chow families, KSBA log-canonical models, fiber powers, and OpenAI's truncated Vojta inequality), coordinate-field height and Hadamard discriminant bounds (Lemma 6.2), identifying `rootDiscSum` and `truncatedContactSum` with number-field `d(F)` and `N^{(1)}`, Zariski closedness and Chow degree bounds in Lemma 6.4, Northcott finiteness and the asymptotic divergence Eq. (6.9), Theorems 1.1, 1.2, and 1.5, Corollary 1.4, and Proposition 7.2 — remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 26 separate supporting declarations in `SubexpShafarevich`: 15 standalone supporting lemmas (finite-pool support compression, compositum discriminant and contact bounds, longest-proper-slice descent, Step E height-trapping inequality, characteristic-zero unipotent finite-order rigidity, `b_2 = 3` binary quadratic isotropy bound, Weierstrass twist discriminant identities, finite-group exact-sequence cardinality, base-2 optimality asymptotic, `1/48` coprime-triple reduction, Legendre degree-6 `j`-fiber bound, exact hyperelliptic Vandermonde discriminant `g^{2g} ‖t‖^{g+1} ‖1-t‖^{2g}`, Möbius uniqueness and `(2g+2)(2g+1)(2g)(2g-1)` fiber bound, and stretched-exponential asymptotic), 10 conditional deductions over explicit typed interfaces, and 1 abstract non-vacuity witness theorem. The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `SubexpShafarevich`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 10 proof modules (`SubexpShafarevich`, its 8 submodules, and `RegistrySolution`). All 543 requested safe names (543 distinct safe names, 192 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (21,976 declarations), `con-leche` (21,979 declarations), `con-ron` (21,979 declarations), and bundled NanoDa (23,332 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `SubexpShafarevich_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `b7dbcc63116da964fd58a6601937201d5e85aee2e86c5c4a1bbf79fd853af388` (21,979 declaration records, 115,407,155 bytes). Both versions of NanoDa reported 23,332 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
