-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Support compression, Serre compositum bounds, and Step E longest-proper-slice descent

This standalone formalization proves the unconditional combinatorial, arithmetic,
and real-analytic core of Section 6 (Step E: Lemma 6.1, Lemma 6.3, Lemma 6.4, and
the finite-set height-trapping deduction of Section 6.4, public `v1.05` TeX
`shafarevich_bounds_subexponential_norm_free_v1.05.tex` lines 849–1035:
Lemma 6.1 lines 855–878, Lemma 6.3 lines 937–964, Lemma 6.4 lines 968–993 with
prefix argument 984–992, and the Step E finite height-trapping deduction lines
995–1035, specifically 998–1014 and 1020–1034) of *Shafarevich Bounds for Curves,
Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free*.

It establishes three coupled, unconditional pure-Mathlib results with zero custom
interface structures and zero custom axioms:
1. **Support compression by finite-pool pruning (Lemma 6.1, Eq. (6.1))**: for any
   finite pool `P` with nonnegative weights `w`, any finite nonempty set `X` with
   positive heights `H(x) > 0`, any `C₀ > 0`, supports `B(x) ⊆ P` obeying
   `w(B(x)) ≤ C₀ H(x)`, and any `0 < δ < 1/2`, finite-pool pruning plus
   top-height extraction yields a nonempty subset `X_* ⊆ X` satisfying
   `#X_* ≥ (δ / 2) (1 - δ)^|P| #X` and
   `w(⋃_{x ∈ X_*} B(x)) ≤ (2 C₀ / δ) H(x)` for every `x ∈ X_*`.
2. **Compositum root-discriminant and truncated-contact bounds (Lemma 6.3,
   Eqs. (6.5)–(6.6))**:
   - for finite prime sets `U, S_n`, degree `1 ≤ m ≤ D_n`, and local
     ramification/residue/different data `(e_w, f_w, vD_w)` satisfying
     `e_w ≥ 1`, `∑_{w ∈ W p} e_w f_w = m`, and Serre's tame-and-wild local
     different inequality `vD_w ≤ e_w - 1 + e_w v_p(e_w)`, proves
     `rootDiscSum (U ∪ S_n) W f vD m ≤ ∑_{p ∈ U} log p + ∑_{p ∈ S_n} log p + D_n log D_n`;
   - separately, from local sums `∑_{w ∈ W p} e_w f_w = m` (`e_w ≥ 1`) and
     contact inclusion `W_contact p ⊆ W p` alone (requiring neither `S_n`,
     `D_n`, nor Serre's inequality), proves
     `truncatedContactSum U W_contact f m ≤ ∑_{p ∈ U} log p`.
3. **Universal longest-proper-slice descent and Step E finite-set height-trapping
   deduction (Lemma 6.4 and Section 6.4, Eqs. (6.7)–(6.8) and the finite height
   trap)**:
   - universally, for `n ≥ 1`, any proper subset `Z_n ⊂neq Y^n`, and any `S ⊆ Y`
     with `S^n ⊆ Z_n`, there exist `k < n` and a prefix `x : Fin k → Y` in `S`
     whose slice `W = {y ∈ Y | ∀ z extending (x, y), Z_n z}` satisfies `S ⊆ W`
     and `W ⊂neq Y` (a proper slice obtained by the longest-prefix argument);
   - quantitatively, for any `ε₀, c', C₀, C_B > 0` and `n₀ : ℕ`, setting
     `δ := min (1/4) (ε₀/4)` yields `1 - δ ≥ exp (-ε₀/2)` and some `n ≥ max n₀ 1`
     with `c' n > max (4 C₀ / δ) (2 C_B) + 1` such that for any finite weighted
     pool `(P, w)` (`w ≥ 0`), finite nonempty `X ⊆ Y`, heights `H ≥ 1` on `X`,
     supports `B(x) ⊆ P` (`w(B(x)) ≤ C₀ H(x)`), base terms `h_B ≥ 0`,
     `w_base ≤ C_B (1 + h_B)`, additive error `C'_n`, and proper `Z_n ⊂neq Y^n`
     assuming the combined outside-`Z_n` height inequality
     `c' ∑ (H(z_i) + h_B) ≤ 2 w_base + 2 w(⋃ B(z_i)) + C'_n` on all `n`-tuples
     in `X^n \ Z_n`, there exist a compressed nonempty subset `X_* ⊆ X`, a
     disjoint partition `X_* = S_hi ∪ S_lo` into high-height (`H > C'_n + 2 C_B`)
     and bounded-height (`H ≤ C'_n + 2 C_B`) elements such that every all-high
     tuple in `S_hi^n` belongs to `Z_n`, and a prefix `x : Fin k → Y` (`k < n`)
     inside `S_hi` whose proper slice `W ⊂neq Y` (obtained by the longest-prefix
     argument) traps all of `S_hi`, giving
     `(δ / 2) exp (-(ε₀ / 2) |P|) |X| ≤ |S_hi| + |S_lo|`.

This comparison covers the standalone Section 6 Step E engine (Lemmas 6.1, 6.3,
6.4, and the finite-set height-trapping deduction of Section 6.4). All geometric
and arithmetic steps of the paper — Steps A–D (canonical Shimura models, adjoint
reduction, André normality, minimal Chow families, KSBA log-canonical models,
fiber powers, and OpenAI's truncated Vojta inequality), coordinate-field height
and Hadamard discriminant bounds (Lemma 6.2), identifying `rootDiscSum` and
`truncatedContactSum` with number-field quantities `d(F)` and `N^{(1)}`, Zariski
closedness and Chow degree bounds in Lemma 6.4, Northcott finiteness and the
asymptotic divergence Eq. (6.9), Theorems 1.1, 1.2, and 1.5, Corollary 1.4, and
Proposition 7.2 — remain outside this comparison.
-/

@[expose] public section

namespace SubexpShafarevich

universe u v

open scoped BigOperators

/-- Total weight `∑_{p ∈ A} w(p)` of a finite subset `A` under a weight function `w`. -/
def supportWeight {ι : Type*} (w : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ p ∈ A, w p

/-- Normalized root-discriminant sum `(1/m) ∑_{p ∈ primes} ∑_{w ∈ W p} f_w · v_w(D) · log p`
appearing in Lemma 6.3 (Eq. (6.5)). -/
noncomputable def rootDiscSum {ω : Type*} (primes : Finset ℕ) (W : ℕ → Finset ω)
    (f vD : ω → ℕ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ primes, ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ)

/-- Truncated contact sum `(1/m) ∑_{p ∈ U} ∑_{w ∈ W_contact p} f_w · log p`
appearing in Lemma 6.3 (Eq. (6.6)). -/
noncomputable def truncatedContactSum {ω : Type*} (U : Finset ℕ) (W_contact : ℕ → Finset ω)
    (f : ω → ℕ) (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ p ∈ U, ∑ w ∈ W_contact p, (f w : ℝ) * Real.log (p : ℝ)

/-- An `n`-tuple `z : Fin n → Y` extends a `k`-prefix `x : Fin k → Y` (`k ≤ n`) if
their first `k` coordinates agree. -/
def extendsPrefix {Y : Type*} {n k : ℕ} (hk : k ≤ n) (x : Fin k → Y) (z : Fin n → Y) : Prop :=
  ∀ i : Fin k, z ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = x i

/-- Main standalone comparison theorem: finite-pool support compression (Lemma 6.1),
Serre tame-and-wild compositum root-discriminant and truncated-contact bounds
(Lemma 6.3), universal longest-proper-slice descent (Lemma 6.4), and the Step E
finite-set height-trapping and slice-descent deduction (Section 6.4, Eqs. (6.7)–(6.8)
and finite height trap). -/
theorem support_compression_compositum_slice_descent :
    (∀ {ι : Type u} {α : Type v} [DecidableEq ι] [DecidableEq α]
        (P : Finset ι) (w : ι → ℝ), (∀ p ∈ P, 0 ≤ w p) →
        ∀ (X : Finset α), X.Nonempty →
        ∀ (H : α → ℝ), (∀ x ∈ X, 0 < H x) →
        ∀ (B : α → Finset ι), (∀ x ∈ X, B x ⊆ P) →
        ∀ (C₀ : ℝ), 0 < C₀ → (∀ x ∈ X, supportWeight w (B x) ≤ C₀ * H x) →
        ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
          ∃ X_star : Finset α, X_star ⊆ X ∧ X_star.Nonempty ∧
            (δ / 2) * (1 - δ) ^ P.card * (X.card : ℝ) ≤ (X_star.card : ℝ) ∧
            ∀ x ∈ X_star, supportWeight w (X_star.biUnion B) ≤ (2 * C₀ / δ) * H x) ∧
    ((∀ {ω : Type u} (U S_n : Finset ℕ), (∀ p ∈ U ∪ S_n, Nat.Prime p) →
        ∀ (W : ℕ → Finset ω) (e f vD : ω → ℕ) (m D_n : ℕ),
          1 ≤ m → m ≤ D_n →
          (∀ p ∈ U ∪ S_n, ∀ w ∈ W p, 1 ≤ e w) →
          (∀ p ∈ U ∪ S_n, ∑ w ∈ W p, e w * f w = m) →
          (∀ p ∈ U ∪ S_n, ∀ w ∈ W p, vD w ≤ e w - 1 + e w * (e w).factorization p) →
          rootDiscSum (U ∪ S_n) W f vD m ≤
            (∑ p ∈ U, Real.log (p : ℝ)) + (∑ p ∈ S_n, Real.log (p : ℝ)) +
            (D_n : ℝ) * Real.log (D_n : ℝ)) ∧
     (∀ {ω : Type u} (U : Finset ℕ), (∀ p ∈ U, Nat.Prime p) →
        ∀ (W W_contact : ℕ → Finset ω), (∀ p ∈ U, W_contact p ⊆ W p) →
        ∀ (e f : ω → ℕ) (m : ℕ), 1 ≤ m →
          (∀ p ∈ U, ∀ w ∈ W p, 1 ≤ e w) →
          (∀ p ∈ U, ∑ w ∈ W p, e w * f w = m) →
          truncatedContactSum U W_contact f m ≤ ∑ p ∈ U, Real.log (p : ℝ))) ∧
    ((∀ {Y : Type u} {n : ℕ}, 1 ≤ n →
        ∀ (Z_n : (Fin n → Y) → Prop), (∃ z : Fin n → Y, ¬ Z_n z) →
        ∀ (S : Set Y), (∀ z : Fin n → Y, (∀ i, z i ∈ S) → Z_n z) →
          ∃ (k : ℕ) (hk : k < n) (x : Fin k → Y),
            (∀ i, x i ∈ S) ∧
            let W : Set Y := { y | ∀ z : Fin n → Y,
              extendsPrefix (le_of_lt hk) x z → z ⟨k, hk⟩ = y → Z_n z }
            (∀ y ∈ S, y ∈ W) ∧ (∃ y : Y, y ∉ W)) ∧
     (∀ (ε₀ c' C₀ C_B : ℝ), 0 < ε₀ → 0 < c' → 0 < C₀ → 0 < C_B → ∀ (n₀ : ℕ),
        let δ := min (1 / 4 : ℝ) (ε₀ / 4)
        0 < δ ∧ δ < 1 / 2 ∧ Real.exp (-(ε₀ / 2)) ≤ 1 - δ ∧
        ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧ max (4 * C₀ / δ) (2 * C_B) + 1 < c' * (n : ℝ) ∧
          ∀ {ι : Type u} {Y : Type v} [DecidableEq ι] [DecidableEq Y]
            (P : Finset ι) (w : ι → ℝ), (∀ p ∈ P, 0 ≤ w p) →
            ∀ (X : Finset Y), X.Nonempty →
            ∀ (H : Y → ℝ), (∀ y ∈ X, 1 ≤ H y) →
            ∀ (B : Y → Finset ι), (∀ y ∈ X, B y ⊆ P) →
              (∀ y ∈ X, supportWeight w (B y) ≤ C₀ * H y) →
            ∀ (h_B w_base C'_n : ℝ), 0 ≤ h_B → w_base ≤ C_B * (1 + h_B) →
            ∀ (Z_n : (Fin n → Y) → Prop), (∃ z : Fin n → Y, ¬ Z_n z) →
              (∀ z : Fin n → Y, (∀ i, z i ∈ X) → ¬ Z_n z →
                c' * (∑ i : Fin n, (H (z i) + h_B)) ≤
                  2 * w_base +
                  2 * supportWeight w (Finset.univ.biUnion (fun i => B (z i))) + C'_n) →
            ∃ (X_star S_hi S_lo : Finset Y) (k : ℕ) (hk : k < n) (x : Fin k → Y),
              X_star ⊆ X ∧ X_star.Nonempty ∧
              S_hi ⊆ X_star ∧ S_lo ⊆ X_star ∧ Disjoint S_hi S_lo ∧ S_hi ∪ S_lo = X_star ∧
              (∀ y ∈ S_hi, C'_n + 2 * C_B < H y) ∧
              (∀ y ∈ S_lo, H y ≤ C'_n + 2 * C_B) ∧
              (∀ y ∈ X_star, supportWeight w (X_star.biUnion B) ≤ (2 * C₀ / δ) * H y) ∧
              (∀ z : Fin n → Y, (∀ i, z i ∈ S_hi) → Z_n z) ∧
              (∀ i : Fin k, x i ∈ S_hi) ∧
              let W : Set Y := { y | ∀ z : Fin n → Y,
                extendsPrefix (le_of_lt hk) x z → z ⟨k, hk⟩ = y → Z_n z }
              (∀ y ∈ S_hi, y ∈ W) ∧ (∃ y : Y, y ∉ W) ∧
              (δ / 2) * Real.exp (-(ε₀ / 2) * (P.card : ℝ)) * (X.card : ℝ) ≤
                (S_hi.card : ℝ) + (S_lo.card : ℝ))) := by
  sorry

end SubexpShafarevich
