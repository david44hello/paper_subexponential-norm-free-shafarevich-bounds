-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import SubexpShafarevich.Core.StepA_Adjoint
import SubexpShafarevich.Core.StepE_Compression
import SubexpShafarevich.Core.MainTheorems
import SubexpShafarevich.Core.EllipticTwists
import SubexpShafarevich.Core.LowerBounds
import SubexpShafarevich.Core.NonVacuity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Formal Statements for *Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential and Norm-Free*

Every theorem docstring cites the corresponding result or proof step in the paper.
All cited prior results and geometric transfer bridges enter transparently as explicit
Lean hypotheses and structures (no custom declarations are postulated).
-/

@[expose] public section

namespace SubexpShafarevich

/-! ### Section 2: Step A — Adjoint-Factor Reduction and Special-Subvariety Elimination -/

/-- **Proposition 2.4 (`prop:adjoint`) — Adjoint-factor reduction**:
If every `ℚ`-simple adjoint factor `M_j` (`j = 1, ..., m`) satisfies a norm-free subexponential
bound for every rate `ε' > 0`, then `M` satisfies a norm-free subexponential bound for every `ε > 0`. -/
theorem prop2_4_adjoint_factor_reduction
    (D : AdjointReductionData)
    (h_factors : ∀ j : Fin D.m, ∀ ε' : ℝ, 0 < ε' → HasSubexpBound (D.countFactor j) ε')
    (ε : ℝ) (hε : 0 < ε) :
    HasSubexpBound D.countM ε :=
  prop2_4_adjoint_factor_reduction_proved D h_factors ε hε

/-- **Proposition 2.5(1) (`prop:monodromy`) — Non-Hodge-generic elimination**:
If `Z ⊆ M` lifts via finite unramified prolongation (`Lemma 2.1`) to a smaller-dimensional
Shimura variety `M_H` satisfying a norm-free subexponential bound, then `Z` inherits the bound. -/
theorem prop2_5_non_hodge_generic_elimination
    (D : SpecialSubvarietyLiftData)
    (ε : ℝ) (hε : 0 < ε)
    (h_sub : HasSubexpBound D.countMH ε) :
    HasSubexpBound D.countZ ε :=
  prop2_5_non_hodge_generic_elimination_proved D ε hε h_sub

/-! ### Section 6: Step E — Support Compression, Compositum Arithmetic, Slice Descent, and Theorem 1.1 -/

/-- **Lemma 6.1 (`lem:compression`) — Support compression by finite-pool pruning (standalone)**:
For any finite nonempty set `X` with positive heights `H(x)` and supports `B(x) ⊆ P`
satisfying `w(B(x)) ≤ C₀ · H(x)` and any `0 < δ < 1/2`, there exists a nonempty subset
`X_star ⊆ X` with `#X_star ≥ (δ/2)(1 - δ)^|P| · #X` and
`w(⋃_{x ∈ X_star} B(x)) ≤ (2 C₀ / δ) · min_{x ∈ X_star} H(x)`. -/
theorem lem6_1_support_compression
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (P : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (X : Finset α) (hX : X.Nonempty)
    (H : α → ℝ) (hH : ∀ x ∈ X, 0 < H x)
    (B : α → Finset ι) (hB : ∀ x ∈ X, B x ⊆ P)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (h_bound : ∀ x ∈ X, weight w (B x) ≤ C₀ * H x)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ X_star : Finset α, X_star ⊆ X ∧ X_star.Nonempty ∧
      (δ / 2) * (1 - δ) ^ P.card * (X.card : ℝ) ≤ (X_star.card : ℝ) ∧
      ∀ x ∈ X_star, weight w (X_star.biUnion B) ≤ (2 * C₀ / δ) * H x :=
  lem6_1_support_compression_proved P w hw X hX H hH B hB C₀ hC₀ h_bound δ hδ0 hδ1

/-- **Lemma 6.3 (`lem:compositum`, Eq. (6.5)) — Compositum root-discriminant bound (standalone)**:
From Serre's tame-and-wild local different bound `v_w(D) ≤ e_w - 1 + e_w · v_p(e_w)` and
`∑_{w | p} e_w f_w = m ≤ D_n`, proves `d(F) ≤ ∑_{p ∈ U} log p + ∑_{p ∈ S_n} log p + D_n log D_n`. -/
theorem lem6_3_compositum_discriminant_bound
    {ω : Type*} (U S_n : Finset ℕ) (h_prime : ∀ p ∈ U ∪ S_n, Nat.Prime p)
    (W : ℕ → Finset ω) (e f vD : ω → ℕ) (m D_n : ℕ)
    (hm : 1 ≤ m) (hmD : m ≤ D_n)
    (he_pos : ∀ p ∈ U ∪ S_n, ∀ w ∈ W p, 1 ≤ e w)
    (h_ef : ∀ p ∈ U ∪ S_n, ∑ w ∈ W p, e w * f w = m)
    (h_serre : ∀ p ∈ U ∪ S_n, ∀ w ∈ W p,
      vD w ≤ e w - 1 + e w * (e w).factorization p) :
    libRootDiscSum (U ∪ S_n) W f vD m ≤
      (∑ p ∈ U, Real.log (p : ℝ)) + (∑ p ∈ S_n, Real.log (p : ℝ)) +
      (D_n : ℝ) * Real.log (D_n : ℝ) :=
  lem6_3_compositum_discriminant_bound_proved U S_n h_prime W e f vD m D_n hm hmD he_pos h_ef h_serre

/-- **Lemma 6.3 (`lem:compositum`, Eq. (6.6)) — Truncated-contact bound (standalone)**:
From `∑_{w | p} e_w f_w = m`, proves `N^(1)_{S_n, F}(Δ_T, t) ≤ ∑_{p ∈ U} log p`. -/
theorem lem6_3_truncated_contact_bound
    {ω : Type*} (U : Finset ℕ) (h_prime : ∀ p ∈ U, Nat.Prime p)
    (W W_contact : ℕ → Finset ω) (h_sub : ∀ p ∈ U, W_contact p ⊆ W p)
    (e f : ω → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (he_pos : ∀ p ∈ U, ∀ w ∈ W p, 1 ≤ e w)
    (h_ef : ∀ p ∈ U, ∑ w ∈ W p, e w * f w = m) :
    libTruncatedContactSum U W_contact f m ≤ ∑ p ∈ U, Real.log (p : ℝ) :=
  lem6_3_truncated_contact_bound_proved U h_prime W W_contact h_sub e f m hm he_pos h_ef

/-- **Lemma 6.4 (`lem:descent`) — Universal longest-proper-slice descent (standalone)**:
For `n ≥ 1`, any proper subset `Z_n ⊂neq Y^n`, and any `S ⊆ Y` with `S^n ⊆ Z_n`, there exists
a prefix length `k < n` and prefix `x : Fin k → S` whose slice
`W = {y ∈ Y | ∀ z extending (x, y), Z_n z}` satisfies `S ⊆ W` and `W ⊂neq Y`. -/
theorem lem6_4_longest_proper_slice_descent
    {Y : Type*} {n : ℕ} (hn : 1 ≤ n)
    (Z_n : (Fin n → Y) → Prop) (hZ_proper : ∃ z : Fin n → Y, ¬ Z_n z)
    (S : Set Y) (hSn : ∀ z : Fin n → Y, (∀ i, z i ∈ S) → Z_n z) :
    ∃ (k : ℕ) (hk : k < n) (x : Fin k → Y),
      (∀ i, x i ∈ S) ∧
      let W : Set Y := { y | ∀ z : Fin n → Y,
        libExtendsPrefix (le_of_lt hk) x z → z ⟨k, hk⟩ = y → Z_n z }
      (∀ y ∈ S, y ∈ W) ∧ (∃ y : Y, y ∉ W) :=
  lem6_4_longest_proper_slice_descent_proved hn Z_n hZ_proper S hSn

/-- **Step E Core Inequality (Eqs. (6.7)--(6.9) and final trap, standalone)**:
Setting `δ = min (1/4) (ε₀ / 4)` gives `1 - δ ≥ exp (-ε₀ / 2)`, allows choosing `n ≥ n₀`
with `c' n > max (4 C₀ / δ) (2 C_B) + 1`, and makes the combined Step E height inequality
impossible on any `n`-tuple of high-height survivors (`H ≥ 1` and `H > C'_n + 2 C_B`). -/
theorem stepE_choose_n_and_trap
    (ε₀ c' C₀ C_B : ℝ) (hε₀ : 0 < ε₀) (hc' : 0 < c') (hC₀ : 0 < C₀) (hC_B : 0 < C_B)
    (n₀ : ℕ) :
    let δ := min (1 / 4 : ℝ) (ε₀ / 4)
    0 < δ ∧ δ < 1 / 2 ∧ Real.exp (-(ε₀ / 2)) ≤ 1 - δ ∧
    ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧ max (4 * C₀ / δ) (2 * C_B) + 1 < c' * (n : ℝ) ∧
      ∀ (C'_n h_B h_min_P : ℝ) (x_h : Fin n → ℝ),
        0 ≤ h_B →
        (∀ i, 1 ≤ x_h i) →
        (∀ i, C'_n + 2 * C_B < x_h i) →
        (∀ i, h_min_P ≤ x_h i) →
        ¬ (c' * (∑ i : Fin n, (x_h i + h_B)) ≤
            2 * C_B * (1 + h_B) + (4 * C₀ / δ) * h_min_P + C'_n) :=
  stepE_choose_n_and_trap_proved ε₀ c' C₀ C_B hε₀ hc' hC₀ hC_B n₀

/-- **Theorem 1.1 (`thm:shimura`) — Step E Uniform Tail Bound & Non-Divergence**:
For any `StepEData` family `F`, combining support compression (`Lemma 6.1`), the Step E
height-trapping inequality, Northcott finiteness, and longest-proper-slice descent (`Lemma 6.4`)
yields a uniform upper bound `|𝒳_m| · exp (-ε₀ |P_m|) ≤ B` on a tail `m ≥ M`, and in particular
refutes divergence of `|𝒳_m| · exp (-ε₀ |P_m|) → ∞`. -/
theorem theorem1_1_shimura_stepE_contradiction
    (F : StepEData) :
    (∃ (B : ℝ) (M : ℕ), ∀ m ≥ M,
      ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ)) ≤ B) ∧
    ¬ (∀ K : ℝ, ∃ M : ℕ, ∀ m ≥ M,
      K ≤ ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ))) :=
  theorem1_1_shimura_stepE_contradiction_proved F

/-! ### Section 7.1 & 7.2: Theorems 1.2 and 1.5 -/

/-- **Theorem 1.2(3) Linear Algebra Core (standalone)**:
Over any field of characteristic zero, the only unipotent linear operator of finite order
is the identity. -/
theorem thm1_2_unipotent_finite_order_eq_one
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (k m : ℕ) (hm : 0 < m)
    (h_unip : (T - 1) ^ k = 0) (h_fin : T ^ m = 1) :
    T = 1 :=
  thm1_2_unipotent_finite_order_eq_one_proved T k m hm h_unip h_fin

/-- **Theorem 1.2(1)--(2) (`thm:av-curves`) — Varying-Base and Fixed-Base Shafarevich Bounds**:
From a norm-free subexponential bound on `A_{g,3}`, deduces both the varying-base bound
`C' · exp (ε (|S| + ω(Disc K)))` across all instances `(K, S)` and the fixed-base bound
`C_K · exp (ε |S|)` for every fixed discriminant prime set `P_K`, for PPAVs and curves. -/
theorem thm1_2_av_curves_varying_and_fixed
    (D : AVCurvesTransferData) (ε : ℝ) (hε : 0 < ε)
    (h_Ag3 : HasSubexpBound D.countAg3 ε) :
    (∃ C' : ℝ, 0 < C' ∧ ∀ i : D.Inst,
      (D.countPPAV i : ℝ) ≤
        C' * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ))) ∧
      (D.countCurves i : ℝ) ≤
        C' * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ)))) ∧
    (∀ P_K : Finset ℕ, ∃ C_K : ℝ, 0 < C_K ∧ ∀ i : D.Inst, D.discPrimes i = P_K →
      (D.countPPAV i : ℝ) ≤ C_K * Real.exp (ε * (D.placeCount i : ℝ)) ∧
      (D.countCurves i : ℝ) ≤ C_K * Real.exp (ε * (D.placeCount i : ℝ))) :=
  thm1_2_av_curves_varying_and_fixed_proved D ε hε h_Ag3

/-- **Theorem 1.2(3) (`thm:av-curves`) — Everywhere-Semistable `K`-Isomorphism Classes**:
Multiplying the geometric bound by the `S`-independent cocycle cardinality bound
`autBound ^ galCard` preserves the norm-free subexponential rate `ε`. -/
theorem thm1_2_semistable_k_classes
    (D : SemistableTwistData) (ε : ℝ) (hε : 0 < ε)
    (h_geom : HasSubexpBound D.countGeom ε) :
    HasSubexpBound D.countK ε :=
  thm1_2_semistable_k_classes_proved D ε hε h_geom

/-- **Theorem 1.5 (`thm:moduli`) — Period Transfer on Moduli Stacks**:
Transfers norm-free subexponential bounds across a finite `e_0`-degree cover and quasi-finite
(`≤ μ`-fiber) period morphism into finitely many Shimura components plus finitely many
`0`-dimensional (`b_2 = 3`) points. -/
theorem thm1_5_moduli_stack_period_transfer
    (D : ModuliStackTransferData) (ε : ℝ) (hε : 0 < ε)
    (h_comp : ∀ i : Fin D.nComp, HasSubexpBound (D.countShimuraComp i) ε) :
    HasSubexpBound D.countStack ε :=
  thm1_5_moduli_stack_period_transfer_proved D ε hε h_comp

/-- **Theorem 1.5(1) Linear Algebra Check (`b_2 = 3`, standalone)**:
A nondegenerate binary quadratic form `a x^2 + 2 b x y + c y^2` (`b^2 - a c ≠ 0`) over any
characteristic-zero field has at most `2` projective isotropic lines in `ℙ^1(F) ≃ Option F`. -/
theorem thm1_5_b2_eq_3_two_isotropic_lines
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (a b c : F) (h_nondeg : b ^ 2 - a * c ≠ 0)
    (S : Finset (Option F))
    (h_iso : ∀ p ∈ S, isBinaryIsotropic a b c p) :
    S.card ≤ 2 :=
  thm1_5_b2_eq_3_two_isotropic_lines_proved a b c h_nondeg S h_iso

/-! ### Section 7.4: Corollary 1.4 — Exact Twist Identity & Two-Term Elliptic Asymptotic -/

/-- **Corollary 1.4 (`cor:elliptic`) Weierstrass Discriminant Algebra (standalone)**:
Short Weierstrass discriminants of the two exceptional curves `y^2 = x^3 + 1` (`Δ = -432`),
`y^2 = x^3 + x` (`Δ = -64`), and the sextic/quartic/quadratic twist scaling laws
`t^2`, `t^3`, `t^6`. -/
theorem cor1_4_weierstrass_twist_discriminants
    {R : Type*} [CommRing R] (A B t : R) :
    weierstrassDisc (0 : R) 1 = -432 ∧
    weierstrassDisc (1 : R) 0 = -64 ∧
    weierstrassDisc 0 (t * B) = t ^ 2 * weierstrassDisc 0 B ∧
    weierstrassDisc (t * A) 0 = t ^ 3 * weierstrassDisc A 0 ∧
    weierstrassDisc (t ^ 2 * A) (t ^ 3 * B) = t ^ 6 * weierstrassDisc A B :=
  cor1_4_weierstrass_twist_discriminants_proved A B t

/-- **Corollary 1.4 (`cor:elliptic`) Exact Sequence Cardinality (standalone)**:
For any surjective homomorphism `φ : G →* Q` between finite groups,
`Fintype.card G = Fintype.card (MonoidHom.ker φ) * Fintype.card Q`. -/
theorem cor1_4_exact_sequence_twist_count
    {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q]
    (φ : G →* Q) [Fintype (MonoidHom.ker φ)] (hsurj : Function.Surjective φ) :
    Fintype.card G = Fintype.card (MonoidHom.ker φ) * Fintype.card Q :=
  cor1_4_exact_sequence_twist_count_proved φ hsurj

/-- **Corollary 1.4(1) (`cor:elliptic`) — Exact Twist Identity (no Vojta input)**:
Summing twist classes over all represented `j`-invariants yields
`N_K(S) = H_6 + H_4 + H_2 · (J_K(S) - 2)` and `2 ≤ J_K(S)`. -/
theorem cor1_4_exact_twist_identity
    (P : EllipticTwistParams) (S : Finset ℕ) (hS : P.contains23 S) :
    2 ≤ P.J_K S ∧
    P.N_K S =
      ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) +
      ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) +
      ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) * (P.J_K S - 2) :=
  cor1_4_exact_twist_identity_proved P S hS

/-- **Corollary 1.4(2) (`cor:elliptic`) — Subexponential Remainder & Rational Two-Term Formula**:
From `HasSubexpBound P.J_K ε`, proves `N_K(S) - (H_6 + H_4) ≤ C' · (2 e^ε)^s`, and over `ℚ`
(`r₁ = 1, r₂ = 0, |μ_m(ℚ)| = 2, h_ℚ = 1`) proves `N_ℚ(S) - (2·6^s + 2·4^s) ≤ 2 C · (2 e^ε)^s`. -/
theorem cor1_4_asymptotic_remainder_and_rational
    (P : EllipticTwistParams) (ε : ℝ) (hε : 0 < ε)
    (hJ : HasSubexpBound P.J_K ε) :
    (∃ C' : ℝ, 0 < C' ∧ ∀ S : Finset ℕ, P.contains23 S →
      (P.N_K S : ℝ) -
        ((ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) +
         (ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ)) ≤
        C' * (2 * Real.exp ε) ^ S.card) ∧
    (P.r₁ = 1 → P.r₂ = 0 → P.mu2 = 2 → P.mu4 = 2 → P.mu6 = 2 → P.hK = 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, P.contains23 S →
        (P.N_K S : ℝ) - (2 * (6 : ℝ) ^ S.card + 2 * (4 : ℝ) ^ S.card) ≤
          2 * C * (2 * Real.exp ε) ^ S.card) :=
  cor1_4_asymptotic_remainder_and_rational_proved P ε hε hJ

/-- **Corollary 1.4(2) (`cor:elliptic`) — Asymptotically `100%` Have `j = 0`**:
Uniformly in the primes in `S`, as `|S| → ∞` the ratio `H_6 / N_K(S)` converges to `1`. -/
theorem cor1_4_j0_hundred_percent_share
    (P : EllipticTwistParams)
    (hJ : HasSubexpBound P.J_K (1 / 2)) :
    ∀ η : ℝ, 0 < η → ∃ s₀ : ℕ, ∀ S : Finset ℕ, P.contains23 S → s₀ ≤ S.card →
      |(ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) / (P.N_K S : ℝ) - 1| < η :=
  cor1_4_j0_hundred_percent_share_proved P hJ

/-- **Corollary 1.4(1) (`cor:elliptic`) — Optimality of Base `2` (standalone)**:
Whenever `J_ℚ(S) ≥ exp ((s - 2)^γ)` with `γ > 0`, the ratio `H_2 (J_ℚ(S) - 2) / 2^s`
grows faster than every polynomial `M · s^k`. -/
theorem cor1_4_base_two_optimality
    (γ : ℝ) (hγ : 0 < γ) (M : ℝ) (k : ℕ) :
    ∃ s₀ : ℕ, ∀ (s J : ℕ), s₀ ≤ s →
      Real.exp (((s - 2 : ℕ) : ℝ) ^ γ) ≤ (J : ℝ) →
      M * (s : ℝ) ^ k < (2 * (2 : ℝ) ^ s * ((J - 2 : ℕ) : ℝ)) / ((2 : ℝ) ^ s) :=
  cor1_4_base_two_optimality_proved γ hγ M k

/-! ### Section 7.3: Proposition 7.2 — Stretched-Exponential Lower Bounds in Every Genus -/

/-- **Proposition 7.2 (`prop:lower`) Step 1 — Coprime-Triple `1/48` Reduction (standalone)**:
Sorting absolute values of nonzero coprime integer triples `a + b = c` supported on `S₀`
produces at least `|T| / 48` distinct `S₀`-unit parameters `t = a'/c' ∈ (0, 1)`. -/
theorem prop7_2_coprime_triple_reduction
    (S₀ : Finset ℕ) (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ x ∈ T, x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
      x.1 + x.2.1 = x.2.2 ∧
      Nat.gcd x.1.natAbs x.2.1.natAbs = 1 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ x.1.natAbs * x.2.1.natAbs * x.2.2.natAbs → p ∈ S₀)) :
    ∃ U : Finset ℚ,
      (T.card : ℝ) / 48 ≤ (U.card : ℝ) ∧
      ∀ t ∈ U, 0 < t ∧ t < 1 ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ t.num.natAbs * (t.den - t.num.natAbs) * t.den → p ∈ S₀ :=
  prop7_2_coprime_triple_reduction_proved S₀ hS₀ T hT

/-- **Proposition 7.2 (`prop:lower`) `g = 1` Fiber Bound (standalone)**:
For any `j₀ ∈ ℚ`, at most `6` parameters `t ∈ ℚ \ {0, 1}` satisfy `legendreJ t = j₀`. -/
theorem prop7_2_legendre_j_fiber_le_six
    (j₀ : ℚ) (F : Finset ℚ)
    (hF : ∀ t ∈ F, t ≠ 0 ∧ t ≠ 1 ∧ legendreJ t = j₀) :
    F.card ≤ 6 :=
  prop7_2_legendre_j_fiber_le_six_proved j₀ F hF

/-- **Proposition 7.2 (`prop:lower`, §7.3 discriminant display) — Exact Hyperelliptic Discriminant (standalone)**:
For every `g ≥ 1`, `t, α, ζ ∈ ℂ` with `α^g = t` and `IsPrimitiveRoot ζ g`, the squared
Vandermonde discriminant product of the `2g + 1` roots of `x (x^g - 1) (x^g - t)` satisfies
`‖disc(f_t)‖ = g^{2g} · ‖t‖^{g+1} · ‖1 - t‖^{2g}`. -/
theorem prop7_2_hyperelliptic_discriminant
    (g : ℕ) (hg : 1 ≤ g) (t α ζ : ℂ) (hα : α ^ g = t) (hζ : IsPrimitiveRoot ζ g) :
    ‖∏ i : Fin (2 * g + 1), ∏ j ∈ Finset.univ.filter (i < ·),
        (hyperellipticRoots g α ζ i - hyperellipticRoots g α ζ j) ^ 2‖ =
      (g : ℝ) ^ (2 * g) * ‖t‖ ^ (g + 1) * ‖1 - t‖ ^ (2 * g) :=
  prop7_2_hyperelliptic_discriminant_proved g hg t α ζ hα hζ

/-- **Proposition 7.2 (`prop:lower`) `g ≥ 2` Möbius Uniqueness & Fiber Bound (standalone)**:
(1) A Möbius transformation `γ ∈ PGL_2(K)` has action on `ℙ^1(K)` uniquely determined by
`(γ(0), γ(∞), γ(1))`.
(2) Fixing a `(2g+2)`-element branch locus `B'`, at most `(2g+2)(2g+1)(2g)(2g-1)` parameters
`t ≠ 0, 1` have a Möbius map sending `{0, ∞, 1, t^{1/g}}` into `B'`. -/
theorem prop7_2_mobius_unique_and_fiber_bound
    {K : Type*} [Field K] [DecidableEq K] :
    (∀ γ₁ γ₂ : Mobius K,
      γ₁.eval (some 0) = γ₂.eval (some 0) →
      γ₁.eval none = γ₂.eval none →
      γ₁.eval (some 1) = γ₂.eval (some 1) →
      ∀ z : Option K, γ₁.eval z = γ₂.eval z) ∧
    (∀ (g : ℕ), 1 ≤ g →
      ∀ (B' : Finset (Option K)), B'.card = 2 * g + 2 →
      ∀ (T : Finset K) (α : K → K) (γ : K → Mobius K),
        (∀ t ∈ T, t ≠ 0 ∧ t ≠ 1 ∧ (α t) ^ g = t ∧
          (γ t).eval (some 0) ∈ B' ∧ (γ t).eval none ∈ B' ∧
          (γ t).eval (some 1) ∈ B' ∧ (γ t).eval (some (α t)) ∈ B') →
        T.card ≤ (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1)) :=
  prop7_2_mobius_unique_and_fiber_bound_proved

/-- **Proposition 7.2 (`prop:lower`) Stretched-Exponential Asymptotic (standalone)**:
For `0 < β < β'`, any `r_g : ℕ`, and `D > 0`, eventually
`exp ((s₀ + r_g)^β) ≤ exp (s₀^{β'}) / (48 · D)`. -/
theorem prop7_2_stretched_exponential_asymptotic
    (β β' : ℝ) (hβ : 0 < β) (hββ' : β < β') (r_g : ℕ) (D : ℝ) (hD : 0 < D) :
    ∃ S₀ : ℕ, ∀ s₀ : ℕ, S₀ ≤ s₀ →
      Real.exp (((s₀ + r_g : ℕ) : ℝ) ^ β) ≤ Real.exp ((s₀ : ℝ) ^ β') / (48 * D) :=
  prop7_2_stretched_exponential_asymptotic_proved β β' hβ hββ' r_g D hD

/-- **Proposition 7.2 (`prop:lower`) — Full Lower Bound Assembly in Every Genus `g ≥ 1`**:
Combining Konyagin--Soundararajan (`[KS07, Theorem 1]`), the `1/48` coprime-triple reduction,
the uniform fiber bounds (`6` for `g = 1`, `(2g+2)(2g+1)(2g)(2g-1)` for `g ≥ 2`), and Torelli,
arbitrarily large prime sets `S` have `≥ exp (|S|^β)` curves and PPAVs in every genus `g ≥ 1`. -/
theorem prop7_2_lower_bounds_all_genera
    (g : ℕ) (F : LowerBoundFamilyData g) (hKS : KonyaginSoundararajanProp)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 2 - Real.sqrt 2) (M : ℕ) :
    ∃ (S : Finset ℕ) (C_set : Finset F.CurveClass) (A_set : Finset F.PPAVClass),
      M ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p) ∧
      (∀ c ∈ C_set, F.goodRedCurve S c) ∧
      (∀ a ∈ A_set, F.goodRedPPAV S a) ∧
      Real.exp ((S.card : ℝ) ^ β) ≤ (C_set.card : ℝ) ∧
      Real.exp ((S.card : ℝ) ^ β) ≤ (A_set.card : ℝ) :=
  prop7_2_lower_bounds_all_genera_proved g F hKS β hβ0 hβ1 M

/-! ### Non-Vacuity of Every Explicit Hypothesis Package -/

/-- **Non-vacuity witness theorem**: Every explicit hypothesis structure introduced in
`SubexpShafarevich.Defs` is constructively inhabited by a concrete nontrivial witness
(including a rational elliptic-twist model with arbitrarily large admissible sets `contains23`). -/
theorem nonvacuity_all_packages :
    Nonempty AdjointReductionData ∧
    Nonempty SpecialSubvarietyLiftData ∧
    Nonempty StepEData ∧
    Nonempty AVCurvesTransferData ∧
    Nonempty SemistableTwistData ∧
    Nonempty ModuliStackTransferData ∧
    (∃ P : EllipticTwistParams,
      P.r₁ = 1 ∧ P.r₂ = 0 ∧ P.mu2 = 2 ∧ P.mu4 = 2 ∧ P.mu6 = 2 ∧ P.hK = 1 ∧
      ∀ N : ℕ, ∃ S : Finset ℕ, P.contains23 S ∧ N ≤ S.card) ∧
    (∀ g : ℕ, 1 ≤ g → Nonempty (LowerBoundFamilyData g)) :=
  nonvacuity_all_packages_proved

end SubexpShafarevich
