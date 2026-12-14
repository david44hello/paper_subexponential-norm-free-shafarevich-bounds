-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 1.4: Exact Elliptic Curve Twist Counting and Two-Term Asymptotic

Formalization of Section 7.4 (Corollary 1.4, `cor:elliptic`) of:
*Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential
and Norm-Free*.

Proves the following deductions under the displayed hypotheses (standalone proofs for the
Weierstrass discriminant, exact-sequence, and base-2 optimality lemmas; conditional deductions
over `EllipticTwistParams` and `j`-invariant count bounds for the twist identity, remainder,
and `100%` share):
- `cor1_4_weierstrass_twist_discriminants_proved`: short Weierstrass discriminants and twist scaling;
- `cor1_4_exact_sequence_twist_count_proved`: finite-group exact-sequence cardinality `|G| = |ker φ| |Q|`;
- `cor1_4_exact_twist_identity_proved`: exact twist decomposition `N_K(S) = H_6 + H_4 + H_2 (J_K(S) - 2)`;
- `cor1_4_asymptotic_remainder_and_rational_proved`: `O((2 e^ε)^s)` remainder and `2·6^s + 2·4^s` over `ℚ`;
- `cor1_4_j0_hundred_percent_share_proved`: uniform convergence `H_6 / N_K(S) → 1`;
- `cor1_4_base_two_optimality_proved`: super-polynomial growth of `H_2 (J_ℚ(S) - 2) / 2^s`.
-/

@[expose] public section

namespace SubexpShafarevich

/-- **Corollary 1.4 (`cor:elliptic`) Weierstrass Discriminant Algebra (standalone)**:
Short Weierstrass discriminants of `y^2 = x^3 + 1` (`Δ = -432`), `y^2 = x^3 + x` (`Δ = -64`),
and the sextic/quartic/quadratic twist scaling laws `t^2`, `t^3`, `t^6`. -/
theorem cor1_4_weierstrass_twist_discriminants_proved
    {R : Type*} [CommRing R] (A B t : R) :
    weierstrassDisc (0 : R) 1 = -432 ∧
    weierstrassDisc (1 : R) 0 = -64 ∧
    weierstrassDisc 0 (t * B) = t ^ 2 * weierstrassDisc 0 B ∧
    weierstrassDisc (t * A) 0 = t ^ 3 * weierstrassDisc A 0 ∧
    weierstrassDisc (t ^ 2 * A) (t ^ 3 * B) = t ^ 6 * weierstrassDisc A B := by
  unfold weierstrassDisc
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Corollary 1.4 (`cor:elliptic`) Exact Sequence Cardinality (standalone)**:
For any surjective homomorphism `φ : G →* Q` between finite groups,
`Fintype.card G = Fintype.card (MonoidHom.ker φ) * Fintype.card Q`. -/
theorem cor1_4_exact_sequence_twist_count_proved
    {G Q : Type*} [Group G] [Group Q] [Fintype G] [Fintype Q]
    (φ : G →* Q) [Fintype (MonoidHom.ker φ)] (hsurj : Function.Surjective φ) :
    Fintype.card G = Fintype.card (MonoidHom.ker φ) * Fintype.card Q := by
  have h1 : Nat.card (MonoidHom.ker φ) * (MonoidHom.ker φ).index = Nat.card G :=
    Subgroup.card_mul_index (MonoidHom.ker φ)
  have h2 : (MonoidHom.ker φ).index = Nat.card (G ⧸ MonoidHom.ker φ) :=
    Subgroup.index_eq_card (MonoidHom.ker φ)
  have h3 : Nat.card (G ⧸ MonoidHom.ker φ) = Nat.card Q :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, ← h1, h2, h3]

/-- **Corollary 1.4(1) (`cor:elliptic`) — Exact Twist Identity (no Vojta input)**:
Summing twist classes over all represented `j`-invariants yields
`N_K(S) = H_6 + H_4 + H_2 · (J_K(S) - 2)` and `2 ≤ J_K(S)`. -/
theorem cor1_4_exact_twist_identity_proved
    (P : EllipticTwistParams) (S : Finset ℕ) (hS : P.contains23 S) :
    2 ≤ P.J_K S ∧
    P.N_K S =
      ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) +
      ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) +
      ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) * (P.J_K S - 2) := by
  have h0 : P.j0 ∈ P.Jset S := P.h_zero_mem S hS
  have h1728 : P.j1728 ∈ P.Jset S := P.h_1728_mem S hS
  have h1728' : P.j1728 ∈ (P.Jset S).erase P.j0 :=
    Finset.mem_erase.mpr ⟨P.hj_ne.symm, h1728⟩
  have hcard1 : ((P.Jset S).erase P.j0).card + 1 = (P.Jset S).card :=
    Finset.card_erase_add_one h0
  have hcard2 : (((P.Jset S).erase P.j0).erase P.j1728).card + 1 = ((P.Jset S).erase P.j0).card :=
    Finset.card_erase_add_one h1728'
  have hge2 : 2 ≤ P.J_K S := by
    unfold EllipticTwistParams.J_K
    omega
  refine ⟨hge2, ?_⟩
  unfold EllipticTwistParams.N_K EllipticTwistParams.J_K
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1728']
  rw [P.h_twist_0 S hS, P.h_twist_1728 S hS]
  have hsum : ∑ j ∈ ((P.Jset S).erase P.j0).erase P.j1728, P.twistCount S j =
      (((P.Jset S).erase P.j0).erase P.j1728).card *
        ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj1 := Finset.mem_erase.mp hj
    have hj2 := Finset.mem_erase.mp hj1.2
    exact P.h_twist_other S hS j hj2.2 hj2.1 hj1.1
  rw [hsum]
  have hcard_rest : (((P.Jset S).erase P.j0).erase P.j1728).card = (P.Jset S).card - 2 := by
    omega
  rw [hcard_rest]
  ring

private lemma ellipticHm_eq_mul_pow (m s r₁ r₂ mu cl : ℕ) (hsig : 1 ≤ r₁ + r₂) :
    ellipticHm m s r₁ r₂ mu cl = m ^ (r₁ + r₂ - 1) * mu * cl * m ^ s := by
  unfold ellipticHm
  have hexp : s + r₁ + r₂ - 1 = s + (r₁ + r₂ - 1) := by omega
  rw [hexp, pow_add]
  ring

/-- **Corollary 1.4(2) (`cor:elliptic`) — Subexponential Remainder & Rational Two-Term Formula**:
From `HasSubexpBound P.J_K ε`, proves `N_K(S) - (H_6 + H_4) ≤ C' · (2 e^ε)^s`, and over `ℚ`
(`r₁ = 1, r₂ = 0, |μ_m(ℚ)| = 2, h_ℚ = 1`) proves `N_ℚ(S) - (2·6^s + 2·4^s) ≤ 2 C · (2 e^ε)^s`. -/
theorem cor1_4_asymptotic_remainder_and_rational_proved
    (P : EllipticTwistParams) (ε : ℝ) (_hε : 0 < ε)
    (hJ : HasSubexpBound P.J_K ε) :
    (∃ C' : ℝ, 0 < C' ∧ ∀ S : Finset ℕ, P.contains23 S →
      (P.N_K S : ℝ) -
        ((ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) +
         (ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ)) ≤
        C' * (2 * Real.exp ε) ^ S.card) ∧
    (P.r₁ = 1 → P.r₂ = 0 → P.mu2 = 2 → P.mu4 = 2 → P.mu6 = 2 → P.hK = 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, P.contains23 S →
        (P.N_K S : ℝ) - (2 * (6 : ℝ) ^ S.card + 2 * (4 : ℝ) ^ S.card) ≤
          2 * C * (2 * Real.exp ε) ^ S.card) := by
  rcases hJ with ⟨C, hC_pos, hC_bound⟩
  constructor
  · refine ⟨(2 ^ (P.r₁ + P.r₂ - 1) * P.mu2 * P.hK : ℝ) * C, ?_, ?_⟩
    · have hmu2 : (0 : ℝ) < (P.mu2 : ℝ) := Nat.cast_pos.mpr P.hmu2
      have hhK : (0 : ℝ) < (P.hK : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one P.hhK)
      positivity
    · intro S hS
      have hid := (cor1_4_exact_twist_identity_proved P S hS).2
      have hsub : (P.N_K S : ℝ) -
          ((ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) +
           (ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ)) =
          (ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ) * ((P.J_K S - 2 : ℕ) : ℝ) := by
        have hcast : (P.N_K S : ℝ) =
            (ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) +
            (ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ) +
            (ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ) * ((P.J_K S - 2 : ℕ) : ℝ) := by
          exact_mod_cast hid
        linarith
      rw [hsub]
      have hH2_le : (ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ) ≤
          (2 ^ (P.r₁ + P.r₂ - 1) * P.mu2 * P.hK : ℝ) * (2 : ℝ) ^ S.card := by
        rw [ellipticHm_eq_mul_pow 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) P.h_sig]
        push_cast
        have hcl : (P.cl2 S : ℝ) ≤ (P.hK : ℝ) := Nat.cast_le.mpr (P.hcl2 S).2
        gcongr
      have hJ_le : ((P.J_K S - 2 : ℕ) : ℝ) ≤ C * Real.exp (ε * (S.card : ℝ)) := by
        calc ((P.J_K S - 2 : ℕ) : ℝ) ≤ (P.J_K S : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          _ ≤ C * Real.exp (ε * (S.card : ℝ)) := hC_bound S
      have hexp : (2 : ℝ) ^ S.card * Real.exp (ε * (S.card : ℝ)) =
          (2 * Real.exp ε) ^ S.card := by
        rw [mul_comm ε (S.card : ℝ), Real.exp_nat_mul, ← mul_pow]
      calc (ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ) * ((P.J_K S - 2 : ℕ) : ℝ)
          ≤ ((2 ^ (P.r₁ + P.r₂ - 1) * P.mu2 * P.hK : ℝ) * (2 : ℝ) ^ S.card) *
              (C * Real.exp (ε * (S.card : ℝ))) := by
            gcongr
        _ = (2 ^ (P.r₁ + P.r₂ - 1) * P.mu2 * P.hK : ℝ) * C *
              ((2 : ℝ) ^ S.card * Real.exp (ε * (S.card : ℝ))) := by ring
        _ = (2 ^ (P.r₁ + P.r₂ - 1) * P.mu2 * P.hK : ℝ) * C * (2 * Real.exp ε) ^ S.card := by
            rw [hexp]
  · intro hr1 hr2 hmu2 hmu4 hmu6 hhK
    refine ⟨C, hC_pos, ?_⟩
    intro S hS
    have hcl2 : P.cl2 S = 1 := by have := P.hcl2 S; omega
    have hcl4 : P.cl4 S = 1 := by have := P.hcl4 S; omega
    have hcl6 : P.cl6 S = 1 := by have := P.hcl6 S; omega
    have hid := (cor1_4_exact_twist_identity_proved P S hS).2
    have hH6 : ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) = 2 * 6 ^ S.card := by
      unfold ellipticHm; rw [hr1, hr2, hmu6, hcl6]; simp only [add_zero, Nat.add_sub_cancel, mul_one]; ring
    have hH4 : ellipticHm 4 S.card P.r₁ P.r₂ P.mu4 (P.cl4 S) = 2 * 4 ^ S.card := by
      unfold ellipticHm; rw [hr1, hr2, hmu4, hcl4]; simp only [add_zero, Nat.add_sub_cancel, mul_one]; ring
    have hH2 : ellipticHm 2 S.card P.r₁ P.r₂ P.mu2 (P.cl2 S) = 2 * 2 ^ S.card := by
      unfold ellipticHm; rw [hr1, hr2, hmu2, hcl2]; simp only [add_zero, Nat.add_sub_cancel, mul_one]; ring
    rw [hH6, hH4, hH2] at hid
    have hcast : (P.N_K S : ℝ) =
        2 * (6 : ℝ) ^ S.card + 2 * (4 : ℝ) ^ S.card +
        2 * (2 : ℝ) ^ S.card * ((P.J_K S - 2 : ℕ) : ℝ) := by
      exact_mod_cast hid
    have hsub : (P.N_K S : ℝ) - (2 * (6 : ℝ) ^ S.card + 2 * (4 : ℝ) ^ S.card) =
        2 * (2 : ℝ) ^ S.card * ((P.J_K S - 2 : ℕ) : ℝ) := by linarith
    rw [hsub]
    have hJ_le : ((P.J_K S - 2 : ℕ) : ℝ) ≤ C * Real.exp (ε * (S.card : ℝ)) := by
      calc ((P.J_K S - 2 : ℕ) : ℝ) ≤ (P.J_K S : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ ≤ C * Real.exp (ε * (S.card : ℝ)) := hC_bound S
    have hexp : (2 : ℝ) ^ S.card * Real.exp (ε * (S.card : ℝ)) =
        (2 * Real.exp ε) ^ S.card := by
      rw [mul_comm ε (S.card : ℝ), Real.exp_nat_mul, ← mul_pow]
    calc 2 * (2 : ℝ) ^ S.card * ((P.J_K S - 2 : ℕ) : ℝ)
        ≤ 2 * (2 : ℝ) ^ S.card * (C * Real.exp (ε * (S.card : ℝ))) := by gcongr
      _ = 2 * C * ((2 : ℝ) ^ S.card * Real.exp (ε * (S.card : ℝ))) := by ring
      _ = 2 * C * (2 * Real.exp ε) ^ S.card := by rw [hexp]

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
    rw [← Real.exp_add]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Corollary 1.4(2) (`cor:elliptic`) — Asymptotically `100%` Have `j = 0`**:
Uniformly in the primes in `S`, as `|S| → ∞` the ratio `H_6 / N_K(S)` converges to `1`. -/
theorem cor1_4_j0_hundred_percent_share_proved
    (P : EllipticTwistParams)
    (hJ : HasSubexpBound P.J_K (1 / 2)) :
    ∀ η : ℝ, 0 < η → ∃ s₀ : ℕ, ∀ S : Finset ℕ, P.contains23 S → s₀ ≤ S.card →
      |(ellipticHm 6 S.card P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ) / (P.N_K S : ℝ) - 1| < η := by
  rcases hJ with ⟨C, hC_pos, hC_bound⟩
  let d6 : ℝ := (6 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu6 : ℝ)
  have hd6_pos : 0 < d6 := by
    have hmu6 : (0 : ℝ) < (P.mu6 : ℝ) := Nat.cast_pos.mpr P.hmu6
    positivity
  let A : ℝ := ((4 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu4 : ℝ) * (P.hK : ℝ) +
    (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * C) / d6
  have hA_pos : 0 < A := by
    have hmu2 : (0 : ℝ) < (P.mu2 : ℝ) := Nat.cast_pos.mpr P.hmu2
    have hmu4 : (0 : ℝ) < (P.mu4 : ℝ) := Nat.cast_pos.mpr P.hmu4
    have hhK : (0 : ℝ) < (P.hK : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one P.hhK)
    positivity
  intro η hη
  have htend : Filter.Tendsto (fun s : ℕ => (2 / 3 : ℝ) ^ s) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases Metric.tendsto_atTop.mp htend (η / A) (div_pos hη hA_pos) with ⟨s₀, hs₀⟩
  refine ⟨s₀, ?_⟩
  intro S hS hs
  set s := S.card
  set H6 : ℝ := (ellipticHm 6 s P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ)
  set H4 : ℝ := (ellipticHm 4 s P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ)
  set H2 : ℝ := (ellipticHm 2 s P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ)
  have hid := (cor1_4_exact_twist_identity_proved P S hS).2
  have hN_eq : (P.N_K S : ℝ) = H6 + H4 + H2 * ((P.J_K S - 2 : ℕ) : ℝ) := by
    dsimp only [H6, H4, H2]
    exact_mod_cast hid
  have hH6_lb : d6 * (6 : ℝ) ^ s ≤ H6 := by
    change d6 * (6 : ℝ) ^ s ≤ (ellipticHm 6 s P.r₁ P.r₂ P.mu6 (P.cl6 S) : ℝ)
    rw [ellipticHm_eq_mul_pow 6 s P.r₁ P.r₂ P.mu6 (P.cl6 S) P.h_sig]
    push_cast
    have hcl6 : (1 : ℝ) ≤ (P.cl6 S : ℝ) := Nat.one_le_cast.mpr (P.hcl6 S).1
    have h6pos : (0 : ℝ) ≤ (6 : ℝ) ^ s := by positivity
    have : d6 * 1 * (6 : ℝ) ^ s ≤ d6 * (P.cl6 S : ℝ) * (6 : ℝ) ^ s := by gcongr
    linarith
  have hH6_pos : 0 < H6 := lt_of_lt_of_le (mul_pos hd6_pos (by positivity)) hH6_lb
  have hH4_nonneg : 0 ≤ H4 := Nat.cast_nonneg _
  have hH2_nonneg : 0 ≤ H2 := Nat.cast_nonneg _
  have hN_ge : H6 ≤ (P.N_K S : ℝ) := by
    rw [hN_eq]
    have : 0 ≤ H2 * ((P.J_K S - 2 : ℕ) : ℝ) := by positivity
    linarith
  have hN_pos : 0 < (P.N_K S : ℝ) := lt_of_lt_of_le hH6_pos hN_ge
  have habs : |H6 / (P.N_K S : ℝ) - 1| =
      (H4 + H2 * ((P.J_K S - 2 : ℕ) : ℝ)) / (P.N_K S : ℝ) := by
    have hle1 : H6 / (P.N_K S : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hN_ge
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hne : (P.N_K S : ℝ) ≠ 0 := ne_of_gt hN_pos
    field_simp [hne]
    linarith
  rw [habs]
  have hH4_ub : H4 ≤ (4 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu4 : ℝ) * (P.hK : ℝ) * (4 : ℝ) ^ s := by
    change (ellipticHm 4 s P.r₁ P.r₂ P.mu4 (P.cl4 S) : ℝ) ≤ _
    rw [ellipticHm_eq_mul_pow 4 s P.r₁ P.r₂ P.mu4 (P.cl4 S) P.h_sig]
    push_cast
    have hcl4 : (P.cl4 S : ℝ) ≤ (P.hK : ℝ) := Nat.cast_le.mpr (P.hcl4 S).2
    gcongr
  have hH2J_ub : H2 * ((P.J_K S - 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * C * (4 : ℝ) ^ s := by
    have hH2_ub : H2 ≤ (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * (2 : ℝ) ^ s := by
      change (ellipticHm 2 s P.r₁ P.r₂ P.mu2 (P.cl2 S) : ℝ) ≤ _
      rw [ellipticHm_eq_mul_pow 2 s P.r₁ P.r₂ P.mu2 (P.cl2 S) P.h_sig]
      push_cast
      have hcl2 : (P.cl2 S : ℝ) ≤ (P.hK : ℝ) := Nat.cast_le.mpr (P.hcl2 S).2
      gcongr
    have hJ_ub : ((P.J_K S - 2 : ℕ) : ℝ) ≤ C * Real.exp ((1 / 2 : ℝ) * (s : ℝ)) := by
      calc ((P.J_K S - 2 : ℕ) : ℝ) ≤ (P.J_K S : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ ≤ C * Real.exp ((1 / 2 : ℝ) * (s : ℝ)) := hC_bound S
    have h2exp : (2 : ℝ) ^ s * Real.exp ((1 / 2 : ℝ) * (s : ℝ)) ≤ (4 : ℝ) ^ s := by
      rw [mul_comm (1 / 2 : ℝ) (s : ℝ), Real.exp_nat_mul, ← mul_pow]
      have hlt : 2 * Real.exp (1 / 2 : ℝ) ≤ 4 := by linarith [exp_half_lt_two]
      have hnn : 0 ≤ 2 * Real.exp (1 / 2 : ℝ) := by positivity
      exact pow_le_pow_left₀ hnn hlt s
    calc H2 * ((P.J_K S - 2 : ℕ) : ℝ)
        ≤ ((2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * (2 : ℝ) ^ s) *
            (C * Real.exp ((1 / 2 : ℝ) * (s : ℝ))) := by gcongr
      _ = (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * C *
            ((2 : ℝ) ^ s * Real.exp ((1 / 2 : ℝ) * (s : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * C * (4 : ℝ) ^ s := by
            gcongr
  have hpow_lt : (2 / 3 : ℝ) ^ s < η / A := by
    have h1 := hs₀ s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  have h46 : (4 : ℝ) ^ s / (6 : ℝ) ^ s = (2 / 3 : ℝ) ^ s := by
    rw [← div_pow]
    norm_num
  calc (H4 + H2 * ((P.J_K S - 2 : ℕ) : ℝ)) / (P.N_K S : ℝ)
      ≤ (H4 + H2 * ((P.J_K S - 2 : ℕ) : ℝ)) / (d6 * (6 : ℝ) ^ s) := by
        have hden_pos : 0 < d6 * (6 : ℝ) ^ s := mul_pos hd6_pos (by positivity)
        have hnum_nn : 0 ≤ H4 + H2 * ((P.J_K S - 2 : ℕ) : ℝ) := by positivity
        exact div_le_div_of_nonneg_left hnum_nn hden_pos (le_trans hH6_lb hN_ge)
    _ ≤ (((4 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu4 : ℝ) * (P.hK : ℝ) +
          (2 : ℝ) ^ (P.r₁ + P.r₂ - 1) * (P.mu2 : ℝ) * (P.hK : ℝ) * C) * (4 : ℝ) ^ s) /
          (d6 * (6 : ℝ) ^ s) := by
        have hden_nn : 0 ≤ d6 * (6 : ℝ) ^ s := by positivity
        refine div_le_div_of_nonneg_right ?_ hden_nn
        linarith
    _ = A * ((4 : ℝ) ^ s / (6 : ℝ) ^ s) := by
        dsimp only [A]
        ring
    _ = A * (2 / 3 : ℝ) ^ s := by rw [h46]
    _ < A * (η / A) := mul_lt_mul_of_pos_left hpow_lt hA_pos
    _ = η := mul_div_cancel₀ η (ne_of_gt hA_pos)

/-- **Corollary 1.4(1) (`cor:elliptic`) — Optimality of Base `2` (standalone)**:
Whenever `J_ℚ(S) ≥ exp ((s - 2)^γ)` with `γ > 0`, the ratio `H_2 (J_ℚ(S) - 2) / 2^s`
grows faster than every polynomial `M · s^k`. -/
theorem cor1_4_base_two_optimality_proved
    (γ : ℝ) (hγ : 0 < γ) (M : ℝ) (k : ℕ) :
    ∃ s₀ : ℕ, ∀ (s J : ℕ), s₀ ≤ s →
      Real.exp (((s - 2 : ℕ) : ℝ) ^ γ) ≤ (J : ℝ) →
      M * (s : ℝ) ^ k < (2 * (2 : ℝ) ^ s * ((J - 2 : ℕ) : ℝ)) / ((2 : ℝ) ^ s) := by
  let N : ℕ := Nat.ceil ((k + 1 : ℝ) / γ) + 1
  have hN_ge : (k + 1 : ℝ) ≤ (N : ℝ) * γ := by
    have h1 : (k + 1 : ℝ) / γ ≤ (Nat.ceil ((k + 1 : ℝ) / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((k + 1 : ℝ) / γ) : ℝ) ≤ (N : ℝ) := by
      dsimp only [N]
      push_cast
      linarith
    exact (div_le_iff₀ hγ).mp (le_trans h1 h2)
  let B : ℝ := (2 : ℝ) ^ (k + 1) * (N.factorial : ℝ) * (max M 0 + 5)
  let s₀ : ℕ := max 4 (Nat.ceil B + 1)
  refine ⟨s₀, ?_⟩
  intro s J hs hJ
  have hs4 : 4 ≤ s := le_trans (le_max_left _ _) hs
  have hsB : B ≤ (s : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : Nat.ceil B + 1 ≤ s := le_trans (le_max_right _ _) hs
    have h3 : (Nat.ceil B : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast h2
    linarith
  have hs2_ge : (s : ℝ) / 2 ≤ ((s - 2 : ℕ) : ℝ) := by
    have hcast : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ s)]
      norm_num
    have hs4' : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    linarith
  have hs2_one : (1 : ℝ) ≤ (s : ℝ) / 2 := by
    have hs4' : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    linarith
  have hx_nonneg : 0 ≤ ((s - 2 : ℕ) : ℝ) ^ γ := by positivity
  have hexp_ge : (((s - 2 : ℕ) : ℝ) ^ γ) ^ N / (N.factorial : ℝ) ≤
      Real.exp (((s - 2 : ℕ) : ℝ) ^ γ) :=
    Real.pow_div_factorial_le_exp _ hx_nonneg N
  have hpow_rpow : (((s - 2 : ℕ) : ℝ) ^ γ) ^ N = ((s - 2 : ℕ) : ℝ) ^ (γ * (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hrpow_ge : ((s : ℝ) / 2) ^ (k + 1) ≤ ((s - 2 : ℕ) : ℝ) ^ (γ * (N : ℝ)) := by
    calc ((s : ℝ) / 2) ^ (k + 1)
        = ((s : ℝ) / 2) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((s : ℝ) / 2) ^ (γ * (N : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hs2_one ?_
          push_cast
          linarith
      _ ≤ ((s - 2 : ℕ) : ℝ) ^ (γ * (N : ℝ)) := by
          refine Real.rpow_le_rpow (by positivity) hs2_ge (by positivity)
  have hfact_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hJ_big : (max M 0 + 5) * (s : ℝ) ^ k ≤ (J : ℝ) := by
    have h1 : ((s : ℝ) / 2) ^ (k + 1) / (N.factorial : ℝ) ≤ (J : ℝ) := by
      calc ((s : ℝ) / 2) ^ (k + 1) / (N.factorial : ℝ)
          ≤ ((s - 2 : ℕ) : ℝ) ^ (γ * (N : ℝ)) / (N.factorial : ℝ) := by gcongr
        _ = (((s - 2 : ℕ) : ℝ) ^ γ) ^ N / (N.factorial : ℝ) := by rw [hpow_rpow]
        _ ≤ Real.exp (((s - 2 : ℕ) : ℝ) ^ γ) := hexp_ge
        _ ≤ (J : ℝ) := hJ
    have h2 : (max M 0 + 5) * (s : ℝ) ^ k ≤ ((s : ℝ) / 2) ^ (k + 1) / (N.factorial : ℝ) := by
      rw [div_pow, pow_succ]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * (N.factorial : ℝ) := by positivity
      have hstep : (max M 0 + 5) * (s : ℝ) ^ k * ((2 : ℝ) ^ (k + 1) * (N.factorial : ℝ)) ≤
          (s : ℝ) ^ k * (s : ℝ) := by
        have : B * (s : ℝ) ^ k ≤ (s : ℝ) * (s : ℝ) ^ k := by gcongr
        dsimp only [B] at this
        linarith
      rw [div_div]
      exact (le_div_iff₀ hden_pos).mpr hstep
    exact le_trans h2 h1
  have hsk_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ k := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      have : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
      linarith
    exact one_le_pow₀ hs1
  have hJ_ge5 : (5 : ℝ) ≤ (J : ℝ) := by
    have hmax : (0 : ℝ) ≤ max M 0 := le_max_right M 0
    nlinarith
  have hJ_ge2_nat : 2 ≤ J := by
    have : (2 : ℝ) ≤ (J : ℝ) := by linarith
    exact_mod_cast this
  have h2pow_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hrhs : (2 * (2 : ℝ) ^ s * ((J - 2 : ℕ) : ℝ)) / ((2 : ℝ) ^ s) =
      2 * ((J : ℝ) - 2) := by
    rw [Nat.cast_sub hJ_ge2_nat]
    push_cast
    field_simp [h2pow_ne]
  rw [hrhs]
  have hM_le : M * (s : ℝ) ^ k ≤ max M 0 * (s : ℝ) ^ k := by
    gcongr
    exact le_max_left M 0
  have hmax_nn : 0 ≤ max M 0 * (s : ℝ) ^ k := by
    have : 0 ≤ max M 0 := le_max_right M 0
    positivity
  linarith

end SubexpShafarevich
