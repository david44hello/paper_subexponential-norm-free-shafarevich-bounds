-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Proofs of Theorems 1.2 and 1.5 (PPAVs, Curves, Semistable Twists, and Moduli Stack Period Transfer)
-/

@[expose] public section

namespace SubexpShafarevich

/-- Helper: in any characteristic-zero `F`-algebra (specifically `Module.End F V`),
if `N` is nilpotent (`N ^ k = 0`) and `(1 + N) ^ m = 1` with `m > 0`, then `N = 0`. -/
private lemma nilpotent_one_add_pow_eq_one
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (N : Module.End F V) (k m : ℕ) (hm : 0 < m)
    (h_nilp : N ^ k = 0) (h_pow : (1 + N) ^ m = 1) :
    N = 0 := by
  classical
  by_contra hN
  -- Find the minimal r ≥ 1 with N ^ (r + 1) = 0? Better: maximal s ≥ 1 with N ^ s ≠ 0.
  have h_exists : ∃ r : ℕ, N ^ (r + 1) = 0 := by
    cases k with
    | zero =>
      simp only [pow_zero] at h_nilp
      exact ⟨0, by rw [pow_one, ← mul_one N, h_nilp, mul_zero]⟩
    | succ k' => exact ⟨k', h_nilp⟩
  let r := Nat.find h_exists
  have hr_zero : N ^ (r + 1) = 0 := Nat.find_spec h_exists
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [hr_eq, zero_add, pow_one] at hr_zero
    exact hN hr_zero
  have hr_ne : N ^ r ≠ 0 := by
    have hlt : r - 1 < r := Nat.sub_lt hr_pos Nat.one_pos
    have hns := Nat.find_min h_exists hlt
    rwa [Nat.sub_add_cancel hr_pos] at hns
  -- Expand (1 + N)^m = ∑ j ∈ range (m + 1), C(m, j) • N^j using Commute 1 N
  have h_binom : (1 + N) ^ m = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : Module.End F V) * N ^ j := by
    rw [add_comm, (Commute.one_right N).add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, (Nat.cast_commute (m.choose j) (N ^ j)).eq]
  -- Multiply (1 + N)^m - 1 = 0 by N^(r - 1)
  have h_sub : (1 + N) ^ m - 1 = 0 := sub_eq_zero.mpr h_pow
  have h_sum_split : (1 + N) ^ m - 1 =
      ∑ j ∈ Finset.Ico 1 (m + 1), ((m.choose j : ℕ) : Module.End F V) * N ^ j := by
    rw [h_binom]
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    abel
  have h_mul_zero :
      (∑ j ∈ Finset.Ico 1 (m + 1), ((m.choose j : ℕ) : Module.End F V) * N ^ j) * N ^ (r - 1) = 0 := by
    rw [← h_sum_split, h_sub, zero_mul]
  rw [Finset.sum_mul] at h_mul_zero
  have h_split_1 : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [h_split_1, Finset.sum_insert (by simp)] at h_mul_zero
  have h_tail_zero :
      ∑ j ∈ Finset.Ico 2 (m + 1), (((m.choose j : ℕ) : Module.End F V) * N ^ j) * N ^ (r - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [mul_assoc, ← pow_add]
    have hge : r + 1 ≤ j + (r - 1) := by omega
    have hpow0 : N ^ (j + (r - 1)) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, hr_zero, zero_mul]
    rw [hpow0, mul_zero]
  rw [h_tail_zero, add_zero, Nat.choose_one_right, pow_one, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hr_pos] at h_mul_zero
  -- Now (m : Module.End F V) * N^r = 0, i.e., (m : F) • N^r = 0
  have h_smul : (m : F) • N ^ r = 0 := by
    ext v
    have hv := LinearMap.congr_fun h_mul_zero v
    have hv' : m • (N ^ r) v = 0 := by simpa [Module.End.mul_apply] using hv
    simpa [Nat.cast_smul_eq_nsmul] using hv'
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hNr0 : N ^ r = 0 := (smul_eq_zero.mp h_smul).resolve_left hm_ne
  exact hr_ne hNr0

/-- Proof of Theorem 1.2(3) linear algebra core:
In characteristic zero, the only unipotent operator of finite order is the identity. -/
theorem thm1_2_unipotent_finite_order_eq_one_proved
    {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (k m : ℕ) (hm : 0 < m)
    (h_unip : (T - 1) ^ k = 0) (h_fin : T ^ m = 1) :
    T = 1 := by
  have h1N : (1 + (T - 1)) ^ m = 1 := by simpa [add_sub_cancel] using h_fin
  have hN0 : T - 1 = 0 := nilpotent_one_add_pow_eq_one (T - 1) k m hm h_unip h1N
  exact sub_eq_zero.mp hN0

/-- Proof of Theorem 1.2(1)--(2) (`thm:av-curves`):
Varying-base and fixed-base norm-free subexponential bounds for PPAVs and curves of genus `g ≥ 2`. -/
theorem thm1_2_av_curves_varying_and_fixed_proved
    (D : AVCurvesTransferData) (ε : ℝ) (hε : 0 < ε)
    (h_Ag3 : HasSubexpBound D.countAg3 ε) :
    (∃ C' : ℝ, 0 < C' ∧ ∀ i : D.Inst,
      (D.countPPAV i : ℝ) ≤
        C' * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ))) ∧
      (D.countCurves i : ℝ) ≤
        C' * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ)))) ∧
    (∀ P_K : Finset ℕ, ∃ C_K : ℝ, 0 < C_K ∧ ∀ i : D.Inst, D.discPrimes i = P_K →
      (D.countPPAV i : ℝ) ≤ C_K * Real.exp (ε * (D.placeCount i : ℝ)) ∧
      (D.countCurves i : ℝ) ≤ C_K * Real.exp (ε * (D.placeCount i : ℝ))) := by
  rcases h_Ag3 with ⟨C, hC_pos, hC⟩
  have h_varying : ∀ i : D.Inst,
      (D.countPPAV i : ℝ) ≤
        C * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ))) := by
    intro i
    have h1 : (D.countPPAV i : ℝ) ≤ (D.countAg3 (D.badPrimes i ∪ D.discPrimes i) : ℝ) := by
      exact_mod_cast D.h_level3 i
    have h2 := hC (D.badPrimes i ∪ D.discPrimes i)
    have hcard : ((D.badPrimes i ∪ D.discPrimes i).card : ℝ) ≤
        (D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ) := by
      have hnat : (D.badPrimes i ∪ D.discPrimes i).card ≤ D.placeCount i + (D.discPrimes i).card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (D.h_bad_le_places i) _)
      exact_mod_cast hnat
    calc (D.countPPAV i : ℝ)
        ≤ (D.countAg3 (D.badPrimes i ∪ D.discPrimes i) : ℝ) := h1
      _ ≤ C * Real.exp (ε * ((D.badPrimes i ∪ D.discPrimes i).card : ℝ)) := h2
      _ ≤ C * Real.exp (ε * ((D.placeCount i : ℝ) + ((D.discPrimes i).card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
          apply Real.exp_le_exp.mpr
          nlinarith
  refine ⟨⟨C, hC_pos, fun i => ?_⟩, fun P_K => ?_⟩
  · have hP := h_varying i
    have hT : (D.countCurves i : ℝ) ≤ (D.countPPAV i : ℝ) := by
      exact_mod_cast D.h_torelli i
    exact ⟨hP, le_trans hT hP⟩
  · refine ⟨C * Real.exp (ε * (P_K.card : ℝ)), by positivity, fun i hi => ?_⟩
    have hP : (D.countPPAV i : ℝ) ≤ C * Real.exp (ε * (P_K.card : ℝ)) * Real.exp (ε * (D.placeCount i : ℝ)) := by
      have h1 := h_varying i
      rw [hi] at h1
      calc (D.countPPAV i : ℝ)
          ≤ C * Real.exp (ε * ((D.placeCount i : ℝ) + (P_K.card : ℝ))) := h1
        _ = C * Real.exp (ε * (P_K.card : ℝ)) * Real.exp (ε * (D.placeCount i : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hT : (D.countCurves i : ℝ) ≤ (D.countPPAV i : ℝ) := by
      exact_mod_cast D.h_torelli i
    exact ⟨hP, le_trans hT hP⟩

/-- Proof of Theorem 1.2(3) (`thm:av-curves`):
Everywhere-semistable `K`-isomorphism classes inherit the norm-free subexponential bound. -/
theorem thm1_2_semistable_k_classes_proved
    (D : SemistableTwistData) (ε : ℝ) (_hε : 0 < ε)
    (h_geom : HasSubexpBound D.countGeom ε) :
    HasSubexpBound D.countK ε := by
  rcases h_geom with ⟨C, hC_pos, hC⟩
  have hB_pos : (0 : ℝ) < (D.autBound : ℝ) ^ D.galCard := by
    have : (0 : ℝ) < (D.autBound : ℝ) := Nat.cast_pos.mpr D.h_aut_pos
    positivity
  refine ⟨C * (D.autBound : ℝ) ^ D.galCard, by positivity, fun S => ?_⟩
  have h1 : (D.countK S : ℝ) ≤ (D.countGeom S : ℝ) * (D.autBound : ℝ) ^ D.galCard := by
    exact_mod_cast D.h_fiber_cocycle S
  calc (D.countK S : ℝ)
      ≤ (D.countGeom S : ℝ) * (D.autBound : ℝ) ^ D.galCard := h1
    _ ≤ (C * Real.exp (ε * (S.card : ℝ))) * (D.autBound : ℝ) ^ D.galCard :=
        mul_le_mul_of_nonneg_right (hC S) (le_of_lt hB_pos)
    _ = C * (D.autBound : ℝ) ^ D.galCard * Real.exp (ε * (S.card : ℝ)) := by ring

/-- Proof of Theorem 1.5 (`thm:moduli`):
Stack-level period transfer across a finite cover and quasi-finite period map. -/
theorem thm1_5_moduli_stack_period_transfer_proved
    (D : ModuliStackTransferData) (ε : ℝ) (hε : 0 < ε)
    (h_comp : ∀ i : Fin D.nComp, HasSubexpBound (D.countShimuraComp i) ε) :
    HasSubexpBound D.countStack ε := by
  choose C hC_pos hC_bound using h_comp
  let C_tot : ℝ := (D.finiteExtra : ℝ) +
    (D.μ : ℝ) * (∑ i : Fin D.nComp, C i) * Real.exp (ε * (D.P_extra.card : ℝ)) + 1
  have hC_tot_pos : 0 < C_tot := by
    have hsum : 0 ≤ ∑ i : Fin D.nComp, C i :=
      Finset.sum_nonneg (fun i _ => le_of_lt (hC_pos i))
    have hμ : (0 : ℝ) ≤ (D.μ : ℝ) := Nat.cast_nonneg _
    have hexp : 0 ≤ Real.exp (ε * (D.P_extra.card : ℝ)) := le_of_lt (Real.exp_pos _)
    have hfe : (0 : ℝ) ≤ (D.finiteExtra : ℝ) := Nat.cast_nonneg _
    have hmul : 0 ≤ (D.μ : ℝ) * (∑ i : Fin D.nComp, C i) * Real.exp (ε * (D.P_extra.card : ℝ)) :=
      mul_nonneg (mul_nonneg hμ hsum) hexp
    dsimp only [C_tot]
    linarith
  refine ⟨C_tot, hC_tot_pos, fun P => ?_⟩
  have h1 : (D.countStack P : ℝ) ≤
      (D.finiteExtra : ℝ) + (D.μ : ℝ) * ∑ i : Fin D.nComp, (D.countShimuraComp i (P ∪ D.P_extra) : ℝ) := by
    exact_mod_cast D.h_transfer P
  have h2 : ∑ i : Fin D.nComp, (D.countShimuraComp i (P ∪ D.P_extra) : ℝ) ≤
      (∑ i : Fin D.nComp, C i) * Real.exp (ε * ((P ∪ D.P_extra).card : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hC_bound i (P ∪ D.P_extra))
  have hcard : ((P ∪ D.P_extra).card : ℝ) ≤ (P.card : ℝ) + (D.P_extra.card : ℝ) := by
    exact_mod_cast Finset.card_union_le P D.P_extra
  have hexp : Real.exp (ε * ((P ∪ D.P_extra).card : ℝ)) ≤
      Real.exp (ε * (D.P_extra.card : ℝ)) * Real.exp (ε * (P.card : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (ε * (P.card : ℝ)) := by
    have : 0 ≤ ε * (P.card : ℝ) := mul_nonneg (le_of_lt hε) (Nat.cast_nonneg _)
    exact Real.one_le_exp this
  have hsum_nn : 0 ≤ ∑ i : Fin D.nComp, C i :=
    Finset.sum_nonneg (fun i _ => le_of_lt (hC_pos i))
  have hμ_nn : (0 : ℝ) ≤ (D.μ : ℝ) := Nat.cast_nonneg _
  have hfe_nn : (0 : ℝ) ≤ (D.finiteExtra : ℝ) := Nat.cast_nonneg _
  calc (D.countStack P : ℝ)
      ≤ (D.finiteExtra : ℝ) + (D.μ : ℝ) * ((∑ i : Fin D.nComp, C i) *
          Real.exp (ε * ((P ∪ D.P_extra).card : ℝ))) := by
        linarith [mul_le_mul_of_nonneg_left h2 hμ_nn]
    _ ≤ (D.finiteExtra : ℝ) + (D.μ : ℝ) * ((∑ i : Fin D.nComp, C i) *
          (Real.exp (ε * (D.P_extra.card : ℝ)) * Real.exp (ε * (P.card : ℝ)))) := by
        have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hsum_nn) hμ_nn
        linarith
    _ = (D.finiteExtra : ℝ) +
          ((D.μ : ℝ) * (∑ i : Fin D.nComp, C i) * Real.exp (ε * (D.P_extra.card : ℝ))) *
          Real.exp (ε * (P.card : ℝ)) := by ring
    _ ≤ (D.finiteExtra : ℝ) * Real.exp (ε * (P.card : ℝ)) +
          ((D.μ : ℝ) * (∑ i : Fin D.nComp, C i) * Real.exp (ε * (D.P_extra.card : ℝ))) *
          Real.exp (ε * (P.card : ℝ)) + 1 * Real.exp (ε * (P.card : ℝ)) := by
        have hfe_exp : (D.finiteExtra : ℝ) ≤ (D.finiteExtra : ℝ) * Real.exp (ε * (P.card : ℝ)) :=
          le_mul_of_one_le_right hfe_nn h1_le_exp
        linarith
    _ = C_tot * Real.exp (ε * (P.card : ℝ)) := by
        dsimp only [C_tot]; ring

/-- Proof of Theorem 1.5(1) (`b_2 = 3`) linear algebra check:
A nondegenerate binary quadratic form `a x^2 + 2 b x y + c y^2` (`b^2 - a c ≠ 0`) over any
characteristic-zero field has at most `2` projective isotropic lines in `ℙ^1(F) ≃ Option F`. -/
theorem thm1_5_b2_eq_3_two_isotropic_lines_proved
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (a b c : F) (h_nondeg : b ^ 2 - a * c ≠ 0)
    (S : Finset (Option F))
    (h_iso : ∀ p ∈ S, isBinaryIsotropic a b c p) :
    S.card ≤ 2 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb0
      apply h_nondeg
      simp [ha, hb0]
    have h2b : (2 : F) * b ≠ 0 := mul_ne_zero (by norm_num) hb
    have hsub : S ⊆ {none, some (-c / (2 * b))} := by
      intro p hp
      have hiso := h_iso p hp
      cases p with
      | none => simp
      | some t =>
        simp only [isBinaryIsotropic, ha, zero_mul, zero_add] at hiso
        have ht : t = -c / (2 * b) := by
          apply eq_div_of_mul_eq h2b
          linear_combination hiso
        simp [ht]
    calc S.card ≤ ({none, some (-c / (2 * b))} : Finset (Option F)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · -- a ≠ 0: none ∉ S, and every some t ∈ S is a root of the degree-2 polynomial a X^2 + 2 b X + c
    let q : Polynomial F := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (2 * b) * Polynomial.X + Polynomial.C c
    have hq_deg : q.natDegree = 2 := by
      have h1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul_X_pow 2 a ha]
      have h2 : (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C c).natDegree < 2 := by
        calc (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C c).natDegree
            ≤ max (Polynomial.C (2 * b) * Polynomial.X).natDegree (Polynomial.C c).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := by
              apply max_le_max
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
              · simp
          _ < 2 := by norm_num
      have hq_eq : q = Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C c) := by
        dsimp only [q]; ring
      rw [hq_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; exact h2), h1]
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, Polynomial.natDegree_zero] at hq_deg
      norm_num at hq_deg
    -- Inject S into q.roots.toFinset via Option.some⁻¹
    have hnone : none ∉ S := fun hmem => ha (h_iso none hmem)
    let f : Option F → F := fun p => p.getD 0
    have hinj : Set.InjOn f (S : Set (Option F)) := by
      intro p₁ hp₁ p₂ hp₂ hfeq
      cases p₁ with
      | none => exact absurd hp₁ hnone
      | some t₁ =>
        cases p₂ with
        | none => exact absurd hp₂ hnone
        | some t₂ =>
          simpa [f] using hfeq
    have himg : S.image f ⊆ q.roots.toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      cases p with
      | none => exact absurd hp hnone
      | some t₀ =>
        have hiso := h_iso (some t₀) hp
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        simpa [f, q, isBinaryIsotropic] using hiso
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = 2 := hq_deg

end SubexpShafarevich
