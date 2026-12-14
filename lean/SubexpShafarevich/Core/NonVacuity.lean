-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Tactic

/-!
# Non-Vacuity Witnesses for Every Explicit Hypothesis Package in `SubexpShafarevich.Defs`
-/

@[expose] public section

namespace SubexpShafarevich

/-- Every explicit hypothesis structure introduced in `SubexpShafarevich.Defs` is constructively
inhabited by a concrete nontrivial witness (including `StepEData`, a rational elliptic-twist
model with unbounded admissible sets `contains23`, and `LowerBoundFamilyData g` for every `g ≥ 1`). -/
theorem nonvacuity_all_packages_proved :
    Nonempty AdjointReductionData ∧
    Nonempty SpecialSubvarietyLiftData ∧
    Nonempty StepEData ∧
    Nonempty AVCurvesTransferData ∧
    Nonempty SemistableTwistData ∧
    Nonempty ModuliStackTransferData ∧
    (∃ P : EllipticTwistParams,
      P.r₁ = 1 ∧ P.r₂ = 0 ∧ P.mu2 = 2 ∧ P.mu4 = 2 ∧ P.mu6 = 2 ∧ P.hK = 1 ∧
      ∀ N : ℕ, ∃ S : Finset ℕ, P.contains23 S ∧ N ≤ S.card) ∧
    (∀ g : ℕ, 1 ≤ g → Nonempty (LowerBoundFamilyData g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- AdjointReductionData
    exact ⟨{
      m := 1
      hm := Nat.one_pos
      countM := fun _ => 1
      countM' := fun _ => 1
      countFactor := fun _ _ => 1
      degPsi := 1
      hdegPsi := Nat.one_pos
      P1 := ∅
      P3 := ∅
      h_lift := fun _ => le_rfl
      h_proj := fun _ => by simp
    }⟩
  · -- SpecialSubvarietyLiftData
    exact ⟨{
      countZ := fun _ => 1
      countMH := fun _ => 1
      P1 := ∅
      h_lift := fun _ => le_rfl
    }⟩
  · -- StepEData (concrete consistent witness: Y m = Fin 2, 𝒳 m = {0}, Z_n z ↔ ∀ i, z i = 0)
    exact ⟨{
      Y := fun _ => Fin 2
      ε₀ := 1
      hε₀ := zero_lt_one
      c' := 1
      hc' := zero_lt_one
      n₀ := 1
      C₀ := 1
      hC₀ := zero_lt_one
      C_B := 1
      hC_B := zero_lt_one
      P := fun _ => ∅
      hP_prime := fun _ _ hp => by simp at hp
      𝒳 := fun _ => {0}
      h𝒳_ne := fun _ => Finset.singleton_nonempty 0
      H := fun _ _ => 1
      hH_ge_one := fun _ _ _ => le_rfl
      h_B := fun _ => 0
      hh_B_nonneg := fun _ => le_rfl
      supp := fun _ _ => ∅
      hsupp_sub := fun _ _ _ => Finset.Subset.rfl
      hsupp_cost := fun _ _ _ => by simp [weight]
      w_base := fun _ => 0
      hw_base := fun _ => by norm_num
      M₀ := fun _ _ => 0
      Z_n := fun _ _ _ z => ∀ i, z i = 0
      hZ_proper := fun n hn _ _ => by
        refine ⟨fun _ => 1, ?_⟩
        intro hall
        have h10 : (1 : Fin 2) = 0 := hall ⟨0, hn⟩
        exact absurd h10 (by decide)
      C'_n := fun _ _ => 0
      h_power := fun _ _ _ _ x hx hnotZ => by
        exfalso
        apply hnotZ
        intro i
        have := hx i
        simpa using this
      N_North := fun _ => 1
      h_northcott := fun _ _ => by
        calc (({0} : Finset (Fin 2)).filter _).card ≤ ({0} : Finset (Fin 2)).card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_singleton 0
      M_n := fun _ _ => 1
      C_slice := fun _ _ => 1
      h_slice_bound := fun _ _ _ _ _ _ _ _ _ S hS_sub _ => by
        have hle : S.card ≤ 1 := le_trans (Finset.card_le_card hS_sub) (by simp)
        have hreal : (S.card : ℝ) ≤ 1 := by exact_mod_cast hle
        simpa using hreal
    }⟩
  · -- AVCurvesTransferData
    exact ⟨{
      Inst := Finset ℕ
      discPrimes := fun _ => ∅
      badPrimes := fun S => S
      placeCount := fun S => S.card
      h_bad_le_places := fun _ => le_rfl
      countAg3 := fun _ => 1
      countPPAV := fun _ => 1
      countCurves := fun _ => 1
      h_level3 := fun _ => le_rfl
      h_torelli := fun _ => le_rfl
    }⟩
  · -- SemistableTwistData
    exact ⟨{
      countGeom := fun _ => 1
      countK := fun _ => 1
      galCard := 1
      autBound := 2
      h_aut_pos := by norm_num
      h_fiber_cocycle := fun _ => by norm_num
    }⟩
  · -- ModuliStackTransferData
    exact ⟨{
      nComp := 1
      countStack := fun _ => 1
      countShimuraComp := fun _ _ => 1
      P_extra := ∅
      μ := 1
      hμ := Nat.one_pos
      finiteExtra := 0
      h_transfer := fun _ => by simp
    }⟩
  · -- EllipticTwistParams (concrete K = ℚ witness with arbitrarily large admissible sets)
    refine ⟨{
      r₁ := 1
      r₂ := 0
      h_sig := le_rfl
      mu2 := 2
      mu4 := 2
      mu6 := 2
      hmu2 := by norm_num
      hmu4 := by norm_num
      hmu6 := by norm_num
      hK := 1
      hhK := le_rfl
      cl2 := fun _ => 1
      cl4 := fun _ => 1
      cl6 := fun _ => 1
      hcl2 := fun _ => ⟨le_rfl, le_rfl⟩
      hcl4 := fun _ => ⟨le_rfl, le_rfl⟩
      hcl6 := fun _ => ⟨le_rfl, le_rfl⟩
      JType := ℚ
      j0 := 0
      j1728 := 1728
      hj_ne := by norm_num
      Jset := fun _ => ({0, 1728} : Finset ℚ)
      twistCount := fun S j =>
        if j = 0 then ellipticHm 6 S.card 1 0 2 1
        else if j = 1728 then ellipticHm 4 S.card 1 0 2 1
        else ellipticHm 2 S.card 1 0 2 1
      contains23 := fun S => 2 ∈ S ∧ 3 ∈ S
      h_card23 := fun S hS => by
        have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hS.1; exact hS.2]
        exact le_trans (by decide) (Finset.card_le_card hsub)
      h_zero_mem := fun _ _ => by simp
      h_1728_mem := fun _ _ => by simp
      h_twist_0 := fun _ _ => by simp
      h_twist_1728 := fun _ _ => by norm_num
      h_twist_other := fun _ _ j _ hj0 hj1728 => by simp [hj0, hj1728]
    }, rfl, rfl, rfl, rfl, rfl, rfl, fun N => ?_⟩
    refine ⟨Finset.range (N + 4), ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    rw [Finset.card_range]
    omega
  · -- LowerBoundFamilyData g for every g ≥ 1
    intro g hg
    refine ⟨{
      hg := hg
      P_g := {2}
      hPg_prime := fun p hp => by simp at hp; subst hp; exact Nat.prime_two
      CurveClass := ℚ
      PPAVClass := ℚ
      goodRedCurve := fun _ _ => True
      goodRedPPAV := fun _ _ => True
      curveOf := id
      jac := id
      h_torelli := Function.injective_id
      h_jac_good := fun _ _ _ => trivial
      h_good_red := fun _ _ _ _ _ _ => trivial
      h_fiber := fun U c _ => by
        have hsub : U.filter (fun t => id t = c) ⊆ {c} := by
          intro x hx
          simp only [Finset.mem_filter, id_eq] at hx
          simp [hx.2]
        have hle1 : (U.filter (fun t => id t = c)).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        split_ifs with hg1
        · omega
        · have hg2 : 2 ≤ g := by omega
          have h1 : 1 ≤ 2 * g + 2 := by omega
          have h2 : 1 ≤ 2 * g + 1 := by omega
          have h3 : 1 ≤ 2 * g := by omega
          have h4 : 1 ≤ 2 * g - 1 := by omega
          have hprod : 1 ≤ (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
            simpa using this
          exact le_trans hle1 hprod
    }⟩

end SubexpShafarevich
