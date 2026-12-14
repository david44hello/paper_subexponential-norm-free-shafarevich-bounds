-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Step A Proofs: Adjoint-Factor Reduction and Special-Subvariety Elimination
-/

@[expose] public section

namespace SubexpShafarevich

/-- Proof of Proposition 2.4 (`prop:adjoint`):
Given `M ←π M' →ψ ∏_{j=1}^m M_j`, splitting the rate as `ε / m` across the `m ≥ 1`
`ℚ`-simple adjoint factors and absorbing `deg(ψ)` and `|P₃|` yields `HasSubexpBound D.countM ε`. -/
theorem prop2_4_adjoint_factor_reduction_proved
    (D : AdjointReductionData)
    (h_factors : ∀ j : Fin D.m, ∀ ε' : ℝ, 0 < ε' → HasSubexpBound (D.countFactor j) ε')
    (ε : ℝ) (hε : 0 < ε) :
    HasSubexpBound D.countM ε := by
  have hm_pos : (0 : ℝ) < (D.m : ℝ) := Nat.cast_pos.mpr D.hm
  have hεm : 0 < ε / (D.m : ℝ) := div_pos hε hm_pos
  have h_choice : ∀ j : Fin D.m,
      ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ,
        (D.countFactor j P : ℝ) ≤ C * Real.exp ((ε / (D.m : ℝ)) * (P.card : ℝ)) :=
    fun j => h_factors j (ε / (D.m : ℝ)) hεm
  choose C hC_pos hC_bound using h_choice
  refine ⟨(D.degPsi : ℝ) * (∏ j : Fin D.m, C j) * Real.exp (ε * (D.P3.card : ℝ)), ?_, ?_⟩
  · have hdeg : (0 : ℝ) < (D.degPsi : ℝ) := Nat.cast_pos.mpr D.hdegPsi
    have hprod : 0 < ∏ j : Fin D.m, C j := Finset.prod_pos (fun j _ => hC_pos j)
    positivity
  · intro P
    have h1 : (D.countM P : ℝ) ≤ (D.degPsi : ℝ) * ∏ j : Fin D.m, (D.countFactor j (P ∪ D.P3) : ℝ) := by
      have hnat : D.countM P ≤ D.degPsi * ∏ j : Fin D.m, D.countFactor j (P ∪ D.P3) :=
        le_trans (D.h_lift P) (D.h_proj P)
      exact_mod_cast hnat
    have h2 : ∏ j : Fin D.m, (D.countFactor j (P ∪ D.P3) : ℝ) ≤
        ∏ j : Fin D.m, (C j * Real.exp ((ε / (D.m : ℝ)) * ((P ∪ D.P3).card : ℝ))) := by
      have hprod_mono : ∀ (s : Finset (Fin D.m)),
          ∏ j ∈ s, (D.countFactor j (P ∪ D.P3) : ℝ) ≤
          ∏ j ∈ s, (C j * Real.exp ((ε / (D.m : ℝ)) * ((P ∪ D.P3).card : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hC_bound a (P ∪ D.P3)) ih
            (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
            (mul_nonneg (le_of_lt (hC_pos a)) (le_of_lt (Real.exp_pos _)))
      exact hprod_mono Finset.univ
    have h3 : ∏ j : Fin D.m, (C j * Real.exp ((ε / (D.m : ℝ)) * ((P ∪ D.P3).card : ℝ))) =
        (∏ j : Fin D.m, C j) * Real.exp (ε * ((P ∪ D.P3).card : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.exp_nat_mul]
      congr 1
      have hne : (D.m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hne]
    have hcard : ((P ∪ D.P3).card : ℝ) ≤ (P.card : ℝ) + (D.P3.card : ℝ) := by
      exact_mod_cast Finset.card_union_le P D.P3
    have hexp : Real.exp (ε * ((P ∪ D.P3).card : ℝ)) ≤
        Real.exp (ε * (D.P3.card : ℝ)) * Real.exp (ε * (P.card : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hdeg_nn : (0 : ℝ) ≤ (D.degPsi : ℝ) := Nat.cast_nonneg _
    have hprod_nn : 0 ≤ ∏ j : Fin D.m, C j := Finset.prod_nonneg (fun j _ => le_of_lt (hC_pos j))
    calc (D.countM P : ℝ)
        ≤ (D.degPsi : ℝ) * ∏ j : Fin D.m, (D.countFactor j (P ∪ D.P3) : ℝ) := h1
      _ ≤ (D.degPsi : ℝ) * ((∏ j : Fin D.m, C j) * Real.exp (ε * ((P ∪ D.P3).card : ℝ))) := by
          rw [← h3]
          exact mul_le_mul_of_nonneg_left h2 hdeg_nn
      _ ≤ (D.degPsi : ℝ) * ((∏ j : Fin D.m, C j) *
            (Real.exp (ε * (D.P3.card : ℝ)) * Real.exp (ε * (P.card : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hdeg_nn
          exact mul_le_mul_of_nonneg_left hexp hprod_nn
      _ = ((D.degPsi : ℝ) * (∏ j : Fin D.m, C j) * Real.exp (ε * (D.P3.card : ℝ))) *
            Real.exp (ε * (P.card : ℝ)) := by ring

/-- Proof of Proposition 2.5(1) (`prop:monodromy`):
Finite unramified lifting absorbs the fixed auxiliary prime set `P1` into the multiplicative
constant `C · exp (ε |P1|)`. -/
theorem prop2_5_non_hodge_generic_elimination_proved
    (D : SpecialSubvarietyLiftData)
    (ε : ℝ) (hε : 0 < ε)
    (h_sub : HasSubexpBound D.countMH ε) :
    HasSubexpBound D.countZ ε := by
  rcases h_sub with ⟨C, hC_pos, hC⟩
  refine ⟨C * Real.exp (ε * (D.P1.card : ℝ)), by positivity, ?_⟩
  intro P
  have h1 : (D.countZ P : ℝ) ≤ (D.countMH (P ∪ D.P1) : ℝ) := by
    exact_mod_cast D.h_lift P
  have h2 := hC (P ∪ D.P1)
  have hcard : ((P ∪ D.P1).card : ℝ) ≤ (P.card : ℝ) + (D.P1.card : ℝ) := by
    exact_mod_cast Finset.card_union_le P D.P1
  have hexp : Real.exp (ε * ((P ∪ D.P1).card : ℝ)) ≤
      Real.exp (ε * (D.P1.card : ℝ)) * Real.exp (ε * (P.card : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (D.countZ P : ℝ)
      ≤ (D.countMH (P ∪ D.P1) : ℝ) := h1
    _ ≤ C * Real.exp (ε * ((P ∪ D.P1).card : ℝ)) := h2
    _ ≤ C * (Real.exp (ε * (D.P1.card : ℝ)) * Real.exp (ε * (P.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (le_of_lt hC_pos)
    _ = C * Real.exp (ε * (D.P1.card : ℝ)) * Real.exp (ε * (P.card : ℝ)) := by ring

end SubexpShafarevich
