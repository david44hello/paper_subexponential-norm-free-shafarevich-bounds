-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 7.2: Stretched-Exponential Lower Bounds in Every Genus `g ≥ 1`

Formalization of Section 7.3 (Proposition 7.2, `prop:lower`, including the unnumbered
discriminant display in Section 7.3) of:
*Shafarevich Bounds for Curves, Abelian Varieties, and Shimura Varieties Are Subexponential
and Norm-Free*.

Proves the following deductions under the displayed hypotheses (standalone proofs for the first
five arithmetic, algebraic, and analytic lemmas; full lower-bound assembly over
`LowerBoundFamilyData` — explicitly using `F.h_fiber`, `F.h_good_red`, `F.h_jac_good`, and
`F.h_torelli` — plus `KonyaginSoundararajanProp` (`[KS07, Theorem 1]`)):
- `prop7_2_coprime_triple_reduction_proved`: `1/48` coprime-triple reduction to `S₀`-units `t ∈ (0, 1)`;
- `prop7_2_legendre_j_fiber_le_six_proved`: degree-6 Legendre `j`-invariant fiber bound;
- `prop7_2_hyperelliptic_discriminant_proved`: exact Vandermonde discriminant
  `‖disc(f_t)‖ = g^{2g} · ‖t‖^{g+1} · ‖1 - t‖^{2g}` for `f_t(x) = x (x^g - 1) (x^g - t)`;
- `prop7_2_mobius_unique_and_fiber_bound_proved`: Möbius uniqueness from `(0, ∞, 1)` and
  uniform `(2g+2)(2g+1)(2g)(2g-1)` fiber bound;
- `prop7_2_stretched_exponential_asymptotic_proved`: `exp ((s₀ + r_g)^β) ≤ exp (s₀^{β'}) / (48 D)`;
- `prop7_2_lower_bounds_all_genera_proved`: full Proposition 7.2 assembly for curves and PPAVs
  in every genus `g ≥ 1` from `KonyaginSoundararajanProp` (`[KS07, Theorem 1]`).
-/

@[expose] public section

namespace SubexpShafarevich

/-! ### Part 1: Coprime-Triple `1/48` Reduction -/

private def tripleOrdered (x : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  let a := x.1.natAbs
  let b := x.2.1.natAbs
  let c := x.2.2.natAbs
  if a + b = c then (a, b, c)
  else if b + c = a then (b, c, a)
  else (a, c, b)

private def tripleParam (x : ℤ × ℤ × ℤ) : ℚ :=
  let p := tripleOrdered x
  (p.1 : ℚ) / (p.2.2 : ℚ)

private lemma tripleOrdered_props {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hsum : a + b = c)
    (hcop : Nat.gcd a.natAbs b.natAbs = 1) :
    let p := tripleOrdered (a, b, c)
    0 < p.1 ∧ 0 < p.2.1 ∧ p.1 + p.2.1 = p.2.2 ∧
    Nat.gcd p.1 p.2.2 = 1 ∧
    p.1 * p.2.1 * p.2.2 = a.natAbs * b.natAbs * c.natAbs := by
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hc0 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hcases : a.natAbs + b.natAbs = c.natAbs ∨
      b.natAbs + c.natAbs = a.natAbs ∨
      a.natAbs + c.natAbs = b.natAbs := by
    omega
  dsimp only [tripleOrdered]
  split_ifs with h1 h2
  · refine ⟨ha0, hb0, h1, ?_, rfl⟩
    rw [← h1, Nat.add_comm, Nat.gcd_add_self_right]
    exact hcop
  · refine ⟨hb0, hc0, h2, ?_, by ring⟩
    rw [Nat.gcd_comm]
    exact hcop
  · have h3 : a.natAbs + c.natAbs = b.natAbs := by omega
    refine ⟨ha0, hc0, h3, hcop, by ring⟩

private lemma rat_num_den_of_coprime_div {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.gcd a c = 1) :
    let t : ℚ := (a : ℚ) / (c : ℚ)
    t.num.natAbs = a ∧ t.den = c := by
  intro t
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hc)
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hnum_eq : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have ht_eq : (t.num.natAbs : ℚ) / (t.den : ℚ) = (a : ℚ) / (c : ℚ) := by
    have h1 : (t.num : ℚ) / (t.den : ℚ) = t := Rat.num_div_den t
    have h2 : (t.num.natAbs : ℚ) = (t.num : ℚ) := by
      rw [← Int.cast_natCast, hnum_eq]
    rw [h2, h1]
  have hden_pos : 0 < t.den := t.pos
  have hcross_q : (t.num.natAbs : ℚ) * (c : ℚ) = (a : ℚ) * (t.den : ℚ) := by
    have hden_ne : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    exact (div_eq_div_iff hden_ne hc_ne).mp ht_eq
  have hcross : t.num.natAbs * c = a * t.den := by exact_mod_cast hcross_q
  have hcop_t : Nat.Coprime t.num.natAbs t.den := t.reduced
  have hcop_ac : Nat.Coprime a c := hcop
  have hdvd1 : t.num.natAbs ∣ a := by
    have : t.num.natAbs ∣ a * t.den := ⟨c, hcross.symm⟩
    exact hcop_t.dvd_of_dvd_mul_right this
  have hdvd2 : a ∣ t.num.natAbs := by
    have : a ∣ t.num.natAbs * c := ⟨t.den, hcross⟩
    exact hcop_ac.dvd_of_dvd_mul_right this
  have hnum_nat : t.num.natAbs = a := Nat.dvd_antisymm hdvd1 hdvd2
  have hden_nat : t.den = c := by
    rw [hnum_nat] at hcross
    exact (Nat.mul_left_cancel ha hcross).symm
  exact ⟨hnum_nat, hden_nat⟩

/-- **Proposition 7.2 (`prop:lower`) Step 1 — Coprime-Triple `1/48` Reduction (standalone)**:
Sorting absolute values of nonzero coprime integer triples `a + b = c` supported on `S₀`
produces at least `|T| / 48` distinct `S₀`-unit parameters `t = a'/c' ∈ (0, 1)`. -/
theorem prop7_2_coprime_triple_reduction_proved
    (S₀ : Finset ℕ) (_hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ x ∈ T, x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧
      x.1 + x.2.1 = x.2.2 ∧
      Nat.gcd x.1.natAbs x.2.1.natAbs = 1 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ x.1.natAbs * x.2.1.natAbs * x.2.2.natAbs → p ∈ S₀)) :
    ∃ U : Finset ℚ,
      (T.card : ℝ) / 48 ≤ (U.card : ℝ) ∧
      ∀ t ∈ U, 0 < t ∧ t < 1 ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ t.num.natAbs * (t.den - t.num.natAbs) * t.den → p ∈ S₀ := by
  let U : Finset ℚ := T.image tripleParam
  refine ⟨U, ?_, ?_⟩
  · have hcard_le : T.card ≤ U.card * 48 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := tripleParam) (s := T) (t := U)
        (fun x hx => Finset.mem_image_of_mem tripleParam hx)
      rw [hfib]
      calc ∑ t ∈ U, (T.filter (fun x => tripleParam x = t)).card
          ≤ ∑ _t ∈ U, 48 := by
            refine Finset.sum_le_sum ?_
            intro t _ht
            let a' : ℕ := t.num.natAbs
            let c' : ℕ := t.den
            let b' : ℕ := c' - a'
            let perms : Finset (ℕ × ℕ × ℕ) := {(a', b', c'), (c', a', b'), (a', c', b')}
            let signs : Finset ℤ := {1, -1}
            let cand : Finset (ℤ × ℤ × ℤ) :=
              (perms ×ˢ (signs ×ˢ (signs ×ˢ signs))).image
                (fun q => (q.2.1 * (q.1.1 : ℤ), q.2.2.1 * (q.1.2.1 : ℤ), q.2.2.2 * (q.1.2.2 : ℤ)))
            have hsub : T.filter (fun x => tripleParam x = t) ⊆ cand := by
              intro x hx
              rcases x with ⟨a, b, c⟩
              rcases Finset.mem_filter.mp hx with ⟨hxT, hxt⟩
              rcases hT (a, b, c) hxT with ⟨ha, hb, hc, hsum, hcop, _⟩
              dsimp only at ha hb hc hsum hcop
              rcases tripleOrdered_props ha hb hc hsum hcop with ⟨hp1, hp2, hpsum, hpcop, _⟩
              have hc'_pos : 0 < (tripleOrdered (a, b, c)).2.2 := by omega
              have hnd := rat_num_den_of_coprime_div hp1 hc'_pos hpcop
              have htp_eq : (tripleOrdered (a, b, c)).1 = a' ∧ (tripleOrdered (a, b, c)).2.2 = c' := by
                have h1 : ((tripleOrdered (a, b, c)).1 : ℚ) / ((tripleOrdered (a, b, c)).2.2 : ℚ) = t := hxt
                dsimp only [a', c']
                rw [← h1]
                exact ⟨hnd.1.symm, hnd.2.symm⟩
              have hb'_eq : (tripleOrdered (a, b, c)).2.1 = b' := by
                dsimp only [b']; omega
              have hperm : (a.natAbs, b.natAbs, c.natAbs) ∈ perms := by
                dsimp only [perms, tripleOrdered] at htp_eq hb'_eq ⊢
                split_ifs at htp_eq hb'_eq with h1 h2
                · dsimp only at htp_eq hb'_eq; rw [htp_eq.1, hb'_eq, htp_eq.2]; simp
                · dsimp only at htp_eq hb'_eq; rw [htp_eq.2, htp_eq.1, hb'_eq]; simp
                · dsimp only at htp_eq hb'_eq; rw [htp_eq.1, htp_eq.2, hb'_eq]; simp
              have hsign : ∀ z : ℤ, ∃ s ∈ signs, s * (z.natAbs : ℤ) = z := by
                intro z
                rcases Int.natAbs_eq z with h | h
                · exact ⟨1, by simp [signs], by omega⟩
                · exact ⟨-1, by simp [signs], by omega⟩
              rcases hsign a with ⟨s1, hs1, h1eq⟩
              rcases hsign b with ⟨s2, hs2, h2eq⟩
              rcases hsign c with ⟨s3, hs3, h3eq⟩
              refine Finset.mem_image.mpr ⟨((a.natAbs, b.natAbs, c.natAbs), (s1, (s2, s3))), ?_, ?_⟩
              · exact Finset.mem_product.mpr ⟨hperm, Finset.mem_product.mpr ⟨hs1, Finset.mem_product.mpr ⟨hs2, hs3⟩⟩⟩
              · ext <;> assumption
            have hcand_card : cand.card ≤ 48 := by
              calc cand.card
                  ≤ (perms ×ˢ (signs ×ˢ (signs ×ˢ signs))).card := Finset.card_image_le
                _ = perms.card * (signs.card * (signs.card * signs.card)) := by
                    simp only [Finset.card_product]
                _ ≤ 3 * (2 * (2 * 2)) := by
                    have hp3 : perms.card ≤ 3 := by
                      dsimp only [perms]
                      exact le_trans (Finset.card_insert_le _ _)
                        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
                    have hs2 : signs.card ≤ 2 := by
                      dsimp only [signs]
                      exact le_trans (Finset.card_insert_le _ _) (by simp)
                    gcongr
                _ ≤ 48 := by norm_num
            exact le_trans (Finset.card_le_card hsub) hcand_card
        _ = U.card * 48 := by simp
    have hcard_r : (T.card : ℝ) ≤ (U.card : ℝ) * 48 := by exact_mod_cast hcard_le
    linarith
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨a, b, c⟩, hxT, rfl⟩
    rcases hT (a, b, c) hxT with ⟨ha, hb, hc, hsum, hcop, hsupp⟩
    dsimp only at ha hb hc hsum hcop hsupp
    rcases tripleOrdered_props ha hb hc hsum hcop with ⟨hp1, hp2, hpsum, hpcop, hpprod⟩
    have hc_pos : 0 < (tripleOrdered (a, b, c)).2.2 := by omega
    have hlt : (tripleOrdered (a, b, c)).1 < (tripleOrdered (a, b, c)).2.2 := by omega
    have hnd := rat_num_den_of_coprime_div hp1 hc_pos hpcop
    refine ⟨?_, ?_, ?_⟩
    · exact div_pos (Nat.cast_pos.mpr hp1) (Nat.cast_pos.mpr hc_pos)
    · exact (div_lt_one (Nat.cast_pos.mpr hc_pos)).mpr (Nat.cast_lt.mpr hlt)
    · intro p hp_prime hdvd
      have hsub : (tripleParam (a, b, c)).den - (tripleParam (a, b, c)).num.natAbs =
          (tripleOrdered (a, b, c)).2.1 := by
        dsimp only [tripleParam]
        rw [hnd.1, hnd.2]
        omega
      have hprod : (tripleParam (a, b, c)).num.natAbs *
          ((tripleParam (a, b, c)).den - (tripleParam (a, b, c)).num.natAbs) *
          (tripleParam (a, b, c)).den = a.natAbs * b.natAbs * c.natAbs := by
        rw [hsub]
        dsimp only [tripleParam]
        rw [hnd.1, hnd.2]
        exact hpprod
      rw [hprod] at hdvd
      exact hsupp p hp_prime hdvd

/-! ### Part 2: Degree-6 Legendre `j`-Fiber Bound -/

/-- **Proposition 7.2 (`prop:lower`) `g = 1` Fiber Bound (standalone)**:
For any `j₀ ∈ ℚ`, at most `6` parameters `t ∈ ℚ \ {0, 1}` satisfy `legendreJ t = j₀`. -/
theorem prop7_2_legendre_j_fiber_le_six_proved
    (j₀ : ℚ) (F : Finset ℚ)
    (hF : ∀ t ∈ F, t ≠ 0 ∧ t ≠ 1 ∧ legendreJ t = j₀) :
    F.card ≤ 6 := by
  let P : Polynomial ℚ :=
    Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
      Polynomial.C j₀ * (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2)
  have hdeg_le : P.natDegree ≤ 6 := by
    dsimp only [P]
    compute_degree!
  have hcoeff6 : P.coeff 6 = 256 := by
    have hP_exp : P =
        Polynomial.C 256 * Polynomial.X ^ 6 -
        Polynomial.C 768 * Polynomial.X ^ 5 +
        Polynomial.C (1536 - j₀) * Polynomial.X ^ 4 -
        Polynomial.C (1792 - 2 * j₀) * Polynomial.X ^ 3 +
        Polynomial.C (1536 - j₀) * Polynomial.X ^ 2 -
        Polynomial.C 768 * Polynomial.X +
        Polynomial.C 256 := by
      dsimp only [P]
      simp only [map_sub, map_mul, map_ofNat]
      ring
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff6
    norm_num at hcoeff6
  have hsub : F ⊆ P.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    rcases hF t ht with ⟨ht0, ht1, hj⟩
    unfold legendreJ at hj
    have hden : t ^ 2 * (1 - t) ^ 2 ≠ 0 := by
      have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      positivity
    have hmul : 256 * (t ^ 2 - t + 1) ^ 3 = j₀ * (t ^ 2 * (1 - t) ^ 2) :=
      (div_eq_iff hden).mp hj
    dsimp only [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    linarith
  calc F.card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 6 := hdeg_le

/-! ### Part 3: Exact Hyperelliptic Discriminant (Section 7.3) -/

private lemma prod_X_sub_roots_pow_eq (g : ℕ) (hg : 1 ≤ g) (α ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ g) :
    (∏ k : Fin g, (Polynomial.X - Polynomial.C (α * ζ ^ k.1))) =
      Polynomial.X ^ g - Polynomial.C (α ^ g) := by
  by_cases hα : α = 0
  · subst hα
    have h0g : (0 : ℂ) ^ g = 0 := zero_pow (by omega)
    simp [h0g]
  · set Q : Polynomial ℂ := Polynomial.X ^ g - Polynomial.C (α ^ g)
    have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C (α ^ g) (by omega)
    have hQ_deg : Q.natDegree = g := Polynomial.natDegree_X_pow_sub_C
    let f : Fin g → ℂ := fun k => α * ζ ^ k.1
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hpow : ζ ^ i.1 = ζ ^ j.1 := mul_left_cancel₀ hα hij
      have hlt_i : i.1 ∈ (Finset.range g : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr i.2)
      have hlt_j : j.1 ∈ (Finset.range g : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)
      have heq : i.1 = j.1 := hζ.injOn_pow hlt_i hlt_j hpow
      exact Fin.ext heq
    let S : Finset ℂ := Finset.univ.image f
    have hS_card : S.card = g := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hS_roots : ∀ r ∈ S, Q.IsRoot r := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      dsimp only [Q, f, Polynomial.IsRoot]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [mul_pow, ← pow_mul, mul_comm k.1 g, pow_mul, hζ.pow_eq_one, one_pow, mul_one, sub_self]
    have hsub_ms : S.val ≤ Q.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro r hr
      rw [Polynomial.mem_roots hQ_monic.ne_zero]
      exact hS_roots r (Finset.mem_def.mpr hr)
    have hle_card : Q.roots.card ≤ S.val.card := by
      calc Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        _ = g := hQ_deg
        _ = S.val.card := hS_card.symm
    have hroots_eq : Q.roots = S.val :=
      (Multiset.eq_of_le_of_card_le hsub_ms hle_card).symm
    have hQ_prod : (Q.roots.map fun a => Polynomial.X - Polynomial.C a).prod = Q := by
      refine Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ_monic ?_
      rw [hroots_eq, hQ_deg]
      exact hS_card
    rw [← hQ_prod, hroots_eq]
    change ∏ k ∈ (Finset.univ : Finset (Fin g)), (Polynomial.X - Polynomial.C (f k)) =
      ∏ a ∈ Finset.univ.image f, (Polynomial.X - Polynomial.C a)
    exact (Finset.prod_image (f := fun a : ℂ => Polynomial.X - Polynomial.C a)
      (fun i _ j _ h => hf_inj h)).symm

private lemma hyperelliptic_poly_eq (g : ℕ) (hg : 1 ≤ g) (t α ζ : ℂ)
    (hα : α ^ g = t) (hζ : IsPrimitiveRoot ζ g) :
    (∏ k : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (hyperellipticRoots g α ζ k))) =
      Polynomial.X * (Polynomial.X ^ g - 1) * (Polynomial.X ^ g - Polynomial.C t) := by
  let P : Fin (2 * g + 1) → Polynomial ℂ :=
    fun k => Polynomial.X - Polynomial.C (hyperellipticRoots g α ζ k)
  let s0 : Finset (Fin (2 * g + 1)) := {⟨0, by omega⟩}
  let s1 : Finset (Fin (2 * g + 1)) :=
    Finset.univ.image (fun k : Fin g => (⟨k.1 + 1, by omega⟩ : Fin (2 * g + 1)))
  let s2 : Finset (Fin (2 * g + 1)) :=
    Finset.univ.image (fun k : Fin g => (⟨k.1 + g + 1, by omega⟩ : Fin (2 * g + 1)))
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Finset.mem_singleton] at hx0
    rcases Finset.mem_image.mp hx1 with ⟨k, _, hk⟩
    have := congrArg Fin.val (hx0.symm.trans hk.symm)
    dsimp only at this; omega
  have hdisj02 : Disjoint s0 s2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    rw [Finset.mem_singleton] at hx0
    rcases Finset.mem_image.mp hx2 with ⟨k, _, hk⟩
    have := congrArg Fin.val (hx0.symm.trans hk.symm)
    dsimp only at this; omega
  have hdisj12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, _, hk1⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, _, hk2⟩
    have := congrArg Fin.val (hk1.trans hk2.symm)
    dsimp only at this; omega
  have huniv : (Finset.univ : Finset (Fin (2 * g + 1))) = s0 ∪ s1 ∪ s2 := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases h0 : x.1 = 0
    · left; left; rw [Finset.mem_singleton]; exact Fin.ext h0
    · by_cases h1 : x.1 ≤ g
      · left; right
        exact Finset.mem_image.mpr ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨x.1 - g - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  change ∏ k ∈ (Finset.univ : Finset (Fin (2 * g + 1))), P k = _
  rw [huniv, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
    Finset.prod_union hdisj01]
  have hp0 : ∏ k ∈ s0, P k = Polynomial.X := by
    simp [s0, P, hyperellipticRoots]
  have hp1 : ∏ k ∈ s1, P k = Polynomial.X ^ g - 1 := by
    rw [Finset.prod_image]
    · have h1 := prod_X_sub_roots_pow_eq g hg 1 ζ hζ
      simp only [one_mul, one_pow, map_one] at h1
      rw [← h1]
      refine Finset.prod_congr rfl ?_
      intro k _
      dsimp only [P, hyperellipticRoots]
      have hne : k.1 + 1 ≠ 0 := by omega
      have hle : k.1 + 1 ≤ g := by omega
      simp only [hne, ↓reduceIte, hle, Nat.add_sub_cancel]
    · intro i _ j _ hij
      exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  have hp2 : ∏ k ∈ s2, P k = Polynomial.X ^ g - Polynomial.C t := by
    rw [Finset.prod_image]
    · rw [← hα, ← prod_X_sub_roots_pow_eq g hg α ζ hζ]
      refine Finset.prod_congr rfl ?_
      intro k _
      dsimp only [P, hyperellipticRoots]
      have hne : k.1 + g + 1 ≠ 0 := by omega
      have hnotle : ¬ (k.1 + g + 1 ≤ g) := by omega
      have hsub : k.1 + g + 1 - g - 1 = k.1 := by omega
      simp only [hne, ↓reduceIte, hnotle, hsub]
    · intro i _ j _ hij
      exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  rw [hp0, hp1, hp2]

private lemma eval_derivative_prod_X_sub_C {n : ℕ} (r : Fin n → ℂ) (i : Fin n) :
    (Polynomial.derivative (∏ k : Fin n, (Polynomial.X - Polynomial.C (r k)))).eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have hfac : (∏ k : Fin n, (Polynomial.X - Polynomial.C (r k))) =
      (Polynomial.X - Polynomial.C (r i)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) :=
    (Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (r k))
      (Finset.mem_univ i)).symm
  rw [hfac, Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]

private lemma norm_prod_lt_sq_eq_prod_erase {n : ℕ} (r : Fin n → ℂ) :
    ‖∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (r i - r j) ^ 2‖ =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
  rw [norm_prod]
  simp only [norm_prod, norm_pow]
  have hsq : ∀ i : Fin n,
      ∏ j ∈ Finset.univ.filter (i < ·), ‖r i - r j‖ ^ 2 =
        (∏ j ∈ Finset.univ.filter (i < ·), ‖r i - r j‖) ^ 2 := fun i =>
    Finset.prod_pow _ _ _
  simp_rw [hsq]
  rw [Finset.prod_pow, sq]
  have hsplit : ∀ i : Fin n,
      ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ =
        (∏ j ∈ Finset.univ.filter (i < ·), ‖r i - r j‖) *
        (∏ j ∈ Finset.univ.filter (· < i), ‖r i - r j‖) := by
    intro i
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    rw [hunion, Finset.prod_union hdisj]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact norm_sub_rev _ _
  · rfl

/-- **Proposition 7.2 (`prop:lower`, Section 7.3 discriminant display) — Exact Hyperelliptic Discriminant**:
For every `g ≥ 1`, `t, α, ζ ∈ ℂ` with `α^g = t` and `IsPrimitiveRoot ζ g`, the squared
Vandermonde discriminant product of the `2g + 1` roots of `x (x^g - 1) (x^g - t)` satisfies
`‖disc(f_t)‖ = g^{2g} · ‖t‖^{g+1} · ‖1 - t‖^{2g}`. -/
theorem prop7_2_hyperelliptic_discriminant_proved
    (g : ℕ) (hg : 1 ≤ g) (t α ζ : ℂ) (hα : α ^ g = t) (hζ : IsPrimitiveRoot ζ g) :
    ‖∏ i : Fin (2 * g + 1), ∏ j ∈ Finset.univ.filter (i < ·),
        (hyperellipticRoots g α ζ i - hyperellipticRoots g α ζ j) ^ 2‖ =
      (g : ℝ) ^ (2 * g) * ‖t‖ ^ (g + 1) * ‖1 - t‖ ^ (2 * g) := by
  let r := hyperellipticRoots g α ζ
  rw [norm_prod_lt_sq_eq_prod_erase r]
  let f : Polynomial ℂ := ∏ k : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (r k))
  have hf_eq : f = Polynomial.X * (Polynomial.X ^ g - 1) * (Polynomial.X ^ g - Polynomial.C t) :=
    hyperelliptic_poly_eq g hg t α ζ hα hζ
  have hnorm_deriv : ∀ i : Fin (2 * g + 1),
      ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ = ‖f.derivative.eval (r i)‖ := by
    intro i
    rw [← norm_prod, ← eval_derivative_prod_X_sub_C r i]
  simp_rw [hnorm_deriv]
  have hf_deriv : f.derivative =
      (Polynomial.X ^ g - 1) * (Polynomial.X ^ g - Polynomial.C t) +
      Polynomial.X * ((Polynomial.C (g : ℂ) * Polynomial.X ^ (g - 1)) * (Polynomial.X ^ g - Polynomial.C t) +
        (Polynomial.X ^ g - 1) * (Polynomial.C (g : ℂ) * Polynomial.X ^ (g - 1))) := by
    rw [hf_eq]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.derivative_C,
      sub_zero, one_mul]
    ring
  let s0 : Finset (Fin (2 * g + 1)) := {⟨0, by omega⟩}
  let s1 : Finset (Fin (2 * g + 1)) :=
    Finset.univ.image (fun k : Fin g => (⟨k.1 + 1, by omega⟩ : Fin (2 * g + 1)))
  let s2 : Finset (Fin (2 * g + 1)) :=
    Finset.univ.image (fun k : Fin g => (⟨k.1 + g + 1, by omega⟩ : Fin (2 * g + 1)))
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rw [Finset.mem_singleton] at hx0; rcases Finset.mem_image.mp hx1 with ⟨k, _, hk⟩
    have := congrArg Fin.val (hx0.symm.trans hk.symm); dsimp at this; omega
  have hdisj02 : Disjoint s0 s2 := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    rw [Finset.mem_singleton] at hx0; rcases Finset.mem_image.mp hx2 with ⟨k, _, hk⟩
    have := congrArg Fin.val (hx0.symm.trans hk.symm); dsimp at this; omega
  have hdisj12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, _, hk1⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, _, hk2⟩
    have := congrArg Fin.val (hk1.trans hk2.symm); dsimp at this; omega
  have huniv : (Finset.univ : Finset (Fin (2 * g + 1))) = s0 ∪ s1 ∪ s2 := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases h0 : x.1 = 0
    · left; left; rw [Finset.mem_singleton]; exact Fin.ext h0
    · by_cases h1 : x.1 ≤ g
      · left; right
        exact Finset.mem_image.mpr ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · right
        exact Finset.mem_image.mpr ⟨⟨x.1 - g - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [huniv, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
    Finset.prod_union hdisj01]
  have hp0 : ∏ i ∈ s0, ‖f.derivative.eval (r i)‖ = ‖t‖ := by
    rw [Finset.prod_singleton, hf_deriv]
    have hr0 : r ⟨0, by omega⟩ = 0 := by simp [r, hyperellipticRoots]
    rw [hr0]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, zero_mul, add_zero]
    rw [zero_pow (by omega : g ≠ 0)]
    simp
  have hp1 : ∏ i ∈ s1, ‖f.derivative.eval (r i)‖ = ((g : ℝ) * ‖1 - t‖) ^ g := by
    rw [Finset.prod_image]
    · have hterm : ∀ k : Fin g, ‖f.derivative.eval (r ⟨k.1 + 1, by omega⟩)‖ = (g : ℝ) * ‖1 - t‖ := by
        intro k
        have hrk : r ⟨k.1 + 1, by omega⟩ = ζ ^ k.1 := by
          dsimp only [r, hyperellipticRoots]
          have hne : k.1 + 1 ≠ 0 := by omega
          have hle : k.1 + 1 ≤ g := by omega
          simp only [hne, ↓reduceIte, hle, Nat.add_sub_cancel]
        rw [hrk, hf_deriv]
        have hzk : (ζ ^ k.1) ^ g = 1 := by
          rw [← pow_mul, mul_comm k.1 g, pow_mul, hζ.pow_eq_one, one_pow]
        have hzk_mul : ζ ^ k.1 * (ζ ^ k.1) ^ (g - 1) = 1 := by
          rw [← pow_succ', Nat.sub_add_cancel hg, hzk]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
          hzk, sub_self, zero_mul, zero_add, add_zero]
        have heval : ζ ^ k.1 * ((g : ℂ) * (ζ ^ k.1) ^ (g - 1) * (1 - t)) = (g : ℂ) * (1 - t) := by
          calc ζ ^ k.1 * ((g : ℂ) * (ζ ^ k.1) ^ (g - 1) * (1 - t))
              = (g : ℂ) * (ζ ^ k.1 * (ζ ^ k.1) ^ (g - 1)) * (1 - t) := by ring
            _ = (g : ℂ) * (1 - t) := by rw [hzk_mul, mul_one]
        rw [heval, norm_mul, Complex.norm_natCast]
      simp_rw [hterm]
      simp
    · intro i _ j _ hij; exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  have hp2 : ∏ i ∈ s2, ‖f.derivative.eval (r i)‖ = ((g : ℝ) * ‖t‖ * ‖1 - t‖) ^ g := by
    rw [Finset.prod_image]
    · have hterm : ∀ k : Fin g,
          ‖f.derivative.eval (r ⟨k.1 + g + 1, by omega⟩)‖ = (g : ℝ) * ‖t‖ * ‖1 - t‖ := by
        intro k
        have hrk : r ⟨k.1 + g + 1, by omega⟩ = α * ζ ^ k.1 := by
          dsimp only [r, hyperellipticRoots]
          have hne : k.1 + g + 1 ≠ 0 := by omega
          have hnotle : ¬ (k.1 + g + 1 ≤ g) := by omega
          have hsub : k.1 + g + 1 - g - 1 = k.1 := by omega
          simp only [hne, ↓reduceIte, hnotle, hsub]
        rw [hrk, hf_deriv]
        have hzk : (α * ζ ^ k.1) ^ g = t := by
          rw [mul_pow, hα, ← pow_mul, mul_comm k.1 g, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
        have hzk_mul : (α * ζ ^ k.1) * (α * ζ ^ k.1) ^ (g - 1) = t := by
          rw [← pow_succ', Nat.sub_add_cancel hg, hzk]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
          hzk, sub_self, mul_zero, zero_add]
        have heval : (α * ζ ^ k.1) * ((t - 1) * ((g : ℂ) * (α * ζ ^ k.1) ^ (g - 1))) =
            (g : ℂ) * t * (t - 1) := by
          calc (α * ζ ^ k.1) * ((t - 1) * ((g : ℂ) * (α * ζ ^ k.1) ^ (g - 1)))
              = (g : ℂ) * ((α * ζ ^ k.1) * (α * ζ ^ k.1) ^ (g - 1)) * (t - 1) := by ring
            _ = (g : ℂ) * t * (t - 1) := by rw [hzk_mul]
        rw [heval, norm_mul, norm_mul, Complex.norm_natCast, norm_sub_rev]
      simp_rw [hterm]
      simp
    · intro i _ j _ hij; exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  rw [hp0, hp1, hp2]
  rw [mul_pow, mul_pow, mul_pow, pow_succ', two_mul, pow_add, pow_add]
  ring

/-! ### Part 4: Möbius Uniqueness & `(2g+2)(2g+1)(2g)(2g-1)` Fiber Bound -/

private def Mobius.mul {K : Type*} [Field K] (γ₁ γ₂ : Mobius K) : Mobius K where
  a := γ₁.a * γ₂.a + γ₁.b * γ₂.c
  b := γ₁.a * γ₂.b + γ₁.b * γ₂.d
  c := γ₁.c * γ₂.a + γ₁.d * γ₂.c
  d := γ₁.c * γ₂.b + γ₁.d * γ₂.d
  det_ne := by
    have hdet : (γ₁.a * γ₂.a + γ₁.b * γ₂.c) * (γ₁.c * γ₂.b + γ₁.d * γ₂.d) -
        (γ₁.a * γ₂.b + γ₁.b * γ₂.d) * (γ₁.c * γ₂.a + γ₁.d * γ₂.c) =
        (γ₁.a * γ₁.d - γ₁.b * γ₁.c) * (γ₂.a * γ₂.d - γ₂.b * γ₂.c) := by ring
    rw [hdet]
    exact mul_ne_zero γ₁.det_ne γ₂.det_ne

private def Mobius.inv {K : Type*} [Field K] (γ : Mobius K) : Mobius K where
  a := γ.d
  b := -γ.b
  c := -γ.c
  d := γ.a
  det_ne := by
    have hdet : γ.d * γ.a - -γ.b * -γ.c = γ.a * γ.d - γ.b * γ.c := by ring
    rw [hdet]
    exact γ.det_ne

private lemma Mobius.eval_mul {K : Type*} [Field K] [DecidableEq K]
    (γ₁ γ₂ : Mobius K) (z : Option K) :
    (γ₁.mul γ₂).eval z = γ₁.eval (γ₂.eval z) := by
  cases z with
  | none =>
    simp only [Mobius.eval, Mobius.mul]
    by_cases h2c : γ₂.c = 0
    · simp only [h2c, ↓reduceIte, mul_zero, add_zero]
      have h2a : γ₂.a ≠ 0 := by
        intro h; apply γ₂.det_ne; simp [h, h2c]
      by_cases h1c : γ₁.c = 0
      · simp [h1c]
      · have hprod : γ₁.c * γ₂.a ≠ 0 := mul_ne_zero h1c h2a
        simp only [h1c, hprod, ↓reduceIte, Option.some.injEq]
        field_simp [h1c, h2a]
    · simp only [h2c, ↓reduceIte]
      have hden_eq : γ₁.c * (γ₂.a / γ₂.c) + γ₁.d = (γ₁.c * γ₂.a + γ₁.d * γ₂.c) / γ₂.c := by
        field_simp [h2c]
      by_cases hsum : γ₁.c * γ₂.a + γ₁.d * γ₂.c = 0
      · have hden0 : γ₁.c * (γ₂.a / γ₂.c) + γ₁.d = 0 := by rw [hden_eq, hsum, zero_div]
        simp [hsum, hden0]
      · have hdenne : γ₁.c * (γ₂.a / γ₂.c) + γ₁.d ≠ 0 := by
          rw [hden_eq]; exact div_ne_zero hsum h2c
        simp only [hsum, hdenne, ↓reduceIte, Option.some.injEq]
        field_simp [h2c, hsum]
  | some w =>
    simp only [Mobius.eval, Mobius.mul]
    by_cases h2 : γ₂.c * w + γ₂.d = 0
    · simp only [h2, ↓reduceIte]
      have hnum_ne : γ₂.a * w + γ₂.b ≠ 0 := by
        intro hnum
        apply γ₂.det_ne
        have h1 : γ₂.d * (γ₂.a * w + γ₂.b) - γ₂.b * (γ₂.c * w + γ₂.d) =
            (γ₂.a * γ₂.d - γ₂.b * γ₂.c) * w := by ring
        have h2' : γ₂.a * (γ₂.c * w + γ₂.d) - γ₂.c * (γ₂.a * w + γ₂.b) =
            γ₂.a * γ₂.d - γ₂.b * γ₂.c := by ring
        rw [← h2', h2, hnum]; ring
      have hden_eq : (γ₁.c * γ₂.a + γ₁.d * γ₂.c) * w + (γ₁.c * γ₂.b + γ₁.d * γ₂.d) =
          γ₁.c * (γ₂.a * w + γ₂.b) := by
        linear_combination γ₁.d * h2
      have hnum_eq : (γ₁.a * γ₂.a + γ₁.b * γ₂.c) * w + (γ₁.a * γ₂.b + γ₁.b * γ₂.d) =
          γ₁.a * (γ₂.a * w + γ₂.b) := by
        linear_combination γ₁.b * h2
      simp only [hden_eq, hnum_eq]
      by_cases h1c : γ₁.c = 0
      · simp [h1c]
      · have hprod : γ₁.c * (γ₂.a * w + γ₂.b) ≠ 0 := mul_ne_zero h1c hnum_ne
        simp only [h1c, hprod, ↓reduceIte, Option.some.injEq]
        field_simp [h1c, hnum_ne]
    · simp only [h2, ↓reduceIte]
      have hden_eq : γ₁.c * ((γ₂.a * w + γ₂.b) / (γ₂.c * w + γ₂.d)) + γ₁.d =
          ((γ₁.c * γ₂.a + γ₁.d * γ₂.c) * w + (γ₁.c * γ₂.b + γ₁.d * γ₂.d)) / (γ₂.c * w + γ₂.d) := by
        rw [← mul_div_assoc, div_add' _ _ _ h2]
        congr 1; ring
      by_cases hsum : (γ₁.c * γ₂.a + γ₁.d * γ₂.c) * w + (γ₁.c * γ₂.b + γ₁.d * γ₂.d) = 0
      · have hden0 : γ₁.c * ((γ₂.a * w + γ₂.b) / (γ₂.c * w + γ₂.d)) + γ₁.d = 0 := by
          rw [hden_eq, hsum, zero_div]
        simp [hsum, hden0]
      · have hdenne : γ₁.c * ((γ₂.a * w + γ₂.b) / (γ₂.c * w + γ₂.d)) + γ₁.d ≠ 0 := by
          rw [hden_eq]; exact div_ne_zero hsum h2
        simp only [hsum, hdenne, ↓reduceIte, Option.some.injEq]
        rw [hden_eq]
        have hnum_eq : γ₁.a * ((γ₂.a * w + γ₂.b) / (γ₂.c * w + γ₂.d)) + γ₁.b =
            ((γ₁.a * γ₂.a + γ₁.b * γ₂.c) * w + (γ₁.a * γ₂.b + γ₁.b * γ₂.d)) / (γ₂.c * w + γ₂.d) := by
          rw [← mul_div_assoc, div_add' _ _ _ h2]
          congr 1; ring
        rw [hnum_eq, div_div_div_cancel_right₀ h2]

private lemma Mobius.eval_inv_mul_self {K : Type*} [Field K] [DecidableEq K]
    (γ : Mobius K) (z : Option K) :
    (γ.inv.mul γ).eval z = z := by
  have hdet : γ.a * γ.d - γ.b * γ.c ≠ 0 := γ.det_ne
  cases z with
  | none =>
    simp only [Mobius.eval, Mobius.mul, Mobius.inv]
    have hc0 : -γ.c * γ.a + γ.a * γ.c = 0 := by ring
    simp only [hc0, ↓reduceIte]
  | some w =>
    simp only [Mobius.eval, Mobius.mul, Mobius.inv]
    have hc0 : (-γ.c * γ.a + γ.a * γ.c) * w + (-γ.c * γ.b + γ.a * γ.d) =
        γ.a * γ.d - γ.b * γ.c := by ring
    have ha0 : (γ.d * γ.a + -γ.b * γ.c) * w + (γ.d * γ.b + -γ.b * γ.d) =
        (γ.a * γ.d - γ.b * γ.c) * w := by ring
    simp only [hc0, ha0, hdet, ↓reduceIte, Option.some.injEq]
    exact mul_div_cancel_left₀ w hdet

private lemma Mobius.eval_inv_eval {K : Type*} [Field K] [DecidableEq K]
    (γ : Mobius K) (z : Option K) :
    γ.inv.eval (γ.eval z) = z := by
  rw [← Mobius.eval_mul, Mobius.eval_inv_mul_self]

private lemma Mobius.eval_injective {K : Type*} [Field K] [DecidableEq K]
    (γ : Mobius K) : Function.Injective γ.eval := by
  intro x y hxy
  have := congrArg γ.inv.eval hxy
  rwa [Mobius.eval_inv_eval, Mobius.eval_inv_eval] at this

private lemma Mobius.eval_eq_id_of_fix_three {K : Type*} [Field K] [DecidableEq K]
    (γ : Mobius K)
    (h0 : γ.eval (some 0) = some 0)
    (hinf : γ.eval none = none)
    (h1 : γ.eval (some 1) = some 1) :
    ∀ z : Option K, γ.eval z = z := by
  have hc : γ.c = 0 := by
    by_contra hne
    simp [Mobius.eval, hne] at hinf
  have hd_ne : γ.d ≠ 0 := by
    have := γ.det_ne; simp [hc] at this; exact this.2
  have hb : γ.b = 0 := by
    simp [Mobius.eval, hc, hd_ne] at h0
    exact h0
  have ha : γ.a = γ.d := by
    simp [Mobius.eval, hc, hb, hd_ne] at h1
    exact (div_eq_one_iff_eq hd_ne).mp h1
  intro z
  cases z with
  | none => simp [Mobius.eval, hc]
  | some w =>
    simp only [Mobius.eval, hc, hb, ha, zero_mul, zero_add, add_zero, hd_ne, ↓reduceIte,
      Option.some.injEq]
    field_simp [hd_ne]

/-- **Proposition 7.2 (`prop:lower`) `g ≥ 2` Möbius Uniqueness & Fiber Bound (standalone)**:
(1) A Möbius transformation `γ ∈ PGL_2(K)` is uniquely determined by `(γ(0), γ(∞), γ(1))`.
(2) Fixing a `(2g+2)`-element branch locus `B'`, at most `(2g+2)(2g+1)(2g)(2g-1)` parameters
`t ≠ 0, 1` carry a Möbius map sending `{0, ∞, 1, t^{1/g}}` into `B'`. -/
theorem prop7_2_mobius_unique_and_fiber_bound_proved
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
        T.card ≤ (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1)) := by
  have huniq : ∀ γ₁ γ₂ : Mobius K,
      γ₁.eval (some 0) = γ₂.eval (some 0) →
      γ₁.eval none = γ₂.eval none →
      γ₁.eval (some 1) = γ₂.eval (some 1) →
      ∀ z : Option K, γ₁.eval z = γ₂.eval z := by
    intro γ₁ γ₂ h0 hinf h1 z
    let γ := γ₂.inv.mul γ₁
    have hfix : ∀ w : Option K, γ.eval w = w := by
      refine Mobius.eval_eq_id_of_fix_three γ ?_ ?_ ?_
      · rw [Mobius.eval_mul, h0, Mobius.eval_inv_eval]
      · rw [Mobius.eval_mul, hinf, Mobius.eval_inv_eval]
      · rw [Mobius.eval_mul, h1, Mobius.eval_inv_eval]
    have h := hfix z
    rw [Mobius.eval_mul] at h
    have := congrArg γ₂.eval h
    have hinv_r : γ₂.eval (γ₂.inv.eval (γ₁.eval z)) = γ₁.eval z := by
      have h2 := Mobius.eval_inv_eval γ₂.inv (γ₁.eval z)
      have hinv2 : γ₂.inv.inv.eval = γ₂.eval := by
        funext w
        simp [Mobius.eval, Mobius.inv]
      rwa [hinv2] at h2
    rwa [hinv_r] at this
  refine ⟨huniq, ?_⟩
  intro g hg B' hB' T α γ hT
  let Φ : K → Option K × Option K × Option K × Option K :=
    fun t => ((γ t).eval (some 0), (γ t).eval none, (γ t).eval (some 1), (γ t).eval (some (α t)))
  have hΦ_inj : Set.InjOn Φ T := by
    intro t₁ ht₁ t₂ ht₂ hEq
    rcases hT t₁ ht₁ with ⟨_, _, hα₁, _, _, _, _⟩
    rcases hT t₂ ht₂ with ⟨_, _, hα₂, _, _, _, _⟩
    have h0 : (γ t₁).eval (some 0) = (γ t₂).eval (some 0) := congrArg Prod.fst hEq
    have hinf : (γ t₁).eval none = (γ t₂).eval none := congrArg (fun p => p.2.1) hEq
    have h1 : (γ t₁).eval (some 1) = (γ t₂).eval (some 1) := congrArg (fun p => p.2.2.1) hEq
    have ha : (γ t₁).eval (some (α t₁)) = (γ t₂).eval (some (α t₂)) := congrArg (fun p => p.2.2.2) hEq
    have hγ_eq := huniq (γ t₁) (γ t₂) h0 hinf h1 (some (α t₂))
    rw [← hγ_eq] at ha
    have hsome : some (α t₁) = some (α t₂) := (γ t₁).eval_injective ha
    have hα_eq : α t₁ = α t₂ := Option.some.inj hsome
    rw [← hα₁, ← hα₂, hα_eq]
  let Q : Finset (Option K × Option K × Option K × Option K) :=
    B'.biUnion fun x₁ =>
      (B'.erase x₁).biUnion fun x₂ =>
        ((B'.erase x₁).erase x₂).biUnion fun x₃ =>
          (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)
  have hQ_card : Q.card ≤ (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1) := by
    dsimp only [Q]
    calc (B'.biUnion fun x₁ =>
            (B'.erase x₁).biUnion fun x₂ =>
              ((B'.erase x₁).erase x₂).biUnion fun x₃ =>
                (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card
        ≤ ∑ x₁ ∈ B', ((B'.erase x₁).biUnion fun x₂ =>
            ((B'.erase x₁).erase x₂).biUnion fun x₃ =>
              (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x₁ ∈ B', (2 * g + 1) * (2 * g) * (2 * g - 1) := by
          refine Finset.sum_le_sum fun x₁ hx₁ => ?_
          have hc1 : (B'.erase x₁).card = 2 * g + 1 := by
            rw [Finset.card_erase_of_mem hx₁, hB']; omega
          calc ((B'.erase x₁).biUnion fun x₂ =>
                  ((B'.erase x₁).erase x₂).biUnion fun x₃ =>
                    (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card
              ≤ ∑ x₂ ∈ B'.erase x₁, (((B'.erase x₁).erase x₂).biUnion fun x₃ =>
                  (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x₂ ∈ B'.erase x₁, (2 * g) * (2 * g - 1) := by
                refine Finset.sum_le_sum fun x₂ hx₂ => ?_
                have hc2 : ((B'.erase x₁).erase x₂).card = 2 * g := by
                  rw [Finset.card_erase_of_mem hx₂, hc1]; omega
                calc (((B'.erase x₁).erase x₂).biUnion fun x₃ =>
                        (((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card
                    ≤ ∑ x₃ ∈ (B'.erase x₁).erase x₂,
                        ((((B'.erase x₁).erase x₂).erase x₃).image fun x₄ => (x₁, x₂, x₃, x₄)).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _x₃ ∈ (B'.erase x₁).erase x₂, (2 * g - 1) := by
                      refine Finset.sum_le_sum fun x₃ hx₃ => ?_
                      have hc3 : (((B'.erase x₁).erase x₂).erase x₃).card = 2 * g - 1 := by
                        rw [Finset.card_erase_of_mem hx₃, hc2]
                      exact le_trans Finset.card_image_le (le_of_eq hc3)
                  _ = (2 * g) * (2 * g - 1) := by rw [Finset.sum_const, hc2, smul_eq_mul]
            _ = (2 * g + 1) * (2 * g) * (2 * g - 1) := by
                rw [Finset.sum_const, hc1, smul_eq_mul]; ring
      _ = (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1) := by
          rw [Finset.sum_const, hB', smul_eq_mul]
          ring
  have hmaps : T.image Φ ⊆ Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rcases hT t ht with ⟨ht0, ht1, hαt, h0B, hinfB, h1B, haB⟩
    have hα0 : α t ≠ 0 := by
      intro h; apply ht0; rw [← hαt, h, zero_pow (by omega)]
    have hα1 : α t ≠ 1 := by
      intro h; apply ht1; rw [← hαt, h, one_pow]
    have hinj := (γ t).eval_injective
    have hne_0_inf : (γ t).eval none ≠ (γ t).eval (some 0) :=
      fun h => by cases hinj h
    have hne_1_0 : (γ t).eval (some 1) ≠ (γ t).eval (some 0) :=
      fun h => one_ne_zero (Option.some.inj (hinj h))
    have hne_1_inf : (γ t).eval (some 1) ≠ (γ t).eval none :=
      fun h => by cases hinj h
    have hne_a_0 : (γ t).eval (some (α t)) ≠ (γ t).eval (some 0) :=
      fun h => hα0 (Option.some.inj (hinj h))
    have hne_a_inf : (γ t).eval (some (α t)) ≠ (γ t).eval none :=
      fun h => by cases hinj h
    have hne_a_1 : (γ t).eval (some (α t)) ≠ (γ t).eval (some 1) :=
      fun h => hα1 (Option.some.inj (hinj h))
    dsimp only [Q, Φ]
    refine Finset.mem_biUnion.mpr ⟨(γ t).eval (some 0), h0B, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(γ t).eval none, Finset.mem_erase.mpr ⟨hne_0_inf, hinfB⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(γ t).eval (some 1),
      Finset.mem_erase.mpr ⟨hne_1_inf, Finset.mem_erase.mpr ⟨hne_1_0, h1B⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(γ t).eval (some (α t)),
      Finset.mem_erase.mpr ⟨hne_a_1, Finset.mem_erase.mpr ⟨hne_a_inf,
        Finset.mem_erase.mpr ⟨hne_a_0, haB⟩⟩⟩, rfl⟩
  calc T.card = (T.image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
    _ ≤ Q.card := Finset.card_le_card hmaps
    _ ≤ (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1) := hQ_card

/-! ### Part 5: Stretched-Exponential Asymptotic & Full Lower Bound Assembly -/

/-- **Proposition 7.2 (`prop:lower`) Stretched-Exponential Asymptotic (standalone)**:
For `0 < β < β'`, any `r_g : ℕ`, and `D > 0`, eventually
`exp ((s₀ + r_g)^β) ≤ exp (s₀^{β'}) / (48 · D)`. -/
theorem prop7_2_stretched_exponential_asymptotic_proved
    (β β' : ℝ) (hβ : 0 < β) (hββ' : β < β') (r_g : ℕ) (D : ℝ) (hD : 0 < D) :
    ∃ S₀ : ℕ, ∀ s₀ : ℕ, S₀ ≤ s₀ →
      Real.exp (((s₀ + r_g : ℕ) : ℝ) ^ β) ≤ Real.exp ((s₀ : ℝ) ^ β') / (48 * D) := by
  let C : ℝ := max 0 (Real.log (48 * D))
  have hC_nn : 0 ≤ C := le_max_left 0 _
  let A : ℝ := (2 : ℝ) ^ β + C
  have hA_pos : 0 < A := by
    have h2 : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    linarith
  have hdiff_pos : 0 < β' - β := sub_pos.mpr hββ'
  let S₀ : ℕ := max (max 1 r_g) (Nat.ceil (A ^ (1 / (β' - β))))
  refine ⟨S₀, ?_⟩
  intro s₀ hs₀
  have hs1 : 1 ≤ s₀ := le_trans (le_trans (le_max_left 1 r_g) (le_max_left _ _)) hs₀
  have hsr : r_g ≤ s₀ := le_trans (le_trans (le_max_right 1 r_g) (le_max_left _ _)) hs₀
  have hsA : A ^ (1 / (β' - β)) ≤ (s₀ : ℝ) := by
    have h1 : A ^ (1 / (β' - β)) ≤ (Nat.ceil (A ^ (1 / (β' - β))) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (A ^ (1 / (β' - β))) ≤ s₀ := le_trans (le_max_right _ _) hs₀
    exact le_trans h1 (Nat.cast_le.mpr h2)
  have hs_ge1 : (1 : ℝ) ≤ (s₀ : ℝ) := Nat.one_le_cast.mpr hs1
  have hs_pos : (0 : ℝ) < (s₀ : ℝ) := lt_of_lt_of_le zero_lt_one hs_ge1
  have hsum_le : ((s₀ + r_g : ℕ) : ℝ) ^ β ≤ (2 : ℝ) ^ β * (s₀ : ℝ) ^ β := by
    have hle : ((s₀ + r_g : ℕ) : ℝ) ≤ 2 * (s₀ : ℝ) := by
      push_cast
      have hsr' : (r_g : ℝ) ≤ (s₀ : ℝ) := Nat.cast_le.mpr hsr
      linarith
    calc ((s₀ + r_g : ℕ) : ℝ) ^ β
        ≤ (2 * (s₀ : ℝ)) ^ β := Real.rpow_le_rpow (by positivity) hle (le_of_lt hβ)
      _ = (2 : ℝ) ^ β * (s₀ : ℝ) ^ β := Real.mul_rpow (by norm_num) (le_of_lt hs_pos)
  have hsβ_ge1 : (1 : ℝ) ≤ (s₀ : ℝ) ^ β := Real.one_le_rpow hs_ge1 (le_of_lt hβ)
  have hA_le : A ≤ (s₀ : ℝ) ^ (β' - β) := by
    calc A = (A ^ (1 / (β' - β))) ^ (β' - β) := by
          rw [← Real.rpow_mul (le_of_lt hA_pos), one_div_mul_cancel (ne_of_gt hdiff_pos),
            Real.rpow_one]
      _ ≤ (s₀ : ℝ) ^ (β' - β) :=
          Real.rpow_le_rpow (by positivity) hsA (le_of_lt hdiff_pos)
  have hexp_ineq : ((s₀ + r_g : ℕ) : ℝ) ^ β + Real.log (48 * D) ≤ (s₀ : ℝ) ^ β' := by
    have hlogC : Real.log (48 * D) ≤ C := le_max_right 0 _
    calc ((s₀ + r_g : ℕ) : ℝ) ^ β + Real.log (48 * D)
        ≤ (2 : ℝ) ^ β * (s₀ : ℝ) ^ β + C := by linarith
      _ ≤ (2 : ℝ) ^ β * (s₀ : ℝ) ^ β + C * (s₀ : ℝ) ^ β := by
          have : C * 1 ≤ C * (s₀ : ℝ) ^ β := mul_le_mul_of_nonneg_left hsβ_ge1 hC_nn
          linarith
      _ = A * (s₀ : ℝ) ^ β := by dsimp only [A]; ring
      _ ≤ (s₀ : ℝ) ^ (β' - β) * (s₀ : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (s₀ : ℝ) ^ β' := by
          rw [← Real.rpow_add hs_pos, sub_add_cancel]
  have h48D_pos : (0 : ℝ) < 48 * D := by positivity
  rw [le_div_iff₀ h48D_pos]
  calc Real.exp (((s₀ + r_g : ℕ) : ℝ) ^ β) * (48 * D)
      = Real.exp (((s₀ + r_g : ℕ) : ℝ) ^ β) * Real.exp (Real.log (48 * D)) := by
        rw [Real.exp_log h48D_pos]
    _ = Real.exp (((s₀ + r_g : ℕ) : ℝ) ^ β + Real.log (48 * D)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((s₀ : ℝ) ^ β') := Real.exp_le_exp.mpr hexp_ineq

/-- **Proposition 7.2 (`prop:lower`) — Full Lower Bound Assembly in Every Genus `g ≥ 1`**:
Combining Konyagin--Soundararajan (`[KS07, Theorem 1]`), the `1/48` coprime-triple reduction,
the uniform fiber bounds (`6` for `g = 1`, `(2g+2)(2g+1)(2g)(2g-1)` for `g ≥ 2`), and Torelli,
arbitrarily large prime sets `S` yield `≥ exp (|S|^β)` curves and PPAVs in every genus `g ≥ 1`. -/
theorem prop7_2_lower_bounds_all_genera_proved
    (g : ℕ) (F : LowerBoundFamilyData g) (hKS : KonyaginSoundararajanProp)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 2 - Real.sqrt 2) (M : ℕ) :
    ∃ (S : Finset ℕ) (C_set : Finset F.CurveClass) (A_set : Finset F.PPAVClass),
      M ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p) ∧
      (∀ c ∈ C_set, F.goodRedCurve S c) ∧
      (∀ a ∈ A_set, F.goodRedPPAV S a) ∧
      Real.exp ((S.card : ℝ) ^ β) ≤ (C_set.card : ℝ) ∧
      Real.exp ((S.card : ℝ) ^ β) ≤ (A_set.card : ℝ) := by
  let β' : ℝ := (β + (2 - Real.sqrt 2)) / 2
  have hββ' : β < β' := by dsimp only [β']; linarith
  have hβ'0 : 0 < β' := lt_trans hβ0 hββ'
  have hβ'1 : β' < 2 - Real.sqrt 2 := by dsimp only [β']; linarith
  let fiberBound : ℕ :=
    if g = 1 then 6 else (2 * g + 2) * (2 * g + 1) * (2 * g) * (2 * g - 1)
  have hfb_pos : 0 < fiberBound := by
    dsimp only [fiberBound]
    split_ifs with h
    · norm_num
    · have hg : 1 ≤ g := F.hg
      have h1 : 0 < 2 * g - 1 := by omega
      positivity
  have hfb_pos_r : (0 : ℝ) < (fiberBound : ℝ) := Nat.cast_pos.mpr hfb_pos
  rcases prop7_2_stretched_exponential_asymptotic_proved β β' hβ0 hββ' F.P_g.card
      (fiberBound : ℝ) hfb_pos_r with ⟨S₀_asymp, h_asymp⟩
  rcases hKS β' hβ'0 hβ'1 (max M S₀_asymp) with
    ⟨S₀, T, hS₀_card, hS₀_prime, hT_props, hT_card⟩
  rcases prop7_2_coprime_triple_reduction_proved S₀ hS₀_prime T hT_props with
    ⟨U, hU_card, hU_props⟩
  let S : Finset ℕ := S₀ ∪ F.P_g
  let C_set : Finset F.CurveClass := U.image F.curveOf
  let A_set : Finset F.PPAVClass := C_set.image F.jac
  have hU_01 : ∀ t ∈ U, 0 < t ∧ t < 1 := fun t ht =>
    ⟨(hU_props t ht).1, (hU_props t ht).2.1⟩
  have hfam : U.card ≤ fiberBound * C_set.card := by
    have hsum : U.card = ∑ c ∈ C_set, (U.filter (fun t => F.curveOf t = c)).card := by
      have hmaps : ∀ t ∈ U, F.curveOf t ∈ C_set := fun t ht => Finset.mem_image_of_mem _ ht
      exact Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum]
    calc ∑ c ∈ C_set, (U.filter (fun t => F.curveOf t = c)).card
        ≤ ∑ _c ∈ C_set, fiberBound :=
          Finset.sum_le_sum fun c _ => F.h_fiber U c hU_01
      _ = C_set.card * fiberBound := by rw [Finset.sum_const, smul_eq_mul]
      _ = fiberBound * C_set.card := mul_comm _ _
  have hA_card : A_set.card = C_set.card :=
    Finset.card_image_of_injective C_set F.h_torelli
  have hC_good : ∀ c ∈ C_set, F.goodRedCurve S c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, ht, rfl⟩
    rcases hU_props t ht with ⟨ht0, ht1, htdiv⟩
    exact F.h_good_red S₀ t hS₀_prime ht0 ht1 htdiv
  have hA_good : ∀ a ∈ A_set, F.goodRedPPAV S a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    exact F.h_jac_good S c (hC_good c hc)
  have hcurves : Real.exp ((S.card : ℝ) ^ β) ≤ (C_set.card : ℝ) := by
    have hS_le : S.card ≤ S₀.card + F.P_g.card := Finset.card_union_le S₀ F.P_g
    have hS0_ge : S₀_asymp ≤ S₀.card := le_trans (le_max_right _ _) hS₀_card
    have hfam_r : (U.card : ℝ) ≤ (fiberBound : ℝ) * (C_set.card : ℝ) := by
      exact_mod_cast hfam
    calc Real.exp ((S.card : ℝ) ^ β)
        ≤ Real.exp (((S₀.card + F.P_g.card : ℕ) : ℝ) ^ β) := by
          refine Real.exp_le_exp.mpr ?_
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hS_le) (le_of_lt hβ0)
      _ ≤ Real.exp ((S₀.card : ℝ) ^ β') / (48 * (fiberBound : ℝ)) :=
          h_asymp S₀.card hS0_ge
      _ ≤ (T.card : ℝ) / (48 * (fiberBound : ℝ)) := by gcongr
      _ = ((T.card : ℝ) / 48) / (fiberBound : ℝ) := by ring
      _ ≤ (U.card : ℝ) / (fiberBound : ℝ) := by gcongr
      _ ≤ (C_set.card : ℝ) := (div_le_iff₀ hfb_pos_r).mpr (by linarith)
  refine ⟨S, C_set, A_set, ?_, ?_, hC_good, hA_good, hcurves, ?_⟩
  · calc M ≤ max M S₀_asymp := le_max_left _ _
      _ ≤ S₀.card := hS₀_card
      _ ≤ S.card := Finset.card_le_card Finset.subset_union_left
  · intro p hp
    rcases Finset.mem_union.mp hp with hp0 | hpg
    · exact hS₀_prime p hp0
    · exact F.hPg_prime p hpg
  · rw [hA_card]
    exact hcurves

end SubexpShafarevich
