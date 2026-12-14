-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SubexpShafarevich.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Step E Proofs: Support Compression (Lemma 6.1), Compositum Bounds (Lemma 6.3),
# Longest-Proper-Slice Descent (Lemma 6.4), Step E Trap, and Theorem 1.1
-/

@[expose] public section

namespace SubexpShafarevich

/-! ### Lemma 6.1: Support Compression by Finite-Pool Pruning -/

private lemma prune_support
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (B : α → Finset ι) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (n : ℕ) (X : Finset α), (X.biUnion B).card ≤ n → X.Nonempty →
      ∃ X₁ : Finset α, X₁ ⊆ X ∧ X₁.Nonempty ∧
        (1 - δ) ^ ((X.biUnion B).card - (X₁.biUnion B).card) * (X.card : ℝ) ≤ (X₁.card : ℝ) ∧
        ∀ p ∈ X₁.biUnion B, δ * (X₁.card : ℝ) ≤ ((X₁.filter (fun x => p ∈ B x)).card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro X hle hne
    have hcard0 : (X.biUnion B).card = 0 := Nat.eq_zero_of_le_zero hle
    have hempty : X.biUnion B = ∅ := Finset.card_eq_zero.mp hcard0
    refine ⟨X, Finset.Subset.rfl, hne, ?_, ?_⟩
    · simp [hempty]
    · intro p hp; simp [hempty] at hp
  | succ k ih =>
    intro X hle hne
    by_cases hgood : ∀ p ∈ X.biUnion B, δ * (X.card : ℝ) ≤ ((X.filter (fun x => p ∈ B x)).card : ℝ)
    · refine ⟨X, Finset.Subset.rfl, hne, ?_, hgood⟩
      simp
    · push Not at hgood
      rcases hgood with ⟨p, hpU, hlt⟩
      let X' := X.filter (fun x => p ∉ B x)
      have hX'_sub : X' ⊆ X := Finset.filter_subset _ _
      have hcard_split : ((X.filter (fun x => p ∈ B x)).card : ℝ) + (X'.card : ℝ) = (X.card : ℝ) := by
        have hnat : (X.filter (fun x => p ∈ B x)).card + (X.filter (fun x => p ∉ B x)).card = X.card :=
          Finset.card_filter_add_card_filter_not (fun x => p ∈ B x)
        exact_mod_cast hnat
      have hX'_card : (1 - δ) * (X.card : ℝ) < (X'.card : ℝ) := by linarith
      have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have h1δ_pos : 0 < 1 - δ := by linarith
      have hX'_pos : (0 : ℝ) < (X'.card : ℝ) := lt_trans (mul_pos h1δ_pos hX_pos) hX'_card
      have hX'_ne : X'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX'_pos)
      have hU'_sub : X'.biUnion B ⊆ (X.biUnion B).erase p := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨x, hx, hqx⟩
        rw [Finset.mem_filter] at hx
        exact Finset.mem_erase.mpr ⟨fun hqp => hx.2 (hqp ▸ hqx), Finset.mem_biUnion.mpr ⟨x, hx.1, hqx⟩⟩
      have hU'_lt : (X'.biUnion B).card < (X.biUnion B).card := by
        calc (X'.biUnion B).card
            ≤ ((X.biUnion B).erase p).card := Finset.card_le_card hU'_sub
          _ = (X.biUnion B).card - 1 := Finset.card_erase_of_mem hpU
          _ < (X.biUnion B).card := Nat.sub_lt (Finset.card_pos.mpr ⟨p, hpU⟩) Nat.one_pos
      have hU'_le : (X'.biUnion B).card ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hU'_lt hle)
      rcases ih X' hU'_le hX'_ne with ⟨X₁, hX₁_sub, hX₁_ne, hX₁_card, hX₁_good⟩
      refine ⟨X₁, Finset.Subset.trans hX₁_sub hX'_sub, hX₁_ne, ?_, hX₁_good⟩
      have hU₁_le_U' : (X₁.biUnion B).card ≤ (X'.biUnion B).card :=
        Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left B hX₁_sub)
      have hdiff : (X'.biUnion B).card - (X₁.biUnion B).card + 1 ≤
          (X.biUnion B).card - (X₁.biUnion B).card := by omega
      have hpow_le : (1 - δ) ^ ((X.biUnion B).card - (X₁.biUnion B).card) ≤
          (1 - δ) ^ ((X'.biUnion B).card - (X₁.biUnion B).card + 1) :=
        pow_le_pow_of_le_one (le_of_lt h1δ_pos) (by linarith) hdiff
      calc (1 - δ) ^ ((X.biUnion B).card - (X₁.biUnion B).card) * (X.card : ℝ)
          ≤ (1 - δ) ^ ((X'.biUnion B).card - (X₁.biUnion B).card + 1) * (X.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (le_of_lt hX_pos)
        _ = (1 - δ) ^ ((X'.biUnion B).card - (X₁.biUnion B).card) * ((1 - δ) * (X.card : ℝ)) := by
            rw [pow_succ]; ring
        _ ≤ (1 - δ) ^ ((X'.biUnion B).card - (X₁.biUnion B).card) * (X'.card : ℝ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hX'_card) (pow_nonneg (le_of_lt h1δ_pos) _)
        _ ≤ (X₁.card : ℝ) := hX₁_card

/-- Helper: extract the top `m` elements of a finite set `X₁` with respect to `H : α → ℝ`. -/
private lemma exists_top_subset
    {α : Type*} [DecidableEq α] (H : α → ℝ) (X₁ : Finset α) :
    ∀ m : ℕ, 1 ≤ m → m ≤ X₁.card →
      ∃ S : Finset α, S ⊆ X₁ ∧ S.card = m ∧ ∀ y ∈ X₁ \ S, ∀ x ∈ S, H y ≤ H x := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hle
    cases k with
    | zero =>
      have hne : X₁.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.one_pos hle)
      rcases X₁.exists_max_image H hne with ⟨x₀, hx₀, hmax⟩
      refine ⟨{x₀}, Finset.singleton_subset_iff.mpr hx₀, Finset.card_singleton x₀, ?_⟩
      intro y hy x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hmax y (Finset.mem_sdiff.mp hy).1
    | succ k' =>
      have hk_pos : 1 ≤ k' + 1 := Nat.succ_pos _
      have hk_le : k' + 1 ≤ X₁.card := Nat.le_of_succ_le hle
      rcases ih hk_pos hk_le with ⟨S, hS_sub, hS_card, hS_top⟩
      have hdiff_ne : (X₁ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : X₁ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard_le : X₁.card ≤ S.card := Finset.card_le_card hsub
        omega
      rcases (X₁ \ S).exists_max_image H hdiff_ne with ⟨x₁, hx₁, hmax⟩
      have hx₁_in : x₁ ∈ X₁ := (Finset.mem_sdiff.mp hx₁).1
      have hx₁_not : x₁ ∉ S := (Finset.mem_sdiff.mp hx₁).2
      refine ⟨insert x₁ S, Finset.insert_subset hx₁_in hS_sub, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx₁_not, hS_card]
      · intro y hy x hx
        have hy_in : y ∈ X₁ \ S := by
          rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨hy.1, fun h => hy.2 (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hmax y hy_in
        · exact hS_top y hy_in x hxS

/-- Proof of Lemma 6.1 (`lem:compression`) — Support compression by finite-pool pruning. -/
theorem lem6_1_support_compression_proved
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (P : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (X : Finset α) (hX : X.Nonempty)
    (H : α → ℝ) (_hH : ∀ x ∈ X, 0 < H x)
    (B : α → Finset ι) (hB : ∀ x ∈ X, B x ⊆ P)
    (C₀ : ℝ) (_hC₀ : 0 < C₀) (h_bound : ∀ x ∈ X, weight w (B x) ≤ C₀ * H x)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ X_star : Finset α, X_star ⊆ X ∧ X_star.Nonempty ∧
      (δ / 2) * (1 - δ) ^ P.card * (X.card : ℝ) ≤ (X_star.card : ℝ) ∧
      ∀ x ∈ X_star, weight w (X_star.biUnion B) ≤ (2 * C₀ / δ) * H x := by
  have hδ_lt1 : δ < 1 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hU_sub_P : X.biUnion B ⊆ P := Finset.biUnion_subset.mpr hB
  rcases prune_support B δ hδ0 hδ_lt1 (X.biUnion B).card X le_rfl hX with
    ⟨X₁, hX₁_sub, hX₁_ne, hX₁_card, hX₁_dense⟩
  have hX₁_card_P : (1 - δ) ^ P.card * (X.card : ℝ) ≤ (X₁.card : ℝ) := by
    have hdiff_le : (X.biUnion B).card - (X₁.biUnion B).card ≤ P.card :=
      le_trans (Nat.sub_le _ _) (Finset.card_le_card hU_sub_P)
    have hpow : (1 - δ) ^ P.card ≤ (1 - δ) ^ ((X.biUnion B).card - (X₁.biUnion B).card) :=
      pow_le_pow_of_le_one (le_of_lt h1δ_pos) (by linarith) hdiff_le
    exact le_trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) hX₁_card
  let m : ℕ := Nat.floor ((δ / 2) * (X₁.card : ℝ)) + 1
  have hN₁_pos : (0 : ℝ) < (X₁.card : ℝ) := Nat.cast_pos.mpr hX₁_ne.card_pos
  have hm_le : m ≤ X₁.card := by
    have hlt_real : (δ / 2) * (X₁.card : ℝ) < (X₁.card : ℝ) := by nlinarith
    have hfl_lt : Nat.floor ((δ / 2) * (X₁.card : ℝ)) < X₁.card :=
      (Nat.floor_lt (by positivity)).mpr hlt_real
    omega
  rcases exists_top_subset H X₁ m (Nat.succ_pos _) hm_le with
    ⟨X_star, hXs_sub, hXs_card, hXs_top⟩
  have hXs_ne : X_star.Nonempty := Finset.card_pos.mp (by omega)
  have hXs_card_ge : (δ / 2) * (X₁.card : ℝ) ≤ (X_star.card : ℝ) := by
    rw [hXs_card]
    have hlt := Nat.lt_floor_add_one ((δ / 2) * (X₁.card : ℝ))
    exact_mod_cast le_of_lt hlt
  refine ⟨X_star, Finset.Subset.trans hXs_sub hX₁_sub, hXs_ne, ?_, ?_⟩
  · calc (δ / 2) * (1 - δ) ^ P.card * (X.card : ℝ)
        = (δ / 2) * ((1 - δ) ^ P.card * (X.card : ℝ)) := by ring
      _ ≤ (δ / 2) * (X₁.card : ℝ) := mul_le_mul_of_nonneg_left hX₁_card_P (by positivity)
      _ ≤ (X_star.card : ℝ) := hXs_card_ge
  · -- Double-counting over Y := (X₁ \ X_star) ∪ {x_min}
    rcases X_star.exists_min_image H hXs_ne with ⟨x_min, hx_min, hmin⟩
    let Y : Finset α := insert x_min (X₁ \ X_star)
    have hx_min_not : x_min ∉ X₁ \ X_star := fun h => (Finset.mem_sdiff.mp h).2 hx_min
    have hY_sub : Y ⊆ X₁ :=
      Finset.insert_subset (hXs_sub hx_min) Finset.sdiff_subset
    have hY_H : ∀ y ∈ Y, H y ≤ H x_min := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy_diff
      · exact le_rfl
      · exact hXs_top y hy_diff x_min hx_min
    have hrest_card : ((X₁ \ Y).card : ℝ) ≤ (δ / 2) * (X₁.card : ℝ) := by
      have hcard_eq : (X₁ \ Y).card = m - 1 := by
        have hY_card : Y.card = X₁.card - m + 1 := by
          rw [Finset.card_insert_of_notMem hx_min_not, Finset.card_sdiff_of_subset hXs_sub, hXs_card]
        rw [Finset.card_sdiff_of_subset hY_sub, hY_card]
        omega
      rw [hcard_eq]
      have hm1 : m - 1 = Nat.floor ((δ / 2) * (X₁.card : ℝ)) := by dsimp only [m]; omega
      rw [hm1]
      exact Nat.floor_le (by positivity)
    let U : Finset ι := X₁.biUnion B
    have hU_sub : U ⊆ P := Finset.Subset.trans (Finset.biUnion_subset_biUnion_of_subset_left B hX₁_sub) hU_sub_P
    have hY_inc : ∀ p ∈ U, (δ / 2) * (X₁.card : ℝ) ≤ ((Y.filter (fun y => p ∈ B y)).card : ℝ) := by
      intro p hp
      have h1 := hX₁_dense p hp
      have hsub : X₁.filter (fun y => p ∈ B y) ⊆ Y.filter (fun y => p ∈ B y) ∪ (X₁ \ Y) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        by_cases hyY : y ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyY, hy.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy.1, hyY⟩)
      have hcard_le : ((X₁.filter (fun y => p ∈ B y)).card : ℝ) ≤
          ((Y.filter (fun y => p ∈ B y)).card : ℝ) + ((X₁ \ Y).card : ℝ) := by
        have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        exact_mod_cast hnat
      linarith
    -- Double-counting identity: ∑ p ∈ U, w p * |{y ∈ Y : p ∈ B y}| = ∑ y ∈ Y, weight w (B y)
    have h_double : ∑ p ∈ U, w p * ((Y.filter (fun y => p ∈ B y)).card : ℝ) =
        ∑ y ∈ Y, weight w (B y) := by
      have hlhs : ∑ p ∈ U, w p * ((Y.filter (fun y => p ∈ B y)).card : ℝ) =
          ∑ p ∈ U, ∑ y ∈ Y, if p ∈ B y then w p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      dsimp only [weight]
      have hBy_sub : B y ⊆ U := fun p hp => Finset.mem_biUnion.mpr ⟨y, hY_sub hy, hp⟩
      rw [← Finset.sum_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hBy_sub h, h⟩⟩
    have h_lower : (δ / 2) * (X₁.card : ℝ) * weight w U ≤ ∑ y ∈ Y, weight w (B y) := by
      rw [← h_double]
      dsimp only [weight]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mul_comm (w p)]
      exact mul_le_mul_of_nonneg_right (hY_inc p hp) (hw p (hU_sub hp))
    have h_upper : ∑ y ∈ Y, weight w (B y) ≤ (X₁.card : ℝ) * (C₀ * H x_min) := by
      calc ∑ y ∈ Y, weight w (B y)
          ≤ ∑ y ∈ Y, C₀ * H y :=
            Finset.sum_le_sum fun y hy => h_bound y (hX₁_sub (hY_sub hy))
        _ ≤ ∑ _y ∈ Y, C₀ * H x_min :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hY_H y hy) (le_of_lt _hC₀)
        _ = (Y.card : ℝ) * (C₀ * H x_min) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X₁.card : ℝ) * (C₀ * H x_min) := by
            have hY_le : (Y.card : ℝ) ≤ (X₁.card : ℝ) := by exact_mod_cast Finset.card_le_card hY_sub
            have hCH_pos : 0 ≤ C₀ * H x_min :=
              mul_nonneg (le_of_lt _hC₀) (le_of_lt (_hH x_min (hX₁_sub (hXs_sub hx_min))))
            exact mul_le_mul_of_nonneg_right hY_le hCH_pos
    have h_wU : weight w U ≤ (2 * C₀ / δ) * H x_min := by
      have h_ineq : (δ / 2) * (X₁.card : ℝ) * weight w U ≤ (X₁.card : ℝ) * (C₀ * H x_min) :=
        le_trans h_lower h_upper
      have h_div : weight w U ≤ ((X₁.card : ℝ) * (C₀ * H x_min)) / ((δ / 2) * (X₁.card : ℝ)) :=
        (le_div_iff₀' (by positivity)).mpr h_ineq
      have hNne : (X₁.card : ℝ) ≠ 0 := ne_of_gt hN₁_pos
      have hδne : δ ≠ 0 := ne_of_gt hδ0
      have h_eq : ((X₁.card : ℝ) * (C₀ * H x_min)) / ((δ / 2) * (X₁.card : ℝ)) =
          (2 * C₀ / δ) * H x_min := by
        field_simp [hNne, hδne]
      linarith
    intro x hx
    have hsub_bi : X_star.biUnion B ⊆ U := Finset.biUnion_subset_biUnion_of_subset_left B hXs_sub
    have hmono : weight w (X_star.biUnion B) ≤ weight w U :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun p hp _ => hw p (hU_sub hp)
    have hmin_x : H x_min ≤ H x := hmin x hx
    calc weight w (X_star.biUnion B)
        ≤ weight w U := hmono
      _ ≤ (2 * C₀ / δ) * H x_min := h_wU
      _ ≤ (2 * C₀ / δ) * H x := mul_le_mul_of_nonneg_left hmin_x (by positivity)

/-! ### Lemma 6.3: Compositum Root-Discriminant and Truncated-Contact Bounds -/

/-- Proof of Lemma 6.3 (`lem:compositum`, Eq. (6.5)):
Serre's tame-and-wild local different bound gives
`d(F) ≤ ∑_{p ∈ U} log p + ∑_{p ∈ S_n} log p + D_n log D_n`. -/
theorem lem6_3_compositum_discriminant_bound_proved
    {ω : Type*} (U S_n : Finset ℕ) (h_prime : ∀ p ∈ U ∪ S_n, Nat.Prime p)
    (W : ℕ → Finset ω) (e f vD : ω → ℕ) (m D_n : ℕ)
    (hm : 1 ≤ m) (hmD : m ≤ D_n)
    (he_pos : ∀ p ∈ U ∪ S_n, ∀ w ∈ W p, 1 ≤ e w)
    (h_ef : ∀ p ∈ U ∪ S_n, ∑ w ∈ W p, e w * f w = m)
    (h_serre : ∀ p ∈ U ∪ S_n, ∀ w ∈ W p,
      vD w ≤ e w - 1 + e w * (e w).factorization p) :
    libRootDiscSum (U ∪ S_n) W f vD m ≤
      (∑ p ∈ U, Real.log (p : ℝ)) + (∑ p ∈ S_n, Real.log (p : ℝ)) +
      (D_n : ℝ) * Real.log (D_n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h_per_p : ∀ p ∈ U ∪ S_n,
      (1 / (m : ℝ)) * ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0) := by
    intro p hp
    have hp_prime : Nat.Prime p := h_prime p hp
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_of_lt hp_prime.one_lt)
    have h_inner : ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ) ≤
        (m : ℝ) * (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) := by
      have hsum_ef : ∑ w ∈ W p, (e w : ℝ) * (f w : ℝ) = (m : ℝ) := by
        exact_mod_cast h_ef p hp
      calc ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ)
          ≤ ∑ w ∈ W p, (e w : ℝ) * (f w : ℝ) *
              (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            by_cases hfw0 : f w = 0
            · simp [hfw0]
            · have hfw1 : 1 ≤ f w := Nat.pos_of_ne_zero hfw0
              have he1 : 1 ≤ e w := he_pos p hp w hw
              have hew_le_m : e w ≤ m := by
                have hle_sum : e w * f w ≤ ∑ w' ∈ W p, e w' * f w' :=
                  Finset.single_le_sum (f := fun w' => e w' * f w') (fun _ _ => Nat.zero_le _) hw
                rw [h_ef p hp] at hle_sum
                exact le_trans (Nat.le_mul_of_pos_right (e w) hfw1) hle_sum
              have hserre : (vD w : ℝ) ≤ (e w : ℝ) + (e w : ℝ) * ((e w).factorization p : ℝ) := by
                have hnat := h_serre p hp w hw
                have hnat2 : vD w ≤ e w + e w * (e w).factorization p := by omega
                exact_mod_cast hnat2
              have hwild : ((e w).factorization p : ℝ) * Real.log (p : ℝ) ≤
                  if p ≤ m then Real.log (m : ℝ) else 0 := by
                by_cases hpm : p ≤ m
                · simp only [hpm, ↓reduceIte]
                  have hpow_le : p ^ ((e w).factorization p) ≤ e w :=
                    Nat.ordProj_le p (Nat.ne_of_gt he1)
                  have hpow_le_m : ((p ^ ((e w).factorization p) : ℕ) : ℝ) ≤ (m : ℝ) := by
                    exact_mod_cast le_trans hpow_le hew_le_m
                  have hpow_pos : (0 : ℝ) < ((p ^ ((e w).factorization p) : ℕ) : ℝ) := by
                    exact_mod_cast pow_pos hp_prime.pos _
                  have hlog_pow : Real.log ((p ^ ((e w).factorization p) : ℕ) : ℝ) =
                      ((e w).factorization p : ℝ) * Real.log (p : ℝ) := by
                    push_cast
                    exact Real.log_pow (p : ℝ) ((e w).factorization p)
                  rw [← hlog_pow]
                  exact Real.log_le_log hpow_pos hpow_le_m
                · simp only [hpm, ↓reduceIte]
                  have hlt : e w < p := lt_of_le_of_lt hew_le_m (Nat.lt_of_not_le hpm)
                  have hfac0 : (e w).factorization p = 0 :=
                    Nat.factorization_eq_zero_of_lt hlt
                  simp [hfac0]
              have hf_nn : (0 : ℝ) ≤ (f w : ℝ) := Nat.cast_nonneg _
              have he_nn : (0 : ℝ) ≤ (e w : ℝ) := Nat.cast_nonneg _
              calc (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ)
                  ≤ (f w : ℝ) * ((e w : ℝ) + (e w : ℝ) * ((e w).factorization p : ℝ)) * Real.log (p : ℝ) := by
                    apply mul_le_mul_of_nonneg_right _ hlogp_nn
                    exact mul_le_mul_of_nonneg_left hserre hf_nn
                _ = (e w : ℝ) * (f w : ℝ) * (Real.log (p : ℝ) + ((e w).factorization p : ℝ) * Real.log (p : ℝ)) := by
                    ring
                _ ≤ (e w : ℝ) * (f w : ℝ) * (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) := by
                    apply mul_le_mul_of_nonneg_left _ (mul_nonneg he_nn hf_nn)
                    linarith
        _ = (∑ w ∈ W p, (e w : ℝ) * (f w : ℝ)) *
              (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (m : ℝ) * (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) := by
            rw [hsum_ef]
    rw [one_div, inv_mul_le_iff₀ hm_pos]
    exact h_inner
  -- Sum over p ∈ U ∪ S_n
  dsimp only [libRootDiscSum]
  rw [Finset.mul_sum]
  have hsum_le : ∑ p ∈ U ∪ S_n, (1 / (m : ℝ)) * ∑ w ∈ W p, (f w : ℝ) * (vD w : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ U ∪ S_n, (Real.log (p : ℝ) + (if p ≤ m then Real.log (m : ℝ) else 0)) :=
    Finset.sum_le_sum h_per_p
  rw [Finset.sum_add_distrib] at hsum_le
  have h_union_log : ∑ p ∈ U ∪ S_n, Real.log (p : ℝ) ≤
      (∑ p ∈ U, Real.log (p : ℝ)) + (∑ p ∈ S_n, Real.log (p : ℝ)) := by
    have hnn : ∀ p ∈ U ∪ S_n, 0 ≤ Real.log (p : ℝ) := fun p hp =>
      Real.log_nonneg (by exact_mod_cast le_of_lt (h_prime p hp).one_lt)
    have := Finset.sum_union_inter (s₁ := U) (s₂ := S_n) (f := fun p : ℕ => Real.log (p : ℝ))
    have hinter_nn : 0 ≤ ∑ p ∈ U ∩ S_n, Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp => hnn p (Finset.mem_union_left S_n (Finset.mem_inter.mp hp).1)
    linarith
  have h_wild_sum : ∑ p ∈ U ∪ S_n, (if p ≤ m then Real.log (m : ℝ) else 0) ≤
      (D_n : ℝ) * Real.log (D_n : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub_Icc : (U ∪ S_n).filter (fun p => p ≤ m) ⊆ Finset.Icc 1 m := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨(h_prime p hp.1).one_le, hp.2⟩
    have hcard_le : (((U ∪ S_n).filter (fun p => p ≤ m)).card : ℝ) ≤ (m : ℝ) := by
      have hnat : ((U ∪ S_n).filter (fun p => p ≤ m)).card ≤ m := by
        calc ((U ∪ S_n).filter (fun p => p ≤ m)).card
            ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub_Icc
          _ = m := by simp
      exact_mod_cast hnat
    have hm_le_D : (m : ℝ) ≤ (D_n : ℝ) := by exact_mod_cast hmD
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (D_n : ℝ) :=
      Real.log_le_log hm_pos hm_le_D
    calc (((U ∪ S_n).filter (fun p => p ≤ m)).card : ℝ) * Real.log (m : ℝ)
        ≤ (m : ℝ) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_right hcard_le hlog_m_nn
      _ ≤ (D_n : ℝ) * Real.log (D_n : ℝ) :=
          mul_le_mul hm_le_D hlog_le hlog_m_nn (le_trans (le_of_lt hm_pos) hm_le_D)
  linarith

/-- Proof of Lemma 6.3 (`lem:compositum`, Eq. (6.6)):
Truncated contact sum is bounded by `∑_{p ∈ U} log p`. -/
theorem lem6_3_truncated_contact_bound_proved
    {ω : Type*} (U : Finset ℕ) (h_prime : ∀ p ∈ U, Nat.Prime p)
    (W W_contact : ℕ → Finset ω) (h_sub : ∀ p ∈ U, W_contact p ⊆ W p)
    (e f : ω → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (he_pos : ∀ p ∈ U, ∀ w ∈ W p, 1 ≤ e w)
    (h_ef : ∀ p ∈ U, ∑ w ∈ W p, e w * f w = m) :
    libTruncatedContactSum U W_contact f m ≤ ∑ p ∈ U, Real.log (p : ℝ) := by
  dsimp only [libTruncatedContactSum]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [one_div, inv_mul_le_iff₀ hm_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_of_lt (h_prime p hp).one_lt)
  have hsum_ef : ∑ w ∈ W p, (e w : ℝ) * (f w : ℝ) = (m : ℝ) := by
    exact_mod_cast h_ef p hp
  calc ∑ w ∈ W_contact p, (f w : ℝ) * Real.log (p : ℝ)
      ≤ ∑ w ∈ W p, (f w : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (h_sub p hp) fun w _ _ =>
          mul_nonneg (Nat.cast_nonneg _) hlogp_nn
    _ ≤ ∑ w ∈ W p, (e w : ℝ) * (f w : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have he1 : (1 : ℝ) ≤ (e w : ℝ) := by exact_mod_cast he_pos p hp w hw
        have h1 : (f w : ℝ) ≤ (e w : ℝ) * (f w : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) he1
        exact mul_le_mul_of_nonneg_right h1 hlogp_nn
    _ = (∑ w ∈ W p, (e w : ℝ) * (f w : ℝ)) * Real.log (p : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (m : ℝ) * Real.log (p : ℝ) := by rw [hsum_ef]

/-! ### Lemma 6.4: Universal Longest-Proper-Slice Descent -/

/-- Proof of Lemma 6.4 (`lem:descent`) — Combinatorial longest-proper-slice descent. -/
theorem lem6_4_longest_proper_slice_descent_proved
    {Y : Type*} {n : ℕ} (hn : 1 ≤ n)
    (Z_n : (Fin n → Y) → Prop) (hZ_proper : ∃ z : Fin n → Y, ¬ Z_n z)
    (S : Set Y) (hSn : ∀ z : Fin n → Y, (∀ i, z i ∈ S) → Z_n z) :
    ∃ (k : ℕ) (hk : k < n) (x : Fin k → Y),
      (∀ i, x i ∈ S) ∧
      let W : Set Y := { y | ∀ z : Fin n → Y,
        libExtendsPrefix (le_of_lt hk) x z → z ⟨k, hk⟩ = y → Z_n z }
      (∀ y ∈ S, y ∈ W) ∧ (∃ y : Y, y ∉ W) := by
  classical
  let goodK : Finset ℕ := (Finset.range n).filter (fun k =>
    ∃ (hk : k ≤ n) (x : Fin k → Y), (∀ i, x i ∈ S) ∧ ∃ z : Fin n → Y, libExtendsPrefix hk x z ∧ ¬ Z_n z)
  have h0_mem : 0 ∈ goodK := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hn, Nat.zero_le n, Fin.elim0, fun i => i.elim0, ?_⟩
    rcases hZ_proper with ⟨z, hz⟩
    exact ⟨z, fun i => i.elim0, hz⟩
  let k : ℕ := goodK.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ goodK := Finset.max'_mem goodK ⟨0, h0_mem⟩
  have hk_spec := Finset.mem_filter.mp hk_mem
  have hk_lt : k < n := Finset.mem_range.mp hk_spec.1
  rcases hk_spec.2 with ⟨hk_le, x, hxS, z₀, hz₀_ext, hz₀_not⟩
  refine ⟨k, hk_lt, x, hxS, ?_, ?_⟩
  · -- S ⊆ W by maximality of k
    intro y hyS z hz_ext hzk
    by_contra hnotZ
    -- Build prefix x' : Fin (k + 1) → Y extending x by y at index k
    let x' : Fin (k + 1) → Y := fun i =>
      if h : i.1 < k then x ⟨i.1, h⟩ else y
    have hx'S : ∀ i : Fin (k + 1), x' i ∈ S := by
      intro i
      dsimp only [x']
      split_ifs with h
      · exact hxS ⟨i.1, h⟩
      · exact hyS
    have hz_ext' : libExtendsPrefix (Nat.succ_le_of_lt hk_lt) x' z := by
      intro i
      dsimp only [x']
      split_ifs with h
      · exact hz_ext ⟨i.1, h⟩
      · have hi_eq : i.1 = k := by omega
        have hfin : (⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_of_lt hk_lt)⟩ : Fin n) = ⟨k, hk_lt⟩ :=
          Fin.ext hi_eq
        rw [hfin, hzk]
    by_cases hk1 : k + 1 < n
    · have hk1_mem : k + 1 ∈ goodK := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr hk1, Nat.succ_le_of_lt hk_lt, x', hx'S, z, hz_ext', hnotZ⟩
      have hle_k : k + 1 ≤ k := Finset.le_max' goodK (k + 1) hk1_mem
      omega
    · -- k + 1 = n, so z = x' has all coordinates in S, contradicting hSn
      have hkn : k + 1 = n := by omega
      have hzS : ∀ i : Fin n, z i ∈ S := by
        intro i
        have hi : i.1 < k + 1 := by omega
        have heq := hz_ext' ⟨i.1, hi⟩
        have hfin : (⟨i.1, lt_of_lt_of_le hi (Nat.succ_le_of_lt hk_lt)⟩ : Fin n) = i := Fin.ext rfl
        rw [hfin] at heq
        rw [heq]
        exact hx'S ⟨i.1, hi⟩
      exact hnotZ (hSn z hzS)
  · -- W is proper: witness y = z₀ ⟨k, hk_lt⟩
    refine ⟨z₀ ⟨k, hk_lt⟩, ?_⟩
    intro hmem
    exact hz₀_not (hmem z₀ hz₀_ext rfl)

/-! ### Step E Core Inequality (Eqs. (6.7)--(6.9) and final trap) and Theorem 1.1 -/

/-- Proof of Step E core inequality (Eqs. (6.7)--(6.9) and final trap):
Elementary `1 - δ ≥ exp (-2 δ) ≥ exp (-ε₀ / 2)` bound and contradiction on high-height `n`-tuples. -/
theorem stepE_choose_n_and_trap_proved
    (ε₀ c' C₀ C_B : ℝ) (hε₀ : 0 < ε₀) (hc' : 0 < c') (hC₀ : 0 < C₀) (_hC_B : 0 < C_B)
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
            2 * C_B * (1 + h_B) + (4 * C₀ / δ) * h_min_P + C'_n) := by
  intro δ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε₀ / 4 := min_le_right _ _
  have hδ1 : δ < 1 / 2 := by linarith
  have hexp_le : Real.exp (-(ε₀ / 2)) ≤ 1 - δ := by
    have h1 : Real.exp (-(ε₀ / 2)) ≤ Real.exp (-(2 * δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(2 * δ)) ≤ 1 - δ := by
      have hpos_den : 0 < 1 + 2 * δ := by linarith
      have hadd := Real.add_one_le_exp (2 * δ)
      have hinv : Real.exp (-(2 * δ)) ≤ (1 + 2 * δ)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hpos_den (by linarith)
      have hquad : (1 + 2 * δ)⁻¹ ≤ 1 - δ := by
        rw [inv_le_iff_one_le_mul₀' hpos_den]
        nlinarith
      exact le_trans hinv hquad
    exact le_trans h1 h2
  refine ⟨hδ0, hδ1, hexp_le, ?_⟩
  let Bnd : ℝ := (max (4 * C₀ / δ) (2 * C_B) + 1) / c'
  rcases exists_nat_gt Bnd with ⟨n₁, hn₁⟩
  let n : ℕ := max (max n₀ 1) n₁
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcn : max (4 * C₀ / δ) (2 * C_B) + 1 < c' * (n : ℝ) := by
    have hn_ge : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max n₀ 1) n₁
    have hlt : Bnd < (n : ℝ) := lt_of_lt_of_le hn₁ hn_ge
    have hmul := (div_lt_iff₀ hc').mp hlt
    linarith
  refine ⟨n, hn0, hn1, hcn, ?_⟩
  intro C'_n h_B h_min_P x_h hh_B hx_ge1 hx_gt hx_min h_ineq
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
  rcases Finset.univ.exists_min_image x_h hne with ⟨i₀, _, hi₀_min⟩
  have hsum_lb : (n : ℝ) * (x_h i₀ + h_B) ≤ ∑ i : Fin n, (x_h i + h_B) := by
    calc (n : ℝ) * (x_h i₀ + h_B)
        = ∑ _i : Fin n, (x_h i₀ + h_B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (x_h i + h_B) := Finset.sum_le_sum fun i _ => by linarith [hi₀_min i (Finset.mem_univ i)]
  have h1 : c' * (n : ℝ) * x_h i₀ + c' * (n : ℝ) * h_B ≤
      2 * C_B * (1 + h_B) + (4 * C₀ / δ) * h_min_P + C'_n := by
    have := mul_le_mul_of_nonneg_left hsum_lb (le_of_lt hc')
    linarith
  have h_c1 : 4 * C₀ / δ + 1 < c' * (n : ℝ) :=
    lt_of_le_of_lt (by linarith [le_max_left (4 * C₀ / δ) (2 * C_B)]) hcn
  have h_c2 : 2 * C_B + 1 < c' * (n : ℝ) :=
    lt_of_le_of_lt (by linarith [le_max_right (4 * C₀ / δ) (2 * C_B)]) hcn
  have h_hmin : h_min_P ≤ x_h i₀ := hx_min i₀
  have h_4C0 : 0 < 4 * C₀ / δ := by positivity
  have h_xgt : C'_n + 2 * C_B < x_h i₀ := hx_gt i₀
  have h_xpos : 0 < x_h i₀ := lt_of_lt_of_le zero_lt_one (hx_ge1 i₀)
  have h_hB_term : 2 * C_B * h_B ≤ c' * (n : ℝ) * h_B := by nlinarith
  have h_min_term : (4 * C₀ / δ) * h_min_P ≤ (4 * C₀ / δ) * x_h i₀ := by nlinarith
  have h_x_term : (4 * C₀ / δ + 1) * x_h i₀ < c' * (n : ℝ) * x_h i₀ := by nlinarith
  linarith

/-- Proof of Theorem 1.1 (`thm:shimura`):
For any `StepEData` family `F`, combining Lemma 6.1, the Step E trap, Northcott finiteness,
and Lemma 6.4 yields a uniform upper bound `|𝒳_m| · exp (-ε₀ |P_m|) ≤ B` on a tail `m ≥ M`,
refuting divergence. -/
theorem theorem1_1_shimura_stepE_contradiction_proved
    (F : StepEData) :
    (∃ (B : ℝ) (M : ℕ), ∀ m ≥ M,
      ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ)) ≤ B) ∧
    ¬ (∀ K : ℝ, ∃ M : ℕ, ∀ m ≥ M,
      K ≤ ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ))) := by
  have htrap := stepE_choose_n_and_trap_proved F.ε₀ F.c' F.C₀ F.C_B F.hε₀ F.hc' F.hC₀ F.hC_B F.n₀
  dsimp only at htrap
  set δ := min (1 / 4 : ℝ) (F.ε₀ / 4)
  rcases htrap with ⟨hδ0, hδ1, hexp_le, n, hn₀, hn1, _, h_no_tuple⟩
  let C''_n : ℝ := F.C'_n n hn₀ + 2 * F.C_B
  let B_ub : ℝ := (2 / δ) * (max 0 ((F.M_n n hn₀ : ℝ) * F.C_slice n hn₀) + (F.N_North C''_n : ℝ))
  have h_bound : ∀ m ≥ F.M₀ n hn₀,
      ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ)) ≤ B_ub := by
    intro m hm_tail
    have hw_nn : ∀ p ∈ F.P m, 0 ≤ Real.log (p : ℝ) := fun p hp =>
      Real.log_nonneg (by exact_mod_cast le_of_lt (F.hP_prime m p hp).one_lt)
    have hH_pos : ∀ x ∈ F.𝒳 m, 0 < F.H m x := fun x hx =>
      lt_of_lt_of_le zero_lt_one (F.hH_ge_one m x hx)
    rcases lem6_1_support_compression_proved (F.P m) (fun p : ℕ => Real.log (p : ℝ)) hw_nn
        (F.𝒳 m) (F.h𝒳_ne m) (F.H m) hH_pos (F.supp m) (F.hsupp_sub m)
        F.C₀ F.hC₀ (F.hsupp_cost m) δ hδ0 hδ1 with
      ⟨P_star, hPs_sub, hPs_ne, hPs_card, hPs_weight⟩
    let S_m : Finset (F.Y m) := P_star.filter (fun x => C''_n < F.H m x)
    have hSm_sub_Ps : S_m ⊆ P_star := Finset.filter_subset _ _
    have hSm_sub_X : S_m ⊆ F.𝒳 m := Finset.Subset.trans hSm_sub_Ps hPs_sub
    -- Northcott lower bound on S_m.card
    have h_north : ((P_star \ S_m).card : ℝ) ≤ (F.N_North C''_n : ℝ) := by
      have hsub_low : P_star \ S_m ⊆ (F.𝒳 m).filter (fun x => F.H m x ≤ C''_n) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_filter]
        refine ⟨hPs_sub hx.1, ?_⟩
        have hnot_gt : ¬ (C''_n < F.H m x) := fun hgt =>
          hx.2 (Finset.mem_filter.mpr ⟨hx.1, hgt⟩)
        linarith
      have hnat := le_trans (Finset.card_le_card hsub_low) (F.h_northcott C''_n m)
      exact_mod_cast hnat
    have hSm_card_lb : (P_star.card : ℝ) - (F.N_North C''_n : ℝ) ≤ (S_m.card : ℝ) := by
      have hnat : S_m.card + (P_star \ S_m).card = P_star.card := by
        rw [Finset.card_sdiff_of_subset hSm_sub_Ps]
        have hle : S_m.card ≤ P_star.card := Finset.card_le_card hSm_sub_Ps
        omega
      have hreal : (S_m.card : ℝ) + ((P_star \ S_m).card : ℝ) = (P_star.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    -- Every n-tuple in S_m^n is trapped inside Z_n
    have h_trapped : ∀ z : Fin n → F.Y m, (∀ i, z i ∈ (S_m : Set (F.Y m))) → F.Z_n n hn₀ m z := by
      intro z hzS
      by_contra hnotZ
      rcases P_star.exists_min_image (F.H m) hPs_ne with ⟨x_min, hx_min, hmin⟩
      have hzX : ∀ i, z i ∈ F.𝒳 m := fun i => hSm_sub_X (hzS i)
      have hpow := F.h_power n hn₀ m hm_tail z hzX hnotZ
      have hbase := F.hw_base m
      have hbi_sub : Finset.univ.biUnion (fun i => F.supp m (z i)) ⊆ P_star.biUnion (F.supp m) := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact Finset.mem_biUnion.mpr ⟨z i, hSm_sub_Ps (hzS i), hpi⟩
      have hbi_sub_P : P_star.biUnion (F.supp m) ⊆ F.P m :=
        Finset.biUnion_subset.mpr fun x hx => F.hsupp_sub m x (hPs_sub hx)
      have hw_bi : weight (fun p : ℕ => Real.log (p : ℝ)) (Finset.univ.biUnion (fun i => F.supp m (z i))) ≤
          (2 * F.C₀ / δ) * F.H m x_min := by
        calc weight (fun p : ℕ => Real.log (p : ℝ)) (Finset.univ.biUnion (fun i => F.supp m (z i)))
            ≤ weight (fun p : ℕ => Real.log (p : ℝ)) (P_star.biUnion (F.supp m)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun p hp _ => hw_nn p (hbi_sub_P hp)
          _ ≤ (2 * F.C₀ / δ) * F.H m x_min := hPs_weight x_min hx_min
      have h24 : 2 * ((2 * F.C₀ / δ) * F.H m x_min) = (4 * F.C₀ / δ) * F.H m x_min := by ring
      have h_comb : F.c' * (∑ i : Fin n, (F.H m (z i) + F.h_B m)) ≤
          2 * F.C_B * (1 + F.h_B m) + (4 * F.C₀ / δ) * F.H m x_min + F.C'_n n hn₀ := by
        linarith
      exact h_no_tuple (F.C'_n n hn₀) (F.h_B m) (F.H m x_min) (fun i => F.H m (z i))
        (F.hh_B_nonneg m)
        (fun i => F.hH_ge_one m (z i) (hzX i))
        (fun i => (Finset.mem_filter.mp (hzS i)).2)
        (fun i => hmin (z i) (hSm_sub_Ps (hzS i)))
        h_comb
    -- Longest-proper-slice descent with prefix in S_m ⊆ 𝒳 m
    rcases lem6_4_longest_proper_slice_descent_proved hn1 (F.Z_n n hn₀ m) (F.hZ_proper n hn₀ m hm_tail)
        (S_m : Set (F.Y m)) h_trapped with
      ⟨k, hk, x, hx_in_Sm, hS_in_W, hW_proper⟩
    have hx_in_X : ∀ i, x i ∈ F.𝒳 m := fun i => hSm_sub_X (hx_in_Sm i)
    have hslice := F.h_slice_bound n hn₀ m hm_tail k hk x hx_in_X hW_proper S_m hSm_sub_X hS_in_W
    -- Multiply by exp(-(ε₀/2) |P m|) and combine with compression + Northcott
    have hpow_exp : Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) ≤ (1 - δ) ^ (F.P m).card := by
      have h1 : Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) =
          (Real.exp (-(F.ε₀ / 2))) ^ (F.P m).card := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [h1]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le _
    have hexp_le1 : Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ (F.ε₀ / 2) * ((F.P m).card : ℝ) :=
        mul_nonneg (div_nonneg (le_of_lt F.hε₀) (by norm_num)) (Nat.cast_nonneg _)
      linarith
    have hexp_pos : 0 < Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) := Real.exp_pos _
    have hPs_lb : (δ / 2) * (((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ))) ≤
        (P_star.card : ℝ) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) := by
      have hexp_split : Real.exp (-F.ε₀ * ((F.P m).card : ℝ)) =
          Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have h1 : (δ / 2) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) * ((F.𝒳 m).card : ℝ) ≤
          (P_star.card : ℝ) := by
        calc (δ / 2) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) * ((F.𝒳 m).card : ℝ)
            ≤ (δ / 2) * (1 - δ) ^ (F.P m).card * ((F.𝒳 m).card : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)
          _ ≤ (P_star.card : ℝ) := hPs_card
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      linarith
    have hN_term : (F.N_North C''_n : ℝ) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) ≤
        (F.N_North C''_n : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_le1
    have hSm_mul := mul_le_mul_of_nonneg_right hSm_card_lb (le_of_lt hexp_pos)
    have hexp_cancel : Real.exp ((F.ε₀ / 2) * ((F.P m).card : ℝ)) *
        Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have : (F.ε₀ / 2) * ((F.P m).card : ℝ) + -(F.ε₀ / 2) * ((F.P m).card : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    have hSm_ub : (S_m.card : ℝ) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) ≤
        (F.M_n n hn₀ : ℝ) * F.C_slice n hn₀ := by
      have hmul_slice := mul_le_mul_of_nonneg_right hslice (le_of_lt hexp_pos)
      calc (S_m.card : ℝ) * Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ))
          ≤ (F.M_n n hn₀ : ℝ) * F.C_slice n hn₀ * Real.exp ((F.ε₀ / 2) * ((F.P m).card : ℝ)) *
              Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ)) := hmul_slice
        _ = (F.M_n n hn₀ : ℝ) * F.C_slice n hn₀ *
              (Real.exp ((F.ε₀ / 2) * ((F.P m).card : ℝ)) *
               Real.exp (-(F.ε₀ / 2) * ((F.P m).card : ℝ))) := by ring
        _ = (F.M_n n hn₀ : ℝ) * F.C_slice n hn₀ := by rw [hexp_cancel, mul_one]
    have hmax_le : (F.M_n n hn₀ : ℝ) * F.C_slice n hn₀ ≤ max 0 ((F.M_n n hn₀ : ℝ) * F.C_slice n hn₀) :=
      le_max_right _ _
    have h_half : (δ / 2) * (((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ))) ≤
        max 0 ((F.M_n n hn₀ : ℝ) * F.C_slice n hn₀) + (F.N_North C''_n : ℝ) := by
      linarith
    have h2δ_pos : 0 < (2 / δ : ℝ) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left h_half (le_of_lt h2δ_pos)
    have hδne : δ ≠ 0 := ne_of_gt hδ0
    have hcancel : (2 / δ) * ((δ / 2) * (((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ)))) =
        ((F.𝒳 m).card : ℝ) * Real.exp (-F.ε₀ * ((F.P m).card : ℝ)) := by
      field_simp [hδne]
    dsimp only [B_ub]
    linarith
  refine ⟨⟨B_ub, F.M₀ n hn₀, h_bound⟩, ?_⟩
  intro hdiv
  rcases hdiv (B_ub + 1) with ⟨M₁, hM₁⟩
  let m := max (F.M₀ n hn₀) M₁
  have h1 := h_bound m (le_max_left _ _)
  have h2 := hM₁ m (le_max_right _ _)
  linarith

end SubexpShafarevich
