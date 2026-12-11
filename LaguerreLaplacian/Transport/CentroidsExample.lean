/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Example 3.4: Centroids Give the Wrong Limit (`ex:centroids`)

Proves `LaguerreLaplacian.ex_centroids` (`sections/fourestimates.tex:187-223`) completely
sorry-free in pure Mathlib 1D calculus (zero external axioms): on `Ω = [0, 1]` with uniform
density, equal masses `m^i = 1 / N`, and alternating-gap seeds, sampling a smooth function `u`
at the cell centroids overshoots the energy by `1 / (1 - 4 c²)`, whereas sampling at the
pulled-back seeds recovers `∫_0^1 (u')² dx`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace LaguerreLaplacian

section CentroidsHelpers

private lemma contDiff_sq_deriv_bounds {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |(deriv u x) ^ 2| ≤ M) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |(deriv u x) ^ 2 - (deriv u y) ^ 2| ≤ L * |x - y|) := by
  have hu' : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have hf_diff : ContDiff ℝ 1 (fun x => (deriv u x) ^ 2) := (hu'.pow 2).of_le (by simp)
  have hf_cont : Continuous (fun x => (deriv u x) ^ 2) := hf_diff.continuous
  have hf'_cont : Continuous (deriv (fun x => (deriv u x) ^ 2)) :=
    hf_diff.continuous_deriv_one
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf'_cont.continuousOn
  refine ⟨max M₀ 0, max L₀ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x hx
    exact (Real.norm_eq_abs _ ▸ hM₀ x hx).trans (le_max_left _ _)
  · intro x hx y hy
    have hdiff_on : ∀ z ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun t => (deriv u t) ^ 2) z := fun z _ =>
      hf_diff.differentiable one_ne_zero z
    have hbound : ∀ z ∈ Icc (0 : ℝ) 1,
        ‖deriv (fun t => (deriv u t) ^ 2) z‖ ≤ max L₀ 0 := fun z hz =>
      (hL₀ z hz).trans (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hbound
      (convex_Icc (0 : ℝ) 1) hy hx
    simpa only [Real.norm_eq_abs] using hmv

private lemma abs_sq_div_sub_integral_le {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(deriv u x) ^ 2 - (deriv u y) ^ 2| ≤ L * |x - y|)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    |(u b - u a) ^ 2 / (b - a) - ∫ x in a..b, (deriv u x) ^ 2| ≤ L * (b - a) ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hf_cont : Continuous (fun x => (deriv u x) ^ 2) :=
    (contDiff_infty_iff_deriv.mp hu).2.continuous.pow 2
  have hdiff : ∀ x ∈ Ioo a b, HasDerivAt u (deriv u x) x := fun x _ =>
    (hu1.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hab
    hu1.continuous.continuousOn hdiff
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsq : (u b - u a) ^ 2 / (b - a) = (deriv u ξ) ^ 2 * (b - a) := by
    have h1 : u b - u a = deriv u ξ * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ hba_pos.ne']
    rw [h1]
    field_simp [hba_pos.ne']
  have hconst : (deriv u ξ) ^ 2 * (b - a) = ∫ _ in a..b, (deriv u ξ) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsq, hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
    (hf_cont.intervalIntegrable a b)]
  have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hξ.1.le, hξ.2.le.trans hb1⟩
  have hle : |∫ x in a..b, ((deriv u ξ) ^ 2 - (deriv u x) ^ 2)| ≤
      (L * (b - a)) * |b - a| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hab.le] at hx
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hx.1.le, hx.2.trans hb1⟩
    rw [Real.norm_eq_abs]
    calc
      |(deriv u ξ) ^ 2 - (deriv u x) ^ 2| ≤ L * |ξ - x| := hlip ξ hξ_mem x hx_mem
      _ ≤ L * (b - a) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        rw [abs_le]
        constructor <;> linarith [hξ.1, hξ.2, hx.1, hx.2]
  rw [abs_of_pos hba_pos] at hle
  linarith [show L * (b - a) * (b - a) = L * (b - a) ^ 2 by ring]

private lemma abs_mvt_sq_sub_half_integral_le {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(deriv u x) ^ 2 - (deriv u y) ^ 2| ≤ L * |x - y|)
    {a b p q : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    {δ : ℝ} (hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc p q, |x - y| ≤ δ) :
    |(u b - u a) ^ 2 / (b - a) ^ 2 * ((q - p) / 2) -
        (1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2| ≤
      (1 / 2 : ℝ) * L * δ * (q - p) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hf_cont : Continuous (fun x => (deriv u x) ^ 2) :=
    (contDiff_infty_iff_deriv.mp hu).2.continuous.pow 2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hab
    hu1.continuous.continuousOn (fun x _ => (hu1.differentiable one_ne_zero x).hasDerivAt)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hqp_pos : 0 < q - p := sub_pos.mpr hpq
  have hsq : (u b - u a) ^ 2 / (b - a) ^ 2 = (deriv u ξ) ^ 2 := by
    rw [← div_pow, hslope]
  have hconst : (deriv u ξ) ^ 2 * ((q - p) / 2) =
      (1 / 2 : ℝ) * ∫ _ in p..q, (deriv u ξ) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsq, hconst, ← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
    (hf_cont.intervalIntegrable p q), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hξ_ab : ξ ∈ Icc a b := ⟨hξ.1.le, hξ.2.le⟩
  have hξ_01 : ξ ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hξ.1.le, hξ.2.le.trans hb1⟩
  have hle : |∫ y in p..q, ((deriv u ξ) ^ 2 - (deriv u y) ^ 2)| ≤ (L * δ) * |q - p| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [Set.uIoc_of_le hpq.le] at hy
    have hy_pq : y ∈ Icc p q := ⟨hy.1.le, hy.2⟩
    have hy_01 : y ∈ Icc (0 : ℝ) 1 := ⟨hp0.trans hy.1.le, hy.2.trans hq1⟩
    rw [Real.norm_eq_abs]
    exact (hlip ξ hξ_01 y hy_01).trans (mul_le_mul_of_nonneg_left (hdist ξ hξ_ab y hy_pq) hL)
  rw [abs_of_pos hqp_pos] at hle
  nlinarith

private lemma seed_mem_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    (if Even (j : ℕ) then ((j : ℝ) + 1 / 2) / (N : ℝ)
      else ((j : ℝ) + 1 / 2 - 2 * c) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  split_ifs with he
  · constructor
    · positivity
    · rw [div_le_one hNpos]; linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      have : 1 ≤ (j : ℕ) := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
        · exfalso; exact he ⟨0, h0⟩
        · exact hpos
      exact_mod_cast this
    constructor
    · exact div_nonneg (by linarith) hNpos.le
    · rw [div_le_one hNpos]; linarith

private lemma seed_step {c : ℝ} {N : ℕ} (j : Fin (N - 1)) :
    let seed : Fin N → ℝ := fun i =>
      if Even (i : ℕ) then ((i : ℝ) + 1 / 2) / (N : ℝ)
      else ((i : ℝ) + 1 / 2 - 2 * c) / (N : ℝ)
    let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
    let j₁ : Fin N := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
    seed j₁ - seed j₀ =
      if Even (j : ℕ) then (1 - 2 * c) / (N : ℝ) else (1 + 2 * c) / (N : ℝ) := by
  dsimp only
  by_cases he : Even j.1
  · have hodd : ¬ Even (j.1 + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr he
    simp only [he, hodd, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  · have heven : Even (j.1 + 1) := by
      rw [Nat.even_add_one]; exact he
    simp only [he, heven, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring

private lemma tendsto_const_div_nat (C : ℝ) :
    Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end CentroidsHelpers

/-- **Example 3.4 (`ex:centroids`, 1D sanity check — `sections/fourestimates.tex:187-223`).**
On `Ω = [0, 1]` with uniform density, equal masses `m^i = 1 / N`, and alternating-gap seeds
`z_N^j = (j + 1/2) / N` (even `j`, 0-indexed) or `(j + 1/2 - 2c) / N` (odd `j`) for `0 < c < 1/2`,
for any smooth function `u` on `[0, 1]`:
1. sampling at the cell centroids `C_N^j = (j + 1/2) / N` gives discrete energy converging to
   `(1 / (1 - 4 c²)) ∫_0^1 (u')² dx`;
2. sampling at the pulled-back seeds `z_N^j` gives discrete energy converging to
   `∫_0^1 (u')² dx`. -/
theorem ex_centroids {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    let centroid : ∀ N : ℕ, Fin N → ℝ := fun N j => ((j : ℝ) + 1 / 2) / (N : ℝ)
    let seed : ∀ N : ℕ, Fin N → ℝ := fun N j =>
      if Even (j : ℕ) then ((j : ℝ) + 1 / 2) / (N : ℝ)
      else ((j : ℝ) + 1 / 2 - 2 * c) / (N : ℝ)
    let discEnergy : ∀ N : ℕ, (Fin N → ℝ) → ℝ := fun N v =>
      ∑ j : Fin (N - 1),
        let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
        let j₁ : Fin N := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
        (v j₁ - v j₀) ^ 2 / (seed N j₁ - seed N j₀)
    Tendsto (fun N => discEnergy N (fun j => u (centroid N j)))
      atTop (𝓝 ((1 / (1 - 4 * c ^ 2)) * ∫ x in Set.Icc (0 : ℝ) 1, (deriv u x) ^ 2 ∂volume)) ∧
    Tendsto (fun N => discEnergy N (fun j => u (seed N j)))
      atTop (𝓝 (∫ x in Set.Icc (0 : ℝ) 1, (deriv u x) ^ 2 ∂volume)) := by
  intro centroid seed discEnergy
  have hf_cont : Continuous (fun x => (deriv u x) ^ 2) :=
    (contDiff_infty_iff_deriv.mp hu).2.continuous.pow 2
  obtain ⟨M, L, hM, hL, hbdd, hlip⟩ := contDiff_sq_deriv_bounds hu
  have hint_eq : ∫ x in Set.Icc (0 : ℝ) 1, (deriv u x) ^ 2 ∂volume =
      ∫ x in (0 : ℝ)..1, (deriv u x) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [hint_eq]
  have h1m2c : 0 < 1 - 2 * c := by linarith
  have h1p2c : 0 < 1 + 2 * c := by linarith
  have h1m4c : 0 < 1 - 4 * c ^ 2 := by nlinarith
  have hw_sum : (1 - 2 * c)⁻¹ + (1 + 2 * c)⁻¹ = 2 * (1 / (1 - 4 * c ^ 2)) := by
    have hmul : 1 - 4 * c ^ 2 = (1 - 2 * c) * (1 + 2 * c) := by ring
    rw [hmul]
    field_simp [h1m2c.ne', h1p2c.ne']
    ring
  constructor
  · -- Part 1: Centroid sampling converges to `(1 / (1 - 4c²)) * ∫_0^1 (u')²`
    set W := (1 - 2 * c)⁻¹ + (1 + 2 * c)⁻¹
    have hW_pos : 0 < W := add_pos (inv_pos.mpr h1m2c) (inv_pos.mpr h1p2c)
    set C₁ : ℝ := 3 * W * L + 4 * W * M
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := (tendsto_const_div_nat C₁).eventually
      (Metric.ball_mem_nhds 0 hε) |>.exists_forall_of_atTop
    refine ⟨max N₀ 4, fun N hN => ?_⟩
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_eps : C₁ / (N : ℝ) < ε := by
      have h := hN₀ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    rw [Real.dist_eq]
    -- Split `Fin (N - 1)` into `m = (N - 1) / 2` pairs `(2k, 2k+1)` plus at most one tail term
    set m := (N - 1) / 2
    have h2m_le : 2 * m ≤ N - 1 := Nat.mul_div_le (N - 1) 2
    have h2m_lt : 2 * m ≤ N := by omega
    have hterm_expr : ∀ j : Fin (N - 1),
        let j₀ : Fin N := ⟨j.1, Nat.lt_of_lt_pred j.2⟩
        let j₁ : Fin N := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
        (u (centroid N j₁) - u (centroid N j₀)) ^ 2 / (seed N j₁ - seed N j₀) =
          (if Even j.1 then (1 - 2 * c)⁻¹ else (1 + 2 * c)⁻¹) *
            ((u (centroid N j₁) - u (centroid N j₀)) ^ 2 /
              (centroid N j₁ - centroid N j₀) ^ 2 * (1 / (N : ℝ))) := by
      intro j
      have hstep := seed_step (c := c) (N := N) j
      have hcstep : centroid N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
          centroid N ⟨j.1, Nat.lt_of_lt_pred j.2⟩ = 1 / (N : ℝ) := by
        simp only [centroid, Nat.cast_add, Nat.cast_one]
        ring
      dsimp only
      rw [hstep, hcstep]
      split_ifs <;> field_simp [hNpos.ne', h1m2c.ne', h1p2c.ne']
    have hterm_bound : ∀ j : Fin (N - 1),
        |(u (centroid N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) -
          u (centroid N ⟨j.1, Nat.lt_of_lt_pred j.2⟩)) ^ 2 /
          (seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
            seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩)| ≤ W * M / (N : ℝ) := by
      intro j
      rw [hterm_expr j]
      set a := centroid N ⟨j.1, Nat.lt_of_lt_pred j.2⟩
      set b := centroid N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
      have hab : a < b := by
        simp only [a, b, centroid, Nat.cast_add, Nat.cast_one]
        exact div_lt_div_of_pos_right (by linarith) hNpos
      have ha0 : 0 ≤ a := by simp only [a, centroid]; positivity
      have hb1 : b ≤ 1 := by
        simp only [b, centroid, Nat.cast_add, Nat.cast_one]
        rw [div_le_one hNpos]
        have : (j.1 : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show j.1 + 2 ≤ N by omega)
        linarith
      have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hab
        hu1.continuous.continuousOn (fun x _ => (hu1.differentiable one_ne_zero x).hasDerivAt)
      have hsq : (u b - u a) ^ 2 / (b - a) ^ 2 = (deriv u ξ) ^ 2 := by rw [← div_pow, hslope]
      have hξ01 : ξ ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hξ.1.le, hξ.2.le.trans hb1⟩
      rw [hsq]
      have hw_le : (if Even j.1 then (1 - 2 * c)⁻¹ else (1 + 2 * c)⁻¹) ≤ W := by
        split_ifs
        · linarith [inv_pos.mpr h1p2c]
        · linarith [inv_pos.mpr h1m2c]
      have hw_nn : 0 ≤ (if Even j.1 then (1 - 2 * c)⁻¹ else (1 + 2 * c)⁻¹) := by
        split_ifs <;> positivity
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (one_div_pos.mpr hNpos)]
      have hM' := hbdd ξ hξ01
      calc
        (if Even j.1 then (1 - 2 * c)⁻¹ else (1 + 2 * c)⁻¹) *
            (|(deriv u ξ) ^ 2| * (1 / (N : ℝ)))
          ≤ W * (M * (1 / (N : ℝ))) :=
            mul_le_mul hw_le (mul_le_mul_of_nonneg_right hM' (by positivity))
              (by positivity) hW_pos.le
        _ = W * M / (N : ℝ) := by ring
    -- Pair estimate for each `k < m`
    let g : ℕ → ℝ := fun i =>
      if h : i < N - 1 then
        (u (centroid N ⟨i + 1, by omega⟩) - u (centroid N ⟨i, by omega⟩)) ^ 2 /
          (seed N ⟨i + 1, by omega⟩ - seed N ⟨i, by omega⟩)
      else 0
    have hdisc_sum : discEnergy N (fun j => u (centroid N j)) =
        ∑ i ∈ Finset.range (N - 1), g i := by
      dsimp only [discEnergy]
      rw [← Fin.sum_univ_eq_sum_range g (N - 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [g, j.isLt]
    have hpair_split : ∑ i ∈ Finset.range (2 * m), g i =
        ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
      clear * -
      induction m with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
    have hpair_bound : ∀ k ∈ Finset.range m,
        |(g (2 * k) + g (2 * k + 1)) -
          (1 / (1 - 4 * c ^ 2)) *
            ∫ y in ((2 * k : ℝ) / (N : ℝ))..(((2 * k + 2 : ℕ) : ℝ) / (N : ℝ)),
              (deriv u y) ^ 2| ≤ 3 * W * L / (N : ℝ) ^ 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk0 : 2 * k < N - 1 := by omega
      have hk1 : 2 * k + 1 < N - 1 := by omega
      set p := (2 * k : ℝ) / (N : ℝ)
      set q := ((2 * k + 2 : ℕ) : ℝ) / (N : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hqp : q - p = 2 / (N : ℝ) := by
        simp only [p, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hpq : p < q := by linarith [show (0 : ℝ) < 2 / (N : ℝ) by positivity]
      have hq1 : q ≤ 1 := by
        simp only [q]
        rw [div_le_one hNpos]
        exact_mod_cast (show 2 * k + 2 ≤ N by omega)
      have hge : g (2 * k) =
          (1 - 2 * c)⁻¹ *
            ((u (centroid N ⟨2 * k + 1, by omega⟩) - u (centroid N ⟨2 * k, by omega⟩)) ^ 2 /
              (centroid N ⟨2 * k + 1, by omega⟩ - centroid N ⟨2 * k, by omega⟩) ^ 2 *
              ((q - p) / 2)) := by
        have h := hterm_expr ⟨2 * k, hk0⟩
        have he : Even (2 * k) := ⟨k, by omega⟩
        simp only [g, hk0, ↓reduceDIte]
        rw [h]
        simp only [he, ↓reduceIte, hqp]
        ring
      have hgo : g (2 * k + 1) =
          (1 + 2 * c)⁻¹ *
            ((u (centroid N ⟨2 * k + 2, by omega⟩) - u (centroid N ⟨2 * k + 1, by omega⟩)) ^ 2 /
              (centroid N ⟨2 * k + 2, by omega⟩ - centroid N ⟨2 * k + 1, by omega⟩) ^ 2 *
              ((q - p) / 2)) := by
        have h := hterm_expr ⟨2 * k + 1, hk1⟩
        have ho : ¬ Even (2 * k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr ⟨k, by omega⟩
        simp only [g, hk1, ↓reduceDIte]
        rw [h]
        simp only [ho, ↓reduceIte, hqp]
        ring
      have hcoef : (1 / (1 - 4 * c ^ 2)) * ∫ y in p..q, (deriv u y) ^ 2 =
          (1 - 2 * c)⁻¹ * ((1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2) +
          (1 + 2 * c)⁻¹ * ((1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2) := by
        have : (1 / (1 - 4 * c ^ 2)) =
            (1 - 2 * c)⁻¹ * (1 / 2 : ℝ) + (1 + 2 * c)⁻¹ * (1 / 2 : ℝ) := by linarith [hw_sum]
        rw [this]; ring
      have he_est :
          |(u (centroid N ⟨2 * k + 1, by omega⟩) - u (centroid N ⟨2 * k, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 1, by omega⟩ - centroid N ⟨2 * k, by omega⟩) ^ 2 *
              ((q - p) / 2) -
            (1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2| ≤
            (1 / 2 : ℝ) * L * (3 / (N : ℝ)) * (q - p) := by
        refine abs_mvt_sq_sub_half_integral_le hu hL hlip ?_ ?_ ?_ hp0 hpq hq1 ?_
        · simp only [centroid]; positivity
        · simp only [centroid, Nat.cast_add, Nat.cast_one]
          exact div_lt_div_of_pos_right (by linarith) hNpos
        · simp only [centroid, Nat.cast_add, Nat.cast_one]
          rw [div_le_one hNpos]
          have : ((2 * k + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * k + 2 ≤ N by omega)
          push_cast at this ⊢; linarith
        · intro x hx y hy
          have hx1 : p ≤ x := by
            have : p ≤ centroid N ⟨2 * k, by omega⟩ := by
              simp only [p, centroid, Nat.cast_mul, Nat.cast_ofNat]
              exact div_le_div_of_nonneg_right (by linarith) hNpos.le
            exact this.trans hx.1
          have hx2 : x ≤ q := by
            have : centroid N ⟨2 * k + 1, by omega⟩ ≤ q := by
              simp only [q, centroid, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              exact div_le_div_of_nonneg_right (by linarith) hNpos.le
            exact hx.2.trans this
          have h23 : 2 / (N : ℝ) ≤ 3 / (N : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hNpos.le
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hqp, h23]
      have ho_est :
          |(u (centroid N ⟨2 * k + 2, by omega⟩) - u (centroid N ⟨2 * k + 1, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 2, by omega⟩ - centroid N ⟨2 * k + 1, by omega⟩) ^ 2 *
              ((q - p) / 2) -
            (1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2| ≤
            (1 / 2 : ℝ) * L * (3 / (N : ℝ)) * (q - p) := by
        refine abs_mvt_sq_sub_half_integral_le hu hL hlip ?_ ?_ ?_ hp0 hpq hq1 ?_
        · simp only [centroid]; positivity
        · simp only [centroid, Nat.cast_add, Nat.cast_one]
          exact div_lt_div_of_pos_right (by linarith) hNpos
        · simp only [centroid, Nat.cast_add, Nat.cast_ofNat]
          rw [div_le_one hNpos]
          have : ((2 * k + 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * k + 3 ≤ N by omega)
          push_cast at this ⊢; linarith
        · intro x hx y hy
          have hx1 : p ≤ x := by
            have : p ≤ centroid N ⟨2 * k + 1, by omega⟩ := by
              simp only [p, centroid, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              exact div_le_div_of_nonneg_right (by linarith) hNpos.le
            exact this.trans hx.1
          have hx2 : x ≤ p + 3 / (N : ℝ) := by
            have : centroid N ⟨2 * k + 2, by omega⟩ ≤ p + 3 / (N : ℝ) := by
              simp only [p, centroid, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
              rw [← add_div]
              exact div_le_div_of_nonneg_right (by linarith) hNpos.le
            exact hx.2.trans this
          have h23 : 2 / (N : ℝ) ≤ 3 / (N : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hNpos.le
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hqp, h23]
      rw [hge, hgo, hcoef]
      have hrearr :
          (1 - 2 * c)⁻¹ * ((u (centroid N ⟨2 * k + 1, by omega⟩) -
              u (centroid N ⟨2 * k, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 1, by omega⟩ - centroid N ⟨2 * k, by omega⟩) ^ 2 *
              ((q - p) / 2)) +
          (1 + 2 * c)⁻¹ * ((u (centroid N ⟨2 * k + 2, by omega⟩) -
              u (centroid N ⟨2 * k + 1, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 2, by omega⟩ - centroid N ⟨2 * k + 1, by omega⟩) ^ 2 *
              ((q - p) / 2)) -
          ((1 - 2 * c)⁻¹ * ((1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2) +
            (1 + 2 * c)⁻¹ * ((1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2)) =
          (1 - 2 * c)⁻¹ * ((u (centroid N ⟨2 * k + 1, by omega⟩) -
              u (centroid N ⟨2 * k, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 1, by omega⟩ - centroid N ⟨2 * k, by omega⟩) ^ 2 *
              ((q - p) / 2) - (1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2) +
          (1 + 2 * c)⁻¹ * ((u (centroid N ⟨2 * k + 2, by omega⟩) -
              u (centroid N ⟨2 * k + 1, by omega⟩)) ^ 2 /
            (centroid N ⟨2 * k + 2, by omega⟩ - centroid N ⟨2 * k + 1, by omega⟩) ^ 2 *
              ((q - p) / 2) - (1 / 2 : ℝ) * ∫ y in p..q, (deriv u y) ^ 2) := by ring
      rw [hrearr]
      calc
        _ ≤ |(1 - 2 * c)⁻¹ * _| + |(1 + 2 * c)⁻¹ * _| := abs_add_le _ _
        _ = (1 - 2 * c)⁻¹ * |_| + (1 + 2 * c)⁻¹ * |_| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr h1m2c), abs_of_pos (inv_pos.mpr h1p2c)]
        _ ≤ (1 - 2 * c)⁻¹ * ((1 / 2 : ℝ) * L * (3 / (N : ℝ)) * (q - p)) +
            (1 + 2 * c)⁻¹ * ((1 / 2 : ℝ) * L * (3 / (N : ℝ)) * (q - p)) :=
          add_le_add (mul_le_mul_of_nonneg_left he_est (by positivity))
            (mul_le_mul_of_nonneg_left ho_est (by positivity))
        _ = 3 * W * L / (N : ℝ) ^ 2 := by rw [hqp]; dsimp only [W]; ring
    -- Telescope the integral over `k ∈ range m`
    have hint_tele :
        ∑ k ∈ Finset.range m,
            ∫ y in ((2 * k : ℝ) / (N : ℝ))..(((2 * k + 2 : ℕ) : ℝ) / (N : ℝ)),
              (deriv u y) ^ 2 =
          ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2 := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := fun k : ℕ =>
        (2 * k : ℝ) / (N : ℝ)) (n := m) (f := fun y => (deriv u y) ^ 2)
        (fun k _ => hf_cont.intervalIntegrable _ _)
      have h0 : (2 * (0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
      rw [h0] at h
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      push_cast; ring
    have hsum_pair_err :
        |(∑ i ∈ Finset.range (2 * m), g i) -
          (1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2| ≤
          3 * W * L / (N : ℝ) := by
      rw [hpair_split, ← hint_tele, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ Finset.range m, _|
          ≤ ∑ k ∈ Finset.range m, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range m, (3 * W * L / (N : ℝ) ^ 2) :=
          Finset.sum_le_sum hpair_bound
        _ = (m : ℝ) * (3 * W * L / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (3 * W * L / (N : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show m ≤ N by omega)
        _ = 3 * W * L / (N : ℝ) := by field_simp [hNpos.ne']
    -- Tail discrete term (`2 * m ≤ i < N - 1`, at most 1 term)
    have htail_disc :
        |(∑ i ∈ Finset.range (N - 1), g i) - ∑ i ∈ Finset.range (2 * m), g i| ≤
          W * M / (N : ℝ) := by
      rcases Nat.eq_or_lt_of_le h2m_le with h_eq | h_lt
      · rw [h_eq, sub_self, abs_zero]; positivity
      · have h_eq : N - 1 = 2 * m + 1 := by omega
        rw [h_eq, Finset.sum_range_succ, add_sub_cancel_left]
        have hlt : 2 * m < N - 1 := by omega
        simp only [g, hlt, ↓reduceDIte]
        exact hterm_bound ⟨2 * m, hlt⟩
    -- Tail integral (`(2 * m) / N` to `1`, length `≤ 2 / N`)
    have htail_int :
        |((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..1, (deriv u y) ^ 2) -
          ((1 / (1 - 4 * c ^ 2)) *
            ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2)| ≤
          3 * W * M / (N : ℝ) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (0 : ℝ) ((2 * m : ℝ) / (N : ℝ)))
        (hf_cont.intervalIntegrable ((2 * m : ℝ) / (N : ℝ)) 1)
      rw [← mul_sub, ← hsplit, add_sub_cancel_left, abs_mul,
        abs_of_pos (one_div_pos.mpr h1m4c)]
      have hle1 : (2 * m : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast h2m_lt
      have hint_b : |∫ y in ((2 * m : ℝ) / (N : ℝ))..1, (deriv u y) ^ 2| ≤
          M * |1 - (2 * m : ℝ) / (N : ℝ)| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [Set.uIoc_of_le hle1] at hy
        rw [Real.norm_eq_abs]
        exact hbdd y ⟨(by positivity : (0 : ℝ) ≤ (2 * m : ℝ) / (N : ℝ)).trans hy.1.le, hy.2⟩
      have hlen : |1 - (2 * m : ℝ) / (N : ℝ)| ≤ 2 / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
        have h1 : (N : ℝ) - (2 * m : ℝ) ≤ 2 := by
          have : N ≤ 2 * m + 2 := by omega
          have : (N : ℝ) ≤ (2 * m : ℝ) + 2 := by exact_mod_cast this
          linarith
        calc
          1 - (2 * m : ℝ) / (N : ℝ) = ((N : ℝ) - (2 * m : ℝ)) / (N : ℝ) := by
            field_simp [hNpos.ne']
          _ ≤ 2 / (N : ℝ) := div_le_div_of_nonneg_right h1 hNpos.le
      have hcoef_le : 1 / (1 - 4 * c ^ 2) ≤ W := by linarith [hw_sum]
      calc
        1 / (1 - 4 * c ^ 2) * |∫ y in ((2 * m : ℝ) / (N : ℝ))..1, (deriv u y) ^ 2|
          ≤ W * (M * (2 / (N : ℝ))) :=
            mul_le_mul hcoef_le (hint_b.trans (mul_le_mul_of_nonneg_left hlen hM))
              (abs_nonneg _) hW_pos.le
        _ ≤ 3 * W * M / (N : ℝ) := by
          have : 0 ≤ W * M / (N : ℝ) := by positivity
          linarith [show W * (M * (2 / (N : ℝ))) = 2 * (W * M / (N : ℝ)) by ring,
            show 3 * W * M / (N : ℝ) = 3 * (W * M / (N : ℝ)) by ring]
    rw [hdisc_sum]
    have htri :
        |(∑ i ∈ Finset.range (N - 1), g i) -
            ((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..1, (deriv u y) ^ 2)| ≤
          |(∑ i ∈ Finset.range (N - 1), g i) - ∑ i ∈ Finset.range (2 * m), g i| +
          |(∑ i ∈ Finset.range (2 * m), g i) -
            ((1 / (1 - 4 * c ^ 2)) *
              ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2)| +
          |((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..1, (deriv u y) ^ 2) -
            ((1 / (1 - 4 * c ^ 2)) *
              ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2)| := by
      have h1 := abs_sub_le (∑ i ∈ Finset.range (N - 1), g i)
        (∑ i ∈ Finset.range (2 * m), g i)
        ((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..1, (deriv u y) ^ 2)
      have h2 := abs_sub_le (∑ i ∈ Finset.range (2 * m), g i)
        ((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), (deriv u y) ^ 2)
        ((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..1, (deriv u y) ^ 2)
      rw [abs_sub_comm ((1 / (1 - 4 * c ^ 2)) * ∫ y in (0 : ℝ)..((2 * m : ℝ) / (N : ℝ)), _)] at h2
      linarith
    have hsum_le : C₁ / (N : ℝ) = 3 * W * L / (N : ℝ) + W * M / (N : ℝ) + 3 * W * M / (N : ℝ) := by
      dsimp only [C₁]; ring
    linarith
  · -- Part 2: Pulled-back seed sampling converges to `∫_0^1 (u')²`
    set C₂ : ℝ := 2 * L + 2 * M
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := (tendsto_const_div_nat C₂).eventually
      (Metric.ball_mem_nhds 0 hε) |>.exists_forall_of_atTop
    refine ⟨max N₀ 2, fun N hN => ?_⟩
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_eps : C₂ / (N : ℝ) < ε := by
      have h := hN₀ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    rw [Real.dist_eq]
    have htele :
        ∑ j : Fin (N - 1),
            ∫ x in seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩..seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩,
              (deriv u x) ^ 2 =
          ∫ x in seed N ⟨0, by omega⟩..seed N ⟨N - 1, by omega⟩, (deriv u x) ^ 2 := by
      let a : ℕ → ℝ := fun k => if h : k < N then seed N ⟨k, h⟩ else 0
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (n := N - 1)
        (f := fun x => (deriv u x) ^ 2) (fun k _ => hf_cont.intervalIntegrable _ _)
      have hsum_eq :
          ∑ j : Fin (N - 1),
              ∫ x in seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩..
                seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩, (deriv u x) ^ 2 =
            ∑ k ∈ Finset.range (N - 1), ∫ x in a k..a (k + 1), (deriv u x) ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => ∫ x in a k..a (k + 1), (deriv u x) ^ 2) (N - 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : j.1 < N := Nat.lt_of_lt_pred j.2
        have h1 : j.1 + 1 < N := Nat.add_lt_of_lt_sub j.2
        simp only [a, h0, h1, ↓reduceDIte]
      rw [hsum_eq, h]
      have h0 : 0 < N := by omega
      have h1 : N - 1 < N := by omega
      simp only [a, h0, h1, ↓reduceDIte]
    have hmain_err :
        |discEnergy N (fun j => u (seed N j)) -
          ∫ x in seed N ⟨0, by omega⟩..seed N ⟨N - 1, by omega⟩, (deriv u x) ^ 2| ≤
          2 * L / (N : ℝ) := by
      rw [← htele]
      dsimp only [discEnergy]
      rw [← Finset.sum_sub_distrib]
      have hgap_sum :
          ∑ j : Fin (N - 1),
              (seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
                seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩) =
            seed N ⟨N - 1, by omega⟩ - seed N ⟨0, by omega⟩ := by
        let a : ℕ → ℝ := fun k => if h : k < N then seed N ⟨k, h⟩ else 0
        have h := Finset.sum_range_sub a (N - 1)
        have hsum_eq :
            ∑ j : Fin (N - 1),
                (seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
                  seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩) =
              ∑ k ∈ Finset.range (N - 1), (a (k + 1) - a k) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => a (k + 1) - a k) (N - 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h0 : j.1 < N := Nat.lt_of_lt_pred j.2
          have h1 : j.1 + 1 < N := Nat.add_lt_of_lt_sub j.2
          simp only [a, h0, h1, ↓reduceDIte]
        rw [hsum_eq, h]
        have h0 : 0 < N := by omega
        have h1 : N - 1 < N := by omega
        simp only [a, h0, h1, ↓reduceDIte]
      have hlen_le : seed N ⟨N - 1, by omega⟩ - seed N ⟨0, by omega⟩ ≤ 1 := by
        have hm0 : seed N ⟨0, by omega⟩ ∈ Icc (0 : ℝ) 1 := seed_mem_Icc hc0 hc1 hN2 ⟨0, by omega⟩
        have hm1 : seed N ⟨N - 1, by omega⟩ ∈ Icc (0 : ℝ) 1 :=
          seed_mem_Icc hc0 hc1 hN2 ⟨N - 1, by omega⟩
        linarith [hm0.1, hm1.2]
      calc
        |∑ j : Fin (N - 1), _|
          ≤ ∑ j : Fin (N - 1), |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (N - 1),
              L * (2 / (N : ℝ)) *
                (seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
                  seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set a := seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩
          set b := seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
          have hstep := seed_step (c := c) (N := N) j
          have hba_pos : 0 < b - a := by
            change 0 < seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
              seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩
            rw [hstep]
            split_ifs <;> positivity
          have hba_le : b - a ≤ 2 / (N : ℝ) := by
            change seed N ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
              seed N ⟨j.1, Nat.lt_of_lt_pred j.2⟩ ≤ 2 / (N : ℝ)
            rw [hstep]
            split_ifs <;> exact div_le_div_of_nonneg_right (by linarith) hNpos.le
          have ha_mem := seed_mem_Icc hc0 hc1 hN2 ⟨j.1, Nat.lt_of_lt_pred j.2⟩
          have hb_mem := seed_mem_Icc hc0 hc1 hN2 ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
          have hest := abs_sq_div_sub_integral_le hu hL hlip ha_mem.1 (sub_pos.mp hba_pos) hb_mem.2
          calc
            _ ≤ L * (b - a) ^ 2 := hest
            _ = L * (b - a) * (b - a) := by ring
            _ ≤ L * (2 / (N : ℝ)) * (b - a) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba_le hL) hba_pos.le
        _ = L * (2 / (N : ℝ)) * (seed N ⟨N - 1, by omega⟩ - seed N ⟨0, by omega⟩) := by
          rw [← Finset.mul_sum, hgap_sum]
        _ ≤ L * (2 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hlen_le (by positivity)
        _ = 2 * L / (N : ℝ) := by ring
    have hbdry_err :
        |(∫ x in seed N ⟨0, by omega⟩..seed N ⟨N - 1, by omega⟩, (deriv u x) ^ 2) -
          (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2)| ≤ 2 * M / (N : ℝ) := by
      set s0 := seed N ⟨0, by omega⟩
      set s1 := seed N ⟨N - 1, by omega⟩
      have hs0_mem := seed_mem_Icc hc0 hc1 hN2 ⟨0, by omega⟩
      have hs1_mem := seed_mem_Icc hc0 hc1 hN2 ⟨N - 1, by omega⟩
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (0 : ℝ) s0) (hf_cont.intervalIntegrable s0 s1)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (0 : ℝ) s1) (hf_cont.intervalIntegrable s1 1)
      have hdiff : (∫ x in s0..s1, (deriv u x) ^ 2) - (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) =
          -((∫ x in (0 : ℝ)..s0, (deriv u x) ^ 2) + (∫ x in s1..1, (deriv u x) ^ 2)) := by
        linarith
      rw [hdiff, abs_neg]
      have h0_est : |∫ x in (0 : ℝ)..s0, (deriv u x) ^ 2| ≤ M * s0 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (a := (0 : ℝ)) (b := s0) (f := fun x => (deriv u x) ^ 2) fun x hx => by
            rw [Set.uIoc_of_le hs0_mem.1] at hx
            rw [Real.norm_eq_abs]
            exact hbdd x ⟨hx.1.le, hx.2.trans hs0_mem.2⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0_mem.1] at h
        exact h
      have h1_est : |∫ x in s1..1, (deriv u x) ^ 2| ≤ M * (1 - s1) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (a := s1) (b := 1) (f := fun x => (deriv u x) ^ 2) fun x hx => by
            rw [Set.uIoc_of_le hs1_mem.2] at hx
            rw [Real.norm_eq_abs]
            exact hbdd x ⟨hs1_mem.1.trans hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs1_mem.2)] at h
        exact h
      have hs0_le : s0 ≤ 1 / (2 * (N : ℝ)) := by
        have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
        simp only [s0, seed, he0, ↓reduceIte, Nat.cast_zero, zero_add]
        have : (1 / 2 : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by ring
        linarith
      have h1s1_le : 1 - s1 ≤ 3 / (2 * (N : ℝ)) := by
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
        simp only [s1, seed, hcast]
        split_ifs
        · have : 1 - ((N : ℝ) - 1 + 1 / 2) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by
            field_simp [hNpos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · have : 1 - ((N : ℝ) - 1 + 1 / 2 - 2 * c) / (N : ℝ) =
              (1 + 4 * c) / (2 * (N : ℝ)) := by
            field_simp [hNpos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc
        |(∫ x in (0 : ℝ)..s0, (deriv u x) ^ 2) + (∫ x in s1..1, (deriv u x) ^ 2)|
          ≤ |∫ x in (0 : ℝ)..s0, (deriv u x) ^ 2| + |∫ x in s1..1, (deriv u x) ^ 2| :=
            abs_add_le _ _
        _ ≤ M * s0 + M * (1 - s1) := add_le_add h0_est h1_est
        _ = M * (s0 + (1 - s1)) := by ring
        _ ≤ M * (1 / (2 * (N : ℝ)) + 3 / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hs0_le h1s1_le) hM
        _ = 2 * M / (N : ℝ) := by ring
    have htri := abs_sub_le (discEnergy N (fun j => u (seed N j)))
      (∫ x in seed N ⟨0, by omega⟩..seed N ⟨N - 1, by omega⟩, (deriv u x) ^ 2)
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2)
    have hsum_le : C₂ / (N : ℝ) = 2 * L / (N : ℝ) + 2 * M / (N : ℝ) := by
      dsimp only [C₂]; ring
    linarith

end LaguerreLaplacian
