/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert--Schmidt Integral Operators and Compactness (`EXT-FA-3`)

This file discharges `EXT-FA-3` (`docs/EXTERNAL_THEOREMS.md`, Reed--Simon Vol. I,
Theorems VI.22 and VI.23, used in `lem:compactness` at `sections/fourestimates.tex:78-84`)
completely internally using pure Mathlib:

1. **Abstract Hilbert--Schmidt compactness (`isCompactOperator_of_hilbertBasis_summable`):**
   Any bounded linear operator `T : H →L[ℝ] H` on a real Hilbert space (separable or not)
   satisfying `Summable (fun i => ‖T (b i)‖ ^ 2)` for a `HilbertBasis` `b` is a norm-limit
   of finite-rank projections `T_s f = ∑ i ∈ s, ⟪b i, f⟫ • T (b i)` and hence compact.
2. **General `L²(μ × μ)` integral operators (`integralOp`, `integralOpLp`):**
   For any `SFinite` measure `μ` and square-integrable kernel `K ∈ L²(μ × μ)`, the integral
   operator `(T f)(x) = ∫ y, K (x, y) * f y ∂μ` is a bounded linear operator on `Lp ℝ 2 μ`
   with operator norm `‖T‖ ≤ ‖K‖_{L²(μ × μ)}`, Hilbert--Schmidt sum bounded by `‖K‖_{L²(μ × μ)}²`,
   and `IsCompactOperator T`.
3. **Bounded measurable kernels on finite measure spaces and finite-volume sets `Ω ⊆ ℝ^d`:**
   Specializations `boundedKernelOp` and `restrictKernelOp` (on `Lp ℝ 2 (volume.restrict Ω)`)
   matching `sections/fourestimates.tex:79-83`.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace LaguerreLaplacian.Analysis

/-! ### Abstract Hilbert--Schmidt compactness on any real Hilbert space -/

section AbstractHilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isCompactOperator_finset_sum_rankOne {ι : Type*} (b : HilbertBasis ι ℝ H)
    (T : H →L[ℝ] H) (s : Finset ι) :
    IsCompactOperator (∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i)) : H →L[ℝ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | insert a s ha ih =>
      have hrank1 : IsCompactOperator ((innerSL ℝ (b a)).smulRight (T (b a)) : H →L[ℝ] H) := by
        have h1 : IsCompactOperator (innerSL ℝ (b a) : H →L[ℝ] ℝ) :=
          isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (b a))
        have hcont : Continuous (fun c : ℝ => c • T (b a)) :=
          continuous_id.smul continuous_const
        convert h1.continuous_comp hcont using 1
        ext x
        rfl
      have hadd : IsCompactOperator
          (((innerSL ℝ (b a)).smulRight (T (b a)) +
            ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i)) : H →L[ℝ] H) : H → H) :=
        hrank1.add ih
      simpa [Finset.sum_insert ha] using hadd

/-- **Reed--Simon Theorem VI.22 (Hilbert--Schmidt operators are compact):**
If `T : H →L[ℝ] H` is a bounded linear operator on a real Hilbert space and `b` is a
`HilbertBasis` of `H` with `∑' i, ‖T (b i)‖ ^ 2 < ∞`, then `T` is a compact operator. -/
theorem isCompactOperator_of_hilbertBasis_summable {ι : Type*} (b : HilbertBasis ι ℝ H)
    (T : H →L[ℝ] H) (hsum : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    IsCompactOperator T := by
  classical
  let approx : Finset ι → H →L[ℝ] H :=
    fun s => ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i))
  let tail : Finset ι → ℝ :=
    fun s => (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2
  have hop_bound : ∀ s : Finset ι, ‖approx s - T‖ ≤ √(tail s) := by
    intro s
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    let g : H := f - ∑ i ∈ s, ⟪b i, f⟫ • b i
    have hdiff : (T - approx s) f = T g := by
      simp only [FunLike.coe_sub, Pi.sub_apply, approx,
        FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, g, map_sub, map_sum, map_smul]
    rw [hdiff]
    have hrepr_mem : ∀ i ∈ s, b.repr g i = 0 := by
      intro i hi
      rw [b.repr_apply_apply]
      have horth : ∀ j ∈ s, ⟪b i, b j⟫ = if i = j then 1 else 0 := fun j _ => by
        rw [orthonormal_iff_ite.mp b.orthonormal i j]
      simp only [g, inner_sub_right, inner_sum, real_inner_smul_right]
      have hsum_eq : ∑ j ∈ s, ⟪b j, f⟫ * ⟪b i, b j⟫ = ⟪b i, f⟫ := by
        calc
          ∑ j ∈ s, ⟪b j, f⟫ * ⟪b i, b j⟫
              = ∑ j ∈ s, (if i = j then ⟪b j, f⟫ else 0) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [horth j hj]
                split_ifs <;> ring
          _ = ⟪b i, f⟫ := by simp [hi]
      rw [hsum_eq, sub_self]
    have hrepr_not_mem : ∀ i ∉ s, b.repr g i = ⟪b i, f⟫ := by
      intro i hi
      rw [b.repr_apply_apply]
      simp only [g, inner_sub_right, inner_sum, real_inner_smul_right]
      have hsum_zero : ∑ j ∈ s, ⟪b j, f⟫ * ⟪b i, b j⟫ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        rw [b.orthonormal.2 hne, mul_zero]
      rw [hsum_zero, sub_zero]
    have hhasSum : Tendsto (fun t : Finset ι => ∑ i ∈ t, b.repr g i • T (b i))
        atTop (𝓝 (T g)) := by
      have h1 := (T.continuous.tendsto g).comp (b.hasSum_repr g)
      simpa only [SummationFilter.unconditional_filter, Function.comp_def, map_sum,
        map_smul] using h1
    have hnorm_tendsto : Tendsto (fun t : Finset ι => ‖∑ i ∈ t, b.repr g i • T (b i)‖)
        atTop (𝓝 ‖T g‖) :=
      (continuous_norm.tendsto (T g)).comp hhasSum
    refine le_of_tendsto hnorm_tendsto ?_
    refine (Filter.eventually_ge_atTop s).mono fun t hst => ?_
    have hsplit : ∑ i ∈ t, b.repr g i • T (b i) = ∑ i ∈ t \ s, ⟪b i, f⟫ • T (b i) := by
      rw [← Finset.sum_sdiff hst]
      have hzero_s : ∑ i ∈ s, b.repr g i • T (b i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hrepr_mem i hi, zero_smul]
      rw [hzero_s, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hrepr_not_mem i (Finset.mem_sdiff.mp hi).2]
    rw [hsplit]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (t \ s)
      (fun i => |⟪b i, f⟫|) (fun i => ‖T (b i)‖)
    have h1 : ∑ i ∈ t \ s, |⟪b i, f⟫| ^ 2 ≤ ‖f‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using b.orthonormal.sum_inner_products_le (s := t \ s) f
    have h2 : ∑ i ∈ t \ s, ‖T (b i)‖ ^ 2 ≤ tail s := by
      have hadd := Finset.sum_sdiff hst (f := fun i => ‖T (b i)‖ ^ 2)
      have hle := hsum.sum_le_tsum t fun _ _ => sq_nonneg _
      linarith
    calc
      ‖∑ i ∈ t \ s, ⟪b i, f⟫ • T (b i)‖
          ≤ ∑ i ∈ t \ s, ‖⟪b i, f⟫ • T (b i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ t \ s, |⟪b i, f⟫| * ‖T (b i)‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ √(∑ i ∈ t \ s, |⟪b i, f⟫| ^ 2) * √(∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) := hcs
      _ ≤ √(‖f‖ ^ 2) * √(tail s) := by
            refine mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = √(tail s) * ‖f‖ := by
            rw [Real.sqrt_sq (norm_nonneg f), mul_comm]
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' i, ‖T (b i)‖ ^ 2)).sub hsum.hasSum
    simpa only [tail, sub_self, SummationFilter.unconditional_filter] using h
  have hsqrt_tendsto : Tendsto (fun s => √(tail s)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp htail_tendsto
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have happrox_tendsto : Tendsto approx atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hop_bound hsqrt_tendsto
  exact isClosed_setOfPred_isCompactOperator.mem_of_tendsto happrox_tendsto
    (Eventually.of_forall (isCompactOperator_finset_sum_rankOne b T))

end AbstractHilbertSchmidt

/-! ### Hilbert--Schmidt integral operators on `Lp ℝ 2 μ` -/

section IntegralOperator

variable {α : Type*} [MeasurableSpace α]

private lemma norm_sq_eq_integral_sq (μ : Measure α) (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sq]

private lemma norm_toLp_sq_eq_integral_sq {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {g : β → ℝ} (hg : MemLp g 2 ν) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂ν := by
  rw [norm_sq_eq_integral_sq ν (hg.toLp g)]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private lemma memLp_prod_slice_ae (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ := by
  have hsq : Integrable (fun p => K p ^ 2) (μ.prod μ) := hK.integrable_sq
  have hsq_ae : ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) ^ 2) μ :=
    ((integrable_prod_iff hsq.aestronglyMeasurable).mp hsq).1
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, hsq_ae] with x hmeas hint
  exact (memLp_two_iff_integrable_sq hmeas).mpr hint

private lemma integrable_integral_sq_slice (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    Integrable (fun x => ∫ y, K (x, y) ^ 2 ∂μ) μ := by
  have hsq : Integrable (fun p => K p ^ 2) (μ.prod μ) := hK.integrable_sq
  have hint := ((integrable_prod_iff hsq.aestronglyMeasurable).mp hsq).2
  refine hint.congr (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

private lemma integral_integral_sq_eq_norm_sq (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) ∂μ = ‖hK.toLp K‖ ^ 2 := by
  rw [← integral_prod (fun p => K p ^ 2) hK.integrable_sq, norm_toLp_sq_eq_integral_sq]

private lemma integral_mul_eq_inner_toLp (μ : Measure α) {g : α → ℝ} (hg : MemLp g 2 μ)
    (f : Lp ℝ 2 μ) :
    ∫ y, g y * f y ∂μ = ⟪hg.toLp g, f⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [hy]
  simp [mul_comm]

private lemma memLp_integralOp_fun (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    MemLp (fun x => ∫ y, K (x, y) * f y ∂μ) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, K (x, y) * f y ∂μ) μ :=
    (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  rw [memLp_two_iff_integrable_sq hmeas]
  have hdom : Integrable (fun x => (∫ y, K (x, y) ^ 2 ∂μ) * ‖f‖ ^ 2) μ :=
    (integrable_integral_sq_slice μ hK).mul_const (‖f‖ ^ 2)
  refine hdom.mono' (hmeas.pow 2) ?_
  filter_upwards [memLp_prod_slice_ae μ hK] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), integral_mul_eq_inner_toLp μ hx f]
  have hcs : |⟪hx.toLp (fun y => K (x, y)), f⟫| ≤ ‖hx.toLp (fun y => K (x, y))‖ * ‖f‖ :=
    abs_real_inner_le_norm _ _
  calc
    ⟪hx.toLp (fun y => K (x, y)), f⟫ ^ 2
        = |⟪hx.toLp (fun y => K (x, y)), f⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖hx.toLp (fun y => K (x, y))‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖hx.toLp (fun y => K (x, y))‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ y, K (x, y) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
          rw [norm_toLp_sq_eq_integral_sq μ hx]

private lemma norm_integralOp_fun_le (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ‖(memLp_integralOp_fun μ hK f).toLp (fun x => ∫ y, K (x, y) * f y ∂μ)‖ ≤
      ‖hK.toLp K‖ * ‖f‖ := by
  have hsq_le : ‖(memLp_integralOp_fun μ hK f).toLp (fun x => ∫ y, K (x, y) * f y ∂μ)‖ ^ 2 ≤
      (‖hK.toLp K‖ * ‖f‖) ^ 2 := by
    rw [norm_toLp_sq_eq_integral_sq μ (memLp_integralOp_fun μ hK f)]
    have hbound_ae : ∀ᵐ x ∂μ,
        (∫ y, K (x, y) * f y ∂μ) ^ 2 ≤ (∫ y, K (x, y) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
      filter_upwards [memLp_prod_slice_ae μ hK] with x hx
      rw [integral_mul_eq_inner_toLp μ hx f]
      have hcs : |⟪hx.toLp (fun y => K (x, y)), f⟫| ≤ ‖hx.toLp (fun y => K (x, y))‖ * ‖f‖ :=
        abs_real_inner_le_norm _ _
      calc
        ⟪hx.toLp (fun y => K (x, y)), f⟫ ^ 2
            = |⟪hx.toLp (fun y => K (x, y)), f⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖hx.toLp (fun y => K (x, y))‖ * ‖f‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖hx.toLp (fun y => K (x, y))‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
        _ = (∫ y, K (x, y) ^ 2 ∂μ) * ‖f‖ ^ 2 := by
              rw [norm_toLp_sq_eq_integral_sq μ hx]
    calc
      ∫ x, (∫ y, K (x, y) * f y ∂μ) ^ 2 ∂μ
          ≤ ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) * ‖f‖ ^ 2 ∂μ :=
            integral_mono_ae (memLp_integralOp_fun μ hK f).integrable_sq
              ((integrable_integral_sq_slice μ hK).mul_const _) hbound_ae
      _ = (∫ x, ∫ y, K (x, y) ^ 2 ∂μ ∂μ) * ‖f‖ ^ 2 := integral_mul_const _ _
      _ = ‖hK.toLp K‖ ^ 2 * ‖f‖ ^ 2 := by rw [integral_integral_sq_eq_norm_sq μ hK]
      _ = (‖hK.toLp K‖ * ‖f‖) ^ 2 := (mul_pow _ _ 2).symm
  have h1 := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1

private noncomputable def integralOpLinear (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_integralOp_fun μ hK f).toLp (fun x => ∫ y, K (x, y) * f y ∂μ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_integralOp_fun μ hK (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_integralOp_fun μ hK f).toLp _) ((memLp_integralOp_fun μ hK g).toLp _),
      (memLp_integralOp_fun μ hK f).coeFn_toLp,
      (memLp_integralOp_fun μ hK g).coeFn_toLp,
      memLp_prod_slice_ae μ hK] with x hfg hadd hf hg hx
    rw [hfg, hadd, Pi.add_apply, hf, hg, integral_mul_eq_inner_toLp μ hx (f + g),
      integral_mul_eq_inner_toLp μ hx f, integral_mul_eq_inner_toLp μ hx g, inner_add_right]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_integralOp_fun μ hK (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_integralOp_fun μ hK f).toLp _),
      (memLp_integralOp_fun μ hK f).coeFn_toLp,
      memLp_prod_slice_ae μ hK] with x hcf hsmul hf hx
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf,
      integral_mul_eq_inner_toLp μ hx (c • f), integral_mul_eq_inner_toLp μ hx f,
      real_inner_smul_right]

/-- The Hilbert--Schmidt integral operator `(T f)(x) = ∫ y, K (x, y) * f y ∂μ` on `Lp ℝ 2 μ`
associated with a square-integrable kernel `K : α × α → ℝ` (`hK : MemLp K 2 (μ.prod μ)`). -/
@[no_expose]
noncomputable def integralOp (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (integralOpLinear μ hK).mkContinuous ‖hK.toLp K‖ (norm_integralOp_fun_le μ hK)

/-- Almost-everywhere pointwise representation of `integralOp`. -/
lemma integralOp_ae_eq (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    (integralOp μ hK f : α → ℝ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂μ :=
  (memLp_integralOp_fun μ hK f).coeFn_toLp

/-- Operator norm bound: `‖integralOp μ hK‖ ≤ ‖K‖_{L²(μ × μ)}`. -/
theorem norm_integralOp_le (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖integralOp μ hK‖ ≤ ‖hK.toLp K‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (norm_integralOp_fun_le μ hK)

/-- Operator norm bound in integral form: `‖integralOp μ hK‖ ≤ √(∫ p, K p ^ 2 ∂(μ.prod μ))`. -/
theorem norm_integralOp_le_sqrt_integral (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    ‖integralOp μ hK‖ ≤ √(∫ p, K p ^ 2 ∂(μ.prod μ)) := by
  calc
    ‖integralOp μ hK‖ ≤ ‖hK.toLp K‖ := norm_integralOp_le μ hK
    _ = √(‖hK.toLp K‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(∫ p, K p ^ 2 ∂(μ.prod μ)) := by rw [norm_toLp_sq_eq_integral_sq]

/-- Finite-sum Hilbert--Schmidt bound: for any `HilbertBasis` `b` of `Lp ℝ 2 μ` and any
`s : Finset ι`, `∑ i ∈ s, ‖integralOp μ hK (b i)‖ ^ 2 ≤ ‖K‖_{L²(μ × μ)} ^ 2`. -/
theorem hilbertSchmidt_sum_le (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ))
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (s : Finset ι) :
    ∑ i ∈ s, ‖integralOp μ hK (b i)‖ ^ 2 ≤ ‖hK.toLp K‖ ^ 2 := by
  have hint_each : ∀ i ∈ s, Integrable (fun x => (integralOp μ hK (b i) x) ^ 2) μ :=
    fun i _ => (Lp.memLp (integralOp μ hK (b i))).integrable_sq
  have hae_fin : ∀ᵐ x ∂μ, ∀ i ∈ s,
      integralOp μ hK (b i) x = ∫ y, K (x, y) * (b i) y ∂μ :=
    (Filter.eventually_all_finset s).mpr fun i _ => integralOp_ae_eq μ hK (b i)
  have hpointwise : ∀ᵐ x ∂μ,
      ∑ i ∈ s, (integralOp μ hK (b i) x) ^ 2 ≤ ∫ y, K (x, y) ^ 2 ∂μ := by
    filter_upwards [memLp_prod_slice_ae μ hK, hae_fin] with x hx hxi
    let kx : Lp ℝ 2 μ := hx.toLp (fun y => K (x, y))
    have hterm : ∑ i ∈ s, (integralOp μ hK (b i) x) ^ 2 = ∑ i ∈ s, ‖⟪b i, kx⟫‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hxi i hi, integral_mul_eq_inner_toLp μ hx (b i), real_inner_comm, Real.norm_eq_abs,
        sq_abs]
    rw [hterm, ← norm_toLp_sq_eq_integral_sq μ hx]
    exact b.orthonormal.sum_inner_products_le kx
  calc
    ∑ i ∈ s, ‖integralOp μ hK (b i)‖ ^ 2
        = ∑ i ∈ s, ∫ x, (integralOp μ hK (b i) x) ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun i _ => norm_sq_eq_integral_sq μ (integralOp μ hK (b i))
    _ = ∫ x, (∑ i ∈ s, (integralOp μ hK (b i) x) ^ 2) ∂μ := (integral_finsetSum s hint_each).symm
    _ ≤ ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) ∂μ :=
          integral_mono_ae (integrable_finsetSum s hint_each)
            (integrable_integral_sq_slice μ hK) hpointwise
    _ = ‖hK.toLp K‖ ^ 2 := integral_integral_sq_eq_norm_sq μ hK

/-- Summability of squared norms on any `HilbertBasis` of `Lp ℝ 2 μ`
(Reed--Simon Theorem VI.23). -/
theorem summable_norm_sq_integralOp (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ))
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    Summable (fun i => ‖integralOp μ hK (b i)‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (hilbertSchmidt_sum_le μ hK b)

/-- **Reed--Simon Theorems VI.22 and VI.23 (`EXT-FA-3`):**
Every integral operator on `Lp ℝ 2 μ` with square-integrable kernel `K ∈ L²(μ × μ)` is
Hilbert--Schmidt and hence compact. -/
theorem isCompactOperator_integralOp (μ : Measure α) [SFinite μ]
    {K : α × α → ℝ} (hK : MemLp K 2 (μ.prod μ)) :
    IsCompactOperator (integralOp μ hK) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  exact isCompactOperator_of_hilbertBasis_summable b (integralOp μ hK)
    (summable_norm_sq_integralOp μ hK b)

/-- Convenience wrapper for `integralOp` taking an `Lp ℝ 2 (μ.prod μ)` kernel directly. -/
noncomputable def integralOpLp (μ : Measure α) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  integralOp μ (Lp.memLp K)

lemma integralOpLp_ae_eq (μ : Measure α) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    (integralOpLp μ K f : α → ℝ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂μ :=
  integralOp_ae_eq μ (Lp.memLp K) f

theorem norm_integralOpLp_le (μ : Measure α) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) :
    ‖integralOpLp μ K‖ ≤ ‖K‖ := by
  simpa [integralOpLp, Lp.toLp_coeFn] using norm_integralOp_le μ (Lp.memLp K)

theorem isCompactOperator_integralOpLp (μ : Measure α) [SFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) :
    IsCompactOperator (integralOpLp μ K) :=
  isCompactOperator_integralOp μ (Lp.memLp K)

end IntegralOperator

/-! ### Bounded measurable kernels on finite measure spaces and finite-volume sets `Ω ⊆ ℝ^d` -/

section BoundedKernel

variable {α : Type*} [MeasurableSpace α]

/-- Any a.e.-bounded measurable kernel on a finite measure space is in `L²(μ × μ)`. -/
lemma memLp_two_prod_of_bound (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → α → ℝ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ} (hK_bound : ∀ᵐ p ∂(μ.prod μ), |K p.1 p.2| ≤ C) :
    MemLp (Function.uncurry K) 2 (μ.prod μ) :=
  MemLp.of_bound hK_meas C (hK_bound.mono fun ⟨x, y⟩ hp => by
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hp)

/-- The integral operator on `Lp ℝ 2 μ` associated with a bounded measurable kernel `K : α → α → ℝ`
on a finite measure space `(α, μ)`. -/
noncomputable def boundedKernelOp (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → α → ℝ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ} (hK_bound : ∀ᵐ p ∂(μ.prod μ), |K p.1 p.2| ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  integralOp μ (memLp_two_prod_of_bound μ hK_meas hK_bound)

lemma boundedKernelOp_ae_eq (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → α → ℝ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ} (hK_bound : ∀ᵐ p ∂(μ.prod μ), |K p.1 p.2| ≤ C) (f : Lp ℝ 2 μ) :
    (boundedKernelOp μ hK_meas hK_bound f : α → ℝ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ :=
  integralOp_ae_eq μ (memLp_two_prod_of_bound μ hK_meas hK_bound) f

theorem norm_boundedKernelOp_le (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → α → ℝ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ} (hC : 0 ≤ C) (hK_bound : ∀ᵐ p ∂(μ.prod μ), |K p.1 p.2| ≤ C) :
    ‖boundedKernelOp μ hK_meas hK_bound‖ ≤ C * μ.real Set.univ := by
  have hK := memLp_two_prod_of_bound μ hK_meas hK_bound
  have hint_le : ∫ p, (Function.uncurry K p) ^ 2 ∂(μ.prod μ) ≤ (C * μ.real Set.univ) ^ 2 := by
    have hsq_ae : ∀ᵐ p ∂(μ.prod μ), (Function.uncurry K p) ^ 2 ≤ C ^ 2 :=
      hK_bound.mono fun p hp => by
        change (K p.1 p.2) ^ 2 ≤ C ^ 2
        rw [← sq_abs (K p.1 p.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    calc
      ∫ p, (Function.uncurry K p) ^ 2 ∂(μ.prod μ)
          ≤ ∫ _p, C ^ 2 ∂(μ.prod μ) :=
            integral_mono_ae hK.integrable_sq (integrable_const (C ^ 2)) hsq_ae
      _ = (μ.prod μ).real Set.univ * C ^ 2 := by simp [integral_const]
      _ = (μ.real Set.univ * μ.real Set.univ) * C ^ 2 := by
            rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
              ← Measure.real_def]
      _ = (C * μ.real Set.univ) ^ 2 := by ring
  calc
    ‖boundedKernelOp μ hK_meas hK_bound‖
        ≤ √(∫ p, (Function.uncurry K p) ^ 2 ∂(μ.prod μ)) := norm_integralOp_le_sqrt_integral μ hK
    _ ≤ √((C * μ.real Set.univ) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = C * μ.real Set.univ := Real.sqrt_sq (mul_nonneg hC ENNReal.toReal_nonneg)

theorem isCompactOperator_boundedKernelOp (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → α → ℝ} (hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ} (hK_bound : ∀ᵐ p ∂(μ.prod μ), |K p.1 p.2| ≤ C) :
    IsCompactOperator (boundedKernelOp μ hK_meas hK_bound) :=
  isCompactOperator_integralOp μ (memLp_two_prod_of_bound μ hK_meas hK_bound)

/-- Specialization to a measurable finite-volume set `Ω ⊆ EuclideanSpace ℝ (Fin d)`
(`sections/fourestimates.tex:79-83`): a bounded measurable kernel on `Ω × Ω` belongs to
`L²((volume.restrict Ω) × (volume.restrict Ω))`. -/
lemma memLp_two_restrict_prod_of_bound {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    {C : ℝ} (hK_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, |K x y| ≤ C) :
    MemLp (Function.uncurry K) 2 ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin
  refine memLp_two_prod_of_bound (volume.restrict Ω) hK_meas (C := C) ?_
  rw [Measure.prod_restrict]
  exact ae_restrict_of_forall_mem (hΩ_meas.prod hΩ_meas) fun p hp => hK_bound p.1 hp.1 p.2 hp.2

/-- Integral operator `(A f)(x) = ∫ y in Ω, K x y * f y` on `Lp ℝ 2 (volume.restrict Ω)` for a
bounded measurable kernel `K` on a measurable finite-volume set `Ω ⊆ EuclideanSpace ℝ (Fin d)`
(`sections/fourestimates.tex:79-83`). -/
noncomputable def restrictKernelOp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    {C : ℝ} (hK_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, |K x y| ≤ C) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin
  integralOp (volume.restrict Ω)
    (memLp_two_restrict_prod_of_bound Ω hΩ_meas hΩ_fin hK_meas hK_bound)

lemma restrictKernelOp_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    {C : ℝ} (hK_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, |K x y| ≤ C)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (restrictKernelOp Ω hΩ_meas hΩ_fin hK_meas hK_bound f : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict Ω] fun x => ∫ y in Ω, K x y * f y := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin
  exact integralOp_ae_eq (volume.restrict Ω)
    (memLp_two_restrict_prod_of_bound Ω hΩ_meas hΩ_fin hK_meas hK_bound) f

theorem norm_restrictKernelOp_le {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    {C : ℝ} (hC : 0 ≤ C) (hK_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, |K x y| ≤ C) :
    ‖restrictKernelOp Ω hΩ_meas hΩ_fin hK_meas hK_bound‖ ≤ C * volume.real Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin
  have hae : ∀ᵐ p ∂((volume.restrict Ω).prod (volume.restrict Ω)), |K p.1 p.2| ≤ C := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (hΩ_meas.prod hΩ_meas) fun p hp => hK_bound p.1 hp.1 p.2 hp.2
  have h := norm_boundedKernelOp_le (volume.restrict Ω) hK_meas hC hae
  simpa [restrictKernelOp, boundedKernelOp, Measure.real_def, Measure.restrict_apply_univ] using h

/-- **Exact `lem:compactness` specialization (`sections/fourestimates.tex:79-83`, `EXT-FA-3`):**
Any integral operator with a bounded measurable kernel on a measurable finite-volume set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` is compact on `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem isCompactOperator_restrictKernelOp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Ω).prod (volume.restrict Ω)))
    {C : ℝ} (hK_bound : ∀ x ∈ Ω, ∀ y ∈ Ω, |K x y| ≤ C) :
    IsCompactOperator (restrictKernelOp Ω hΩ_meas hΩ_fin hK_meas hK_bound) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin
  exact isCompactOperator_integralOp (volume.restrict Ω)
    (memLp_two_restrict_prod_of_bound Ω hΩ_meas hΩ_fin hK_meas hK_bound)

end BoundedKernel

end LaguerreLaplacian.Analysis
