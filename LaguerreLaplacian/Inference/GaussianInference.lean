/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Gaussian Inference from Averaged Observations (`cor:gaussian-inference`)

This module formalizes Corollary `cor:gaussian-inference` (`sections/applications.tex`) of
*Limits of Laguerre graph Laplacians and transport derivatives*:
1. Part (i): uniform convergence on compact sets `K ⊆ D` of the negative log-likelihood `Φ_N`,
   its gradient `∇Φ_N`, and the Gauss--Newton information matrix `F_N`.
2. Part (ii): convergence of the exact tilted nonlinear posteriors `dπ_N ∝ e^{-Φ_N} dπ_0` in
   total variation and Hellinger distance for any Borel probability prior `π_0` supported on `D`
   (`π_0 Dᶜ = 0`), without requiring compact support.
3. Part (iii): exact Gaussian posterior formula `N(θ̂, C)` for the linearised (affine)
   observation model, convergence of the discrete posterior means `θ̂_N → θ̂` and covariances
   `C_N → C` along any convergent sequence of reference points `θbar_N → θbar` in `D`, and total
   variation and Hellinger convergence `N(θ̂_N, C_N) → N(θ̂, C)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace LaguerreLaplacian

section GaussianInference

/-- Negative log-likelihood `Φ(θ) = ½ (S(θ) - y)ᵀ Γ⁻¹ (S(θ) - y)` up to an additive constant,
for noise covariance `Γ`, observed data `y`, and observation map `S`. -/
noncomputable def negLogLikelihood {r q : ℕ}
    (Γ : Matrix (Fin q) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin q))
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * (WithLp.ofLp (S θ - y) ⬝ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (S θ - y)))

/-- Jacobian matrix `J(θ) = DS(θ) ∈ ℝ^{q × r}` of an observation map `S : ℝ^r → ℝ^q`
in the standard Euclidean bases. -/
noncomputable def jacobianMatrix {r q : ℕ}
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin r)) : Matrix (Fin q) (Fin r) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ S θ).toLinearMap

/-- Gauss--Newton information matrix `F(θ) = J(θ)ᵀ Γ⁻¹ J(θ)` associated with
noise covariance `Γ` and observation map `S`. -/
noncomputable def gaussNewtonMatrix {r q : ℕ}
    (Γ : Matrix (Fin q) (Fin q) ℝ)
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  (jacobianMatrix S θ)ᵀ * Γ⁻¹ * jacobianMatrix S θ

/-- Canonical Hellinger distance between two measures `μ` and `ν`, defined via their
Radon--Nikodym derivatives with respect to the dominating measure `μ + ν`:
`H(μ, ν) = √(½ ∫ (√(dμ/d(μ+ν)) - √(dν/d(μ+ν)))² d(μ+ν))`. -/
noncomputable def hellingerDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) *
    ∫ x, (Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
          Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2 ∂(μ + ν))

/-- Affine (linearised) observation model `θ ↦ S(θbar) + DS(θbar)(θ - θbar)` around a reference
parameter `θbar`. -/
noncomputable def affineObservationModel {r q : ℕ}
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θbar θ : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin q) :=
  S θbar + fderiv ℝ S θbar (θ - θbar)

/-- Posterior covariance matrix `C = (C₀⁻¹ + Jᵀ Γ⁻¹ J)⁻¹` in the affine Gaussian observation
model with prior covariance `C₀`, noise covariance `Γ`, and Jacobian `J`. -/
noncomputable def affinePosteriorCov {r q : ℕ}
    (C₀ : Matrix (Fin r) (Fin r) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (J : Matrix (Fin q) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (C₀⁻¹ + Jᵀ * Γ⁻¹ * J)⁻¹

/-- Posterior mean `θ̂ = C [C₀⁻¹ θ₀ + Jᵀ Γ⁻¹ (y - s + J θbar)]` in the affine Gaussian observation
model with prior `N(θ₀, C₀)`, noise covariance `Γ`, reference parameter `θbar`, observation value
`s = S(θbar)`, Jacobian `J = DS(θbar)`, and data `y`. -/
noncomputable def affinePosteriorMean {r q : ℕ}
    (C₀ : Matrix (Fin r) (Fin r) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (θ₀ θbar : EuclideanSpace ℝ (Fin r)) (y s : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin r) ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 <|
    affinePosteriorCov C₀ Γ J *ᵥ
      (C₀⁻¹ *ᵥ WithLp.ofLp θ₀ +
        (Jᵀ * Γ⁻¹) *ᵥ (WithLp.ofLp y - WithLp.ofLp s + J *ᵥ WithLp.ofLp θbar))

/-!
### Section 1: Uniform Convergence of `Φ_N`, `∇Φ_N`, and `F_N` (Part (i))
-/

private lemma mulVec_dotProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma tendstoUniformlyOn_prodMk_same
    {α β γ ι : Type*} [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {p : Filter ι} {F : ι → α → β} {f : α → β} {G : ι → α → γ} {g : α → γ} {K : Set α}
    (hF : TendstoUniformlyOn F f p K) (hG : TendstoUniformlyOn G g p K) :
    TendstoUniformlyOn (fun i x ↦ (F i x, G i x)) (fun x ↦ (f x, g x)) p K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with i hFi hGi x hx
  exact max_lt (hFi x hx) (hGi x hx)

private lemma tendstoUniformlyOn_comp_of_continuous
    {α β γ ι : Type*} [TopologicalSpace α] [MetricSpace β] [ProperSpace β] [UniformSpace γ]
    {p : Filter ι} {F : ι → α → β} {f : α → β} {K : Set α}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hF : TendstoUniformlyOn F f p K)
    {g : β → γ} (hg : Continuous g) :
    TendstoUniformlyOn (fun i x ↦ g (F i x)) (fun x ↦ g (f x)) p K := by
  let S : Set β := Metric.cthickening 1 (f '' K)
  have hS_cpt : IsCompact S := (hK.image_of_continuousOn hf).cthickening
  have hg_uc : UniformContinuousOn g S := hS_cpt.uniformContinuousOn_of_continuous hg.continuousOn
  have hfS : ∀ x ∈ K, f x ∈ S := fun x hx ↦
    Metric.mem_cthickening_of_dist_le (f x) (f x) 1 (f '' K) (mem_image_of_mem f hx) (by simp)
  have hFS : ∀ᶠ i in p, ∀ x ∈ K, F i x ∈ S := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF) 1 one_pos] with i hi x hx
    exact Metric.mem_cthickening_of_dist_le (F i x) (f x) 1 (f '' K) (mem_image_of_mem f hx)
      (by simpa [dist_comm] using (hi x hx).le)
  exact hg_uc.comp_tendstoUniformlyOn_eventually hFS hfS hF

private lemma negLogLikelihood_eq_inner {r q : ℕ}
    (Γ : Matrix (Fin q) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin q))
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin r)) :
    negLogLikelihood Γ y S θ =
      (1 / 2 : ℝ) * ⟪S θ - y, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (S θ - y)⟫ := by
  rw [negLogLikelihood, Matrix.inner_toEuclideanCLM]

private lemma negLogLikelihood_nonneg {r q : ℕ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin q))
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin r)) :
    0 ≤ negLogLikelihood Γ y S θ := by
  unfold negLogLikelihood
  refine mul_nonneg (by norm_num) ?_
  simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp (S θ - y))

private lemma toEuclideanLin_jacobianMatrix {r q : ℕ}
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (θ v : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (jacobianMatrix S θ) v = fderiv ℝ S θ v := by
  have h := Matrix.toEuclideanLin.apply_symm_apply (fderiv ℝ S θ).toLinearMap
  exact congrArg (fun L ↦ L v) h

private lemma gradient_negLogLikelihood_eq {r q : ℕ}
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin q))
    {S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin r)} (hS : DifferentiableAt ℝ S θ) :
    gradient (negLogLikelihood Γ y S) θ =
      WithLp.toLp 2 ((jacobianMatrix S θ)ᵀ *ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (S θ - y))) := by
  have hEq : negLogLikelihood Γ y S =
      fun x ↦ (1 / 2 : ℝ) * ⟪S x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (S x - y)⟫ := by
    ext x; exact negLogLikelihood_eq_inner Γ y S x
  rw [hEq]
  let A : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹
  have hsub : HasFDerivAt (fun x ↦ S x - y) (fderiv ℝ S θ) θ :=
    hS.hasFDerivAt.sub_const y
  have hAsub : HasFDerivAt (fun x ↦ A (S x - y)) (A.comp (fderiv ℝ S θ)) θ :=
    A.hasFDerivAt.comp θ hsub
  have hinner := hsub.inner ℝ hAsub
  have hmul := hinner.const_mul (1 / 2 : ℝ)
  set gvec : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 ((jacobianMatrix S θ)ᵀ *ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (S θ - y)))
  have hΓinv_symm : Γ⁻¹ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
  have hgrad : HasGradientAt (fun x ↦ (1 / 2 : ℝ) * ⟪S x - y, A (S x - y)⟫) gvec θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hmul using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
    have hsymm : ⟪S θ - y, A (fderiv ℝ S θ v)⟫ = ⟪A (S θ - y), fderiv ℝ S θ v⟫ := by
      rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM]
      rw [dotProduct_comm, mulVec_dotProduct, hΓinv_symm, dotProduct_comm]
    have hinner_g : ⟪gvec, v⟫ = ⟪A (S θ - y), fderiv ℝ S θ v⟫ := by
      have hJ : WithLp.ofLp (fderiv ℝ S θ v) = jacobianMatrix S θ *ᵥ WithLp.ofLp v := by
        rw [← toEuclideanLin_jacobianMatrix S θ v]
        rfl
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have h1 : ∑ i, WithLp.ofLp v i * WithLp.ofLp gvec i =
          WithLp.ofLp v ⬝ᵥ ((jacobianMatrix S θ)ᵀ *ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (S θ - y))) := rfl
      have h2 : ∑ i, WithLp.ofLp (fderiv ℝ S θ v) i * WithLp.ofLp (A (S θ - y)) i =
          (jacobianMatrix S θ *ᵥ WithLp.ofLp v) ⬝ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (S θ - y)) := by
        rw [hJ]; rfl
      rw [h1, h2, mulVec_dotProduct]
    rw [hsymm, hinner_g, real_inner_comm (fderiv ℝ S θ v)]
    ring
  exact hgrad.gradient

private lemma continuous_toMatrix_fderiv {r q : ℕ} :
    Continuous (fun L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q) ↦
      Matrix.toEuclideanLin.symm L.toLinearMap) := by
  let φ : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) →ₗ[ℝ]
      Matrix (Fin q) (Fin r) ℝ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  exact φ.continuous_of_finiteDimensional

private lemma gaussian_inference_uniform
    {r q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {S_N : ℕ → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    (hS : ContDiffOn ℝ 1 S D)
    (hSN : ∀ N, ContDiffOn ℝ 1 (S_N N) D)
    (hconv : ∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn S_N S atTop K ∧
      TendstoUniformlyOn (fun N θ ↦ fderiv ℝ (S_N N) θ) (fderiv ℝ S) atTop K)
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK : IsCompact K) (hKD : K ⊆ D) :
    TendstoUniformlyOn (fun N ↦ negLogLikelihood Γ y (S_N N))
      (negLogLikelihood Γ y S) atTop K ∧
    TendstoUniformlyOn (fun N ↦ gradient (negLogLikelihood Γ y (S_N N)))
      (gradient (negLogLikelihood Γ y S)) atTop K ∧
    TendstoUniformlyOn (fun N ↦ gaussNewtonMatrix Γ (S_N N))
      (gaussNewtonMatrix Γ S) atTop K := by
  obtain ⟨hconvS, hconvDS⟩ := hconv K hK hKD
  have hS_cont : ContinuousOn S K := hS.continuousOn.mono hKD
  have hDS_cont : ContinuousOn (fderiv ℝ S) K :=
    (hS.continuousOn_fderiv_of_isOpen hD le_rfl).mono hKD
  refine ⟨?_, ?_, ?_⟩
  · -- Uniform convergence of `Φ_N`
    let gΦ : EuclideanSpace ℝ (Fin q) → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ⟪u - y, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (u - y)⟫
    have hgΦ : Continuous gΦ := by
      refine continuous_const.mul (Continuous.inner (continuous_id.sub continuous_const) ?_)
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹).continuous.comp
        (continuous_id.sub continuous_const)
    have h := tendstoUniformlyOn_comp_of_continuous hK hS_cont hconvS hgΦ
    refine (h.congr (Eventually.of_forall fun N θ _ ↦
      (negLogLikelihood_eq_inner Γ y (S_N N) θ).symm)).congr_right fun θ _ ↦
      (negLogLikelihood_eq_inner Γ y S θ).symm
  · -- Uniform convergence of `∇Φ_N`
    let gGrad : EuclideanSpace ℝ (Fin q) ×
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) →
        EuclideanSpace ℝ (Fin r) :=
      fun p ↦ WithLp.toLp 2
        ((Matrix.toEuclideanLin.symm p.2.toLinearMap)ᵀ *ᵥ (Γ⁻¹ *ᵥ WithLp.ofLp (p.1 - y)))
    have hgGrad : Continuous gGrad := by
      have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin q) ×
          (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) ↦
          (Matrix.toEuclideanLin.symm p.2.toLinearMap)ᵀ) :=
        (continuous_toMatrix_fderiv.comp continuous_snd).matrix_transpose
      have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin q) ×
          (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) ↦
          Γ⁻¹ *ᵥ WithLp.ofLp (p.1 - y)) :=
        continuous_const.matrix_mulVec
          ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.sub continuous_const))
      exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec h2)
    have hpair_cont : ContinuousOn (fun θ ↦ (S θ, fderiv ℝ S θ)) K := hS_cont.prodMk hDS_cont
    have hpair_conv : TendstoUniformlyOn (fun N θ ↦ (S_N N θ, fderiv ℝ (S_N N) θ))
        (fun θ ↦ (S θ, fderiv ℝ S θ)) atTop K := tendstoUniformlyOn_prodMk_same hconvS hconvDS
    have hcomp := tendstoUniformlyOn_comp_of_continuous hK hpair_cont hpair_conv hgGrad
    have hdiffS : ∀ θ ∈ K, DifferentiableAt ℝ S θ := fun θ hθ ↦
      (hS.differentiableOn one_ne_zero θ (hKD hθ)).differentiableAt (hD.mem_nhds (hKD hθ))
    have hdiffSN : ∀ N, ∀ θ ∈ K, DifferentiableAt ℝ (S_N N) θ := fun N θ hθ ↦
      ((hSN N).differentiableOn one_ne_zero θ (hKD hθ)).differentiableAt (hD.mem_nhds (hKD hθ))
    refine (hcomp.congr ?_).congr_right ?_
    · exact Eventually.of_forall fun N θ hθ ↦
        (gradient_negLogLikelihood_eq hΓ y (hdiffSN N θ hθ)).symm
    · exact fun θ hθ ↦ (gradient_negLogLikelihood_eq hΓ y (hdiffS θ hθ)).symm
  · -- Uniform convergence of `F_N`
    let gF : (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) →
        Matrix (Fin r) (Fin r) ℝ :=
      fun L ↦ (Matrix.toEuclideanLin.symm L.toLinearMap)ᵀ * Γ⁻¹ *
        Matrix.toEuclideanLin.symm L.toLinearMap
    have hgF : Continuous gF :=
      ((continuous_toMatrix_fderiv.matrix_transpose).matrix_mul continuous_const).matrix_mul
        continuous_toMatrix_fderiv
    exact tendstoUniformlyOn_comp_of_continuous hK hDS_cont hconvDS hgF

/-!
### Section 2: Total Variation and Hellinger Convergence of Nonlinear Posteriors (Part (ii))
-/

private lemma withDensity_le_of_ae_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    μ.withDensity f ≤ μ.withDensity g := by
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [withDensity_apply f ht, withDensity_apply g ht]
  exact lintegral_mono_ae (ae_restrict_of_ae h)

private lemma tvDist_withDensity_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Integrable f μ) (hg : Integrable g μ) :
    tvDist (μ.withDensity f) (μ.withDensity g) = ∫ x, |(f x).toReal - (g x).toReal| ∂μ := by
  have hf_lt : ∫⁻ x, f x ∂μ ≠ ∞ := hf.hasFiniteIntegral.ne
  have hg_lt : ∫⁻ x, g x ∂μ ≠ ∞ := hg.hasFiniteIntegral.ne
  have : IsFiniteMeasure (μ.withDensity f) := isFiniteMeasure_withDensity hf_lt
  have : IsFiniteMeasure (μ.withDensity g) := isFiniteMeasure_withDensity hg_lt
  have hf_ae : ∀ᵐ x ∂μ, f x < ∞ := ae_lt_top' hf.aemeasurable hf_lt
  have hg_ae : ∀ᵐ x ∂μ, g x < ∞ := ae_lt_top' hg.aemeasurable hg_lt
  let f' := hf.aemeasurable.mk f
  let g' := hg.aemeasurable.mk g
  let s : Set α := {x | f' x ≤ g' x}
  have hs : MeasurableSet s :=
    measurableSet_le hf.aemeasurable.measurable_mk hg.aemeasurable.measurable_mk
  have hle_s : (μ.withDensity f).restrict s ≤ (μ.withDensity g).restrict s := by
    rw [restrict_withDensity hs, restrict_withDensity hs]
    refine withDensity_le_of_ae_le ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hf.aemeasurable.ae_eq_mk,
      ae_restrict_of_ae hg.aemeasurable.ae_eq_mk] with x hxs hxf hxg
    rwa [hxf, hxg]
  have hle_sc : (μ.withDensity g).restrict sᶜ ≤ (μ.withDensity f).restrict sᶜ := by
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    refine withDensity_le_of_ae_le ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hf.aemeasurable.ae_eq_mk,
      ae_restrict_of_ae hg.aemeasurable.ae_eq_mk] with x hxsc hxf hxg
    rw [hxf, hxg]
    exact le_of_not_ge hxsc
  have htv_split :=
    (tvDist_restrict_add_compl (μ := μ.withDensity f) (ν := μ.withDensity g) hs).symm
  rw [htv_split, tvDist_of_le hle_s, tvDist_comm ((μ.withDensity f).restrict sᶜ),
    tvDist_of_le hle_sc]
  have hf_s : ((μ.withDensity f).restrict s).real Set.univ = ∫ x in s, (f x).toReal ∂μ := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact withDensity_real_apply_eq_integral hf.aemeasurable.restrict
      (hf_ae.mono fun _ h _ ↦ h) hs.nullMeasurableSet
  have hg_s : ((μ.withDensity g).restrict s).real Set.univ = ∫ x in s, (g x).toReal ∂μ := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact withDensity_real_apply_eq_integral hg.aemeasurable.restrict
      (hg_ae.mono fun _ h _ ↦ h) hs.nullMeasurableSet
  have hf_sc : ((μ.withDensity f).restrict sᶜ).real Set.univ = ∫ x in sᶜ, (f x).toReal ∂μ := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact withDensity_real_apply_eq_integral hf.aemeasurable.restrict
      (hf_ae.mono fun _ h _ ↦ h) hs.compl.nullMeasurableSet
  have hg_sc : ((μ.withDensity g).restrict sᶜ).real Set.univ = ∫ x in sᶜ, (g x).toReal ∂μ := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact withDensity_real_apply_eq_integral hg.aemeasurable.restrict
      (hg_ae.mono fun _ h _ ↦ h) hs.compl.nullMeasurableSet
  rw [hf_s, hg_s, hf_sc, hg_sc]
  have hf_int : Integrable (fun x ↦ (f x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf_lt
  have hg_int : Integrable (fun x ↦ (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable hg_lt
  rw [← integral_sub hg_int.integrableOn hf_int.integrableOn,
    ← integral_sub hf_int.integrableOn hg_int.integrableOn]
  have h1 : ∫ x in s, (g x).toReal - (f x).toReal ∂μ =
      ∫ x in s, |(f x).toReal - (g x).toReal| ∂μ := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hf_ae, hg_ae, hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk]
      with x hfx hgx hfm hgm hxs
    have hfg : f x ≤ g x := by rwa [hfm, hgm]
    have hle : (f x).toReal ≤ (g x).toReal := ENNReal.toReal_mono hgx.ne hfg
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h2 : ∫ x in sᶜ, (f x).toReal - (g x).toReal ∂μ =
      ∫ x in sᶜ, |(f x).toReal - (g x).toReal| ∂μ := by
    refine setIntegral_congr_ae hs.compl ?_
    filter_upwards [hf_ae, hg_ae, hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk]
      with x hfx hgx hfm hgm hxsc
    have hgf : g x ≤ f x := by
      rw [hfm, hgm]
      exact le_of_not_ge hxsc
    have hle : (g x).toReal ≤ (f x).toReal := ENNReal.toReal_mono hfx.ne hgf
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [h1, h2]
  exact integral_add_compl hs (hf_int.sub hg_int).abs

private lemma sq_sqrt_sub_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hle : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc (Real.sqrt a - Real.sqrt b) ^ 2
      = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
        rw [← sq_abs, sq]
    _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    _ = |a - b| := by rw [hdiff]

private lemma hellingerDist_le_sqrt_half_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerDist μ ν ≤ Real.sqrt ((1 / 2 : ℝ) * tvDist μ ν) := by
  unfold hellingerDist
  apply Real.sqrt_le_sqrt
  have hμ_ac : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν_ac : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμ_eq : (μ + ν).withDensity (μ.rnDeriv (μ + ν)) = μ := μ.withDensity_rnDeriv_eq (μ + ν) hμ_ac
  have hν_eq : (μ + ν).withDensity (ν.rnDeriv (μ + ν)) = ν := ν.withDensity_rnDeriv_eq (μ + ν) hν_ac
  have htv : tvDist μ ν =
      ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
    calc tvDist μ ν
        = tvDist ((μ + ν).withDensity (μ.rnDeriv (μ + ν)))
            ((μ + ν).withDensity (ν.rnDeriv (μ + ν))) := by rw [hμ_eq, hν_eq]
      _ = ∫ x, |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) :=
          tvDist_withDensity_eq_integral Measure.integrable_rnDeriv Measure.integrable_rnDeriv
  rw [htv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h_meas : AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2) (μ + ν) := by
    have hm1 := (Measure.measurable_rnDeriv μ (μ + ν)).ennreal_toReal
    have hm2 := (Measure.measurable_rnDeriv ν (μ + ν)).ennreal_toReal
    exact (((Real.continuous_sqrt.measurable.comp hm1).sub
      (Real.continuous_sqrt.measurable.comp hm2)).pow_const 2).aestronglyMeasurable
  have h_int_rhs : Integrable
      (fun x ↦ |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal|) (μ + ν) :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  have h_int_lhs : Integrable
      (fun x ↦ (Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
        Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2) (μ + ν) := by
    refine Integrable.mono' h_int_rhs h_meas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_sqrt_sub_le_abs ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact integral_mono h_int_lhs h_int_rhs fun x ↦
    sq_sqrt_sub_le_abs ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Scheffé's lemma: nonnegative integrable densities with matching total integral that converge
almost everywhere converge in `L¹`. -/
private lemma tendsto_integral_abs_sub_of_nonneg_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p_N : ℕ → α → ℝ} {p : α → ℝ}
    (hpN_nn : ∀ N x, 0 ≤ p_N N x) (hp_nn : ∀ x, 0 ≤ p x)
    (hpN_int : ∀ N, Integrable (p_N N) μ) (hp_int : Integrable p μ)
    (hInt_eq : ∀ N, ∫ x, p_N N x ∂μ = ∫ x, p x ∂μ)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun N ↦ p_N N x) atTop (𝓝 (p x))) :
    Tendsto (fun N ↦ ∫ x, |p_N N x - p x| ∂μ) atTop (𝓝 0) := by
  let g_N : ℕ → α → ℝ := fun N x ↦ max (p x - p_N N x) 0
  have hg_meas : ∀ N, AEStronglyMeasurable (g_N N) μ := fun N ↦
    (hp_int.aestronglyMeasurable.sub (hpN_int N).aestronglyMeasurable).sup
      aestronglyMeasurable_const
  have hg_bound : ∀ N, ∀ᵐ x ∂μ, ‖g_N N x‖ ≤ p x := fun N ↦ ae_of_all _ fun x ↦ by
    have hnn : 0 ≤ g_N N x := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    exact max_le (sub_le_self _ (hpN_nn N x)) (hp_nn x)
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ g_N N x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpt] with x hx
    have hsub : Tendsto (fun N ↦ p x - p_N N x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := p x)).sub hx
    simpa [g_N] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hg_tend : Tendsto (fun N ↦ ∫ x, g_N N x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence p hg_meas hp_int hg_bound hg_lim
  have hg_int : ∀ N, Integrable (g_N N) μ := fun N ↦ hp_int.mono' (hg_meas N) (hg_bound N)
  have h2_tend : Tendsto (fun N ↦ 2 * ∫ x, g_N N x ∂μ) atTop (𝓝 0) := by
    simpa using hg_tend.const_mul (2 : ℝ)
  refine h2_tend.congr fun N ↦ ?_
  have habs : ∀ x, |p_N N x - p x| = (p_N N x - p x) + 2 * g_N N x := fun x ↦ by
    dsimp only [g_N]
    by_cases h : p_N N x ≤ p x
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), max_eq_right (sub_nonpos.mpr h')]; ring
  calc 2 * ∫ x, g_N N x ∂μ
      = ((∫ x, p_N N x ∂μ) - (∫ x, p x ∂μ)) + 2 * ∫ x, g_N N x ∂μ := by rw [hInt_eq N]; ring
    _ = (∫ x, (p_N N x - p x) ∂μ) + ∫ x, 2 * g_N N x ∂μ := by
        rw [integral_sub (hpN_int N) hp_int, integral_const_mul]
    _ = ∫ x, ((p_N N x - p x) + 2 * g_N N x) ∂μ :=
        (integral_add ((hpN_int N).sub hp_int) ((hg_int N).const_mul 2)).symm
    _ = ∫ x, |p_N N x - p x| ∂μ := by simp_rw [habs]

private lemma gaussian_inference_nonlinear_posteriors
    {r q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {S_N : ℕ → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    (hS : ContDiffOn ℝ 1 S D)
    (hSN : ∀ N, ContDiffOn ℝ 1 (S_N N) D)
    (hconvS_pt : ∀ θ ∈ D, Tendsto (fun N ↦ S_N N θ) atTop (𝓝 (S θ)))
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (π₀ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure π₀]
    (hπ₀ : π₀ Dᶜ = 0) :
    Tendsto (fun N ↦
      tvDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
        (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0) ∧
    Tendsto (fun N ↦
      hellingerDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
        (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0) := by
  let Φ := negLogLikelihood Γ y S
  let Φ_N := fun N ↦ negLogLikelihood Γ y (S_N N)
  let gΦ : EuclideanSpace ℝ (Fin q) → ℝ :=
    fun u ↦ (1 / 2 : ℝ) * ⟪u - y, Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (u - y)⟫
  have hgΦ : Continuous gΦ := by
    refine continuous_const.mul (Continuous.inner (continuous_id.sub continuous_const) ?_)
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹).continuous.comp
      (continuous_id.sub continuous_const)
  have hΦ_eq : Φ = gΦ ∘ S := by ext θ; exact negLogLikelihood_eq_inner Γ y S θ
  have hΦN_eq : ∀ N, Φ_N N = gΦ ∘ S_N N := fun N ↦ by
    ext θ; exact negLogLikelihood_eq_inner Γ y (S_N N) θ
  have h_ae : ∀ᵐ θ ∂π₀, θ ∈ D := by rw [ae_iff]; exact hπ₀
  have hΦ_cont : ContinuousOn Φ D := by
    rw [hΦ_eq]; exact hgΦ.comp_continuousOn hS.continuousOn
  have hΦN_cont : ∀ N, ContinuousOn (Φ_N N) D := fun N ↦ by
    rw [hΦN_eq N]; exact hgΦ.comp_continuousOn (hSN N).continuousOn
  have hexp_meas : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ)) π₀ := by
    rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
    exact (Real.continuous_exp.comp_continuousOn hΦ_cont.neg).aestronglyMeasurable
      hD.measurableSet
  have hexpN_meas : ∀ N, AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ_N N θ)) π₀ := fun N ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
    exact (Real.continuous_exp.comp_continuousOn (hΦN_cont N).neg).aestronglyMeasurable
      hD.measurableSet
  have hexp_bound : ∀ θ, ‖Real.exp (-Φ θ)‖ ≤ 1 := fun θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (negLogLikelihood_nonneg hΓ y S θ))
  have hexpN_bound : ∀ N θ, ‖Real.exp (-Φ_N N θ)‖ ≤ 1 := fun N θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (negLogLikelihood_nonneg hΓ y (S_N N) θ))
  have hexp_int : Integrable (fun θ ↦ Real.exp (-Φ θ)) π₀ :=
    (integrable_const (1 : ℝ)).mono' hexp_meas (ae_of_all _ hexp_bound)
  have hexpN_int : ∀ N, Integrable (fun θ ↦ Real.exp (-Φ_N N θ)) π₀ := fun N ↦
    (integrable_const (1 : ℝ)).mono' (hexpN_meas N) (ae_of_all _ (hexpN_bound N))
  have hZ_pos : 0 < ∫ θ, Real.exp (-Φ θ) ∂π₀ := integral_exp_pos hexp_int
  have hZN_pos : ∀ N, 0 < ∫ θ, Real.exp (-Φ_N N θ) ∂π₀ := fun N ↦ integral_exp_pos (hexpN_int N)
  have hpt_exp : ∀ᵐ θ ∂π₀,
      Tendsto (fun N ↦ Real.exp (-Φ_N N θ)) atTop (𝓝 (Real.exp (-Φ θ))) := by
    filter_upwards [h_ae] with θ hθ
    have hΦ_pt : Tendsto (fun N ↦ Φ_N N θ) atTop (𝓝 (Φ θ)) := by
      simpa only [hΦ_eq, hΦN_eq, Function.comp_def] using
        (hgΦ.tendsto (S θ)).comp (hconvS_pt θ hθ)
    exact (Real.continuous_exp.tendsto _).comp hΦ_pt.neg
  have hZ_tendsto : Tendsto (fun N ↦ ∫ θ, Real.exp (-Φ_N N θ) ∂π₀) atTop
      (𝓝 (∫ θ, Real.exp (-Φ θ) ∂π₀)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hexpN_meas
      (integrable_const (1 : ℝ)) (fun N ↦ ae_of_all _ (hexpN_bound N)) hpt_exp
  set Z := ∫ θ, Real.exp (-Φ θ) ∂π₀
  set Z_N := fun N ↦ ∫ θ, Real.exp (-Φ_N N θ) ∂π₀
  have hpt_dens : ∀ᵐ θ ∂π₀,
      Tendsto (fun N ↦ Real.exp (-Φ_N N θ) / Z_N N) atTop (𝓝 (Real.exp (-Φ θ) / Z)) := by
    filter_upwards [hpt_exp] with θ hθ
    exact hθ.div hZ_tendsto hZ_pos.ne'
  have hL1 : Tendsto (fun N ↦
      ∫ θ, |Real.exp (-Φ_N N θ) / Z_N N - Real.exp (-Φ θ) / Z| ∂π₀) atTop (𝓝 0) :=
    tendsto_integral_abs_sub_of_nonneg_tendsto
      (fun N θ ↦ div_nonneg (Real.exp_pos _).le (hZN_pos N).le)
      (fun θ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le)
      (fun N ↦ (hexpN_int N).div_const (Z_N N))
      (hexp_int.div_const Z)
      (fun N ↦ by
        rw [integral_div, integral_div, div_self (hZN_pos N).ne', div_self hZ_pos.ne'])
      hpt_dens
  have htv : Tendsto (fun N ↦
      tvDist (π₀.tilted (fun θ ↦ -Φ_N N θ)) (π₀.tilted (fun θ ↦ -Φ θ))) atTop (𝓝 0) := by
    refine hL1.congr fun N ↦ ?_
    have hfN : Integrable (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ_N N θ) / Z_N N)) π₀ := by
      have hm :=
        ((hexpN_int N).div_const (Z_N N)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, eNorm_eq_self]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hexpN_int N).div_const (Z_N N))
        (ae_of_all _ fun θ ↦ div_nonneg (Real.exp_pos _).le (hZN_pos N).le)]
      exact ENNReal.ofReal_lt_top
    have hf : Integrable (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ) / Z)) π₀ := by
      have hm := (hexp_int.div_const Z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, eNorm_eq_self]
      rw [← ofReal_integral_eq_lintegral_ofReal (hexp_int.div_const Z)
        (ae_of_all _ fun θ ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le)]
      exact ENNReal.ofReal_lt_top
    symm
    rw [Measure.tilted, Measure.tilted, tvDist_withDensity_eq_integral hfN hf]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (hZN_pos N).le),
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)]
  have hhell : Tendsto (fun N ↦
      hellingerDist (π₀.tilted (fun θ ↦ -Φ_N N θ)) (π₀.tilted (fun θ ↦ -Φ θ))) atTop (𝓝 0) := by
    have h_upper : Tendsto (fun N ↦ Real.sqrt ((1 / 2 : ℝ) *
        tvDist (π₀.tilted (fun θ ↦ -Φ_N N θ)) (π₀.tilted (fun θ ↦ -Φ θ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ (1 / 2 : ℝ) *
          tvDist (π₀.tilted (fun θ ↦ -Φ_N N θ)) (π₀.tilted (fun θ ↦ -Φ θ))) atTop (𝓝 0) := by
        simpa using htv.const_mul (1 / 2 : ℝ)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h2
    refine squeeze_zero (fun N ↦ Real.sqrt_nonneg _) (fun N ↦ ?_) h_upper
    have : IsProbabilityMeasure (π₀.tilted (fun θ ↦ -Φ_N N θ)) :=
      isProbabilityMeasure_tilted (hexpN_int N)
    have : IsProbabilityMeasure (π₀.tilted (fun θ ↦ -Φ θ)) :=
      isProbabilityMeasure_tilted hexp_int
    exact hellingerDist_le_sqrt_half_tvDist _ _
  exact ⟨htv, hhell⟩

/-!
### Section 3: Affine Gaussian Posterior Identity and Convergence (Part (iii))
-/

/-- Explicit Lebesgue density of the nondegenerate multivariate Gaussian `N(μ, M)`. -/
private noncomputable def gaussianDensity {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r)) (M : Matrix (Fin r) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (Real.sqrt M.det)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
    Real.exp (-(1 / 2 : ℝ) * (WithLp.ofLp (x - μ) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (x - μ))))

private lemma pi_gaussianReal_eq_withDensity (r : ℕ) :
    Measure.pi (fun _ : Fin r ↦ gaussianReal 0 1) =
      (volume : Measure (Fin r → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ r * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ x)))) := by
  have hdens : ∀ x : Fin r → ℝ,
      ∏ i : Fin r, gaussianPDFReal 0 1 (x i) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ r * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ x)) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h_ind : ∀ x : Fin r → ℝ,
      (Set.univ.pi s).indicator (fun x ↦ ∏ i : Fin r, gaussianPDFReal 0 1 (x i)) x =
        ∏ i : Fin r, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx i trivial)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  have hvol : (volume : Measure (Fin r → ℝ)) = Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ)) :=
    rfl
  have hint : Integrable (fun x : Fin r → ℝ ↦ ∏ i : Fin r, gaussianPDFReal 0 1 (x i))
      (Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ))) :=
    Integrable.fintype_prod (μ := fun _ : Fin r ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_gaussianPDFReal 0 1)
  have hnonneg : ∀ x : Fin r → ℝ, 0 ≤ ∏ i : Fin r, gaussianPDFReal 0 1 (x i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)
  rw [hvol]
  have h_lhs :
      ∫⁻ x in Set.univ.pi s,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ r * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ x)))
        ∂(Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ))) =
      ENNReal.ofReal (∫ x in Set.univ.pi s, ∏ i : Fin r, gaussianPDFReal 0 1 (x i)
        ∂(Measure.pi (fun _ : Fin r ↦ (volume : Measure ℝ)))) := by
    simp_rw [← hdens]
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ hnonneg)]
  rw [h_lhs, ← integral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [h_ind]
  rw [integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
    integral_nonneg fun t ↦ Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _) t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

private lemma map_withDensity_of_map_eq_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) {c : ℝ≥0∞}
    (hmap : μ.map e = c • ν) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y ↦ c * f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply f (e.measurable hs),
    withDensity_apply _ hs]
  have hcomp_meas : Measurable (fun y ↦ f (e.symm y)) := hf.comp e.symm.measurable
  have h1 : ∫⁻ y in s, f (e.symm y) ∂(μ.map e) = ∫⁻ a in e ⁻¹' s, f a ∂μ := by
    rw [setLIntegral_map hs hcomp_meas e.measurable]
    simp
  rw [← h1, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact (lintegral_const_mul c hcomp_meas).symm

private lemma stdGaussian_eq_withDensity (r : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin r)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ r *
          Real.exp (-(1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ WithLp.ofLp x)))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity r]
  have he := PiLp.volume_preserving_toLp (Fin r)
  have hmap : (volume : Measure (Fin r → ℝ)).map (MeasurableEquiv.toLp 2 (Fin r → ℝ)) =
      (1 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin r))) := by
    rw [one_smul]
    exact he.map_eq
  have hmeas : Measurable (fun x : Fin r → ℝ ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ r * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ x)))) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul ?_)))
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul (measurable_pi_apply i)
  have h := map_withDensity_of_map_eq_smul (MeasurableEquiv.toLp 2 (Fin r → ℝ)) hmap hmeas
  simpa [MeasurableEquiv.coe_toLp] using h

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma multivariateGaussian_eq_withDensity {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r)) {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    multivariateGaussian μ M =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity μ M x)) := by
  have hstd := stdGaussian_eq_withDensity r
  let A : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt M
  have hM_nonneg : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ M := hM.posSemidef.nonneg
  have hAA : A * A = M := CFC.sqrt_mul_sqrt_self M hM_nonneg
  have hAsymm : Aᵀ = A := by
    have hH : A.IsHermitian := (CFC.sqrt_nonneg M).isSelfAdjoint
    exact hH.eq
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hMdet : M.det = 0 := by rw [← hAA, Matrix.det_mul, h0, zero_mul]
    exact hM.det_pos.ne' hMdet
  have hAinv_mul : A⁻¹ * A⁻¹ = M⁻¹ := by
    rw [← Matrix.mul_inv_rev, hAA]
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hAsymm]
  let T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap
  have hdet_eq : LinearMap.det T = A.det := by
    have h1 : T = Matrix.toEuclideanLin A := rfl
    rw [h1, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hT_det : LinearMap.det T ≠ 0 := by rwa [hdet_eq]
  have hdet_abs : |(LinearMap.det T)⁻¹| = (Real.sqrt M.det)⁻¹ := by
    rw [hdet_eq, abs_inv]
    congr 1
    rw [← Real.sqrt_sq_eq_abs, sq, ← Matrix.det_mul, hAA]
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  let eLin : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toLinearMap := T
      invFun := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
      left_inv := fun x ↦ by
        ext i
        change (A⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) i = WithLp.ofLp x i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i
        change (A *ᵥ (A⁻¹ *ᵥ WithLp.ofLp x)) i = WithLp.ofLp x i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
      continuous_toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
      continuous_invFun := (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).continuous }
  let eAff : EuclideanSpace ℝ (Fin r) ≃ᵐ EuclideanSpace ℝ (Fin r) :=
    eLin.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft μ)
  have heAff_symm : ∀ y, eAff.symm y = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (y - μ) := fun y ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (-μ + y) = _
    rw [neg_add_eq_sub]
  have hmap_vol : (volume : Measure (EuclideanSpace ℝ (Fin r))).map eAff =
      ENNReal.ofReal |(LinearMap.det T)⁻¹| • volume := by
    have hcomp : (eAff : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) =
        (fun x ↦ μ + x) ∘ (fun x ↦ T x) := rfl
    have hT_meas : Measurable (fun x ↦ T x) := eLin.continuous.measurable
    rw [hcomp, ← Measure.map_map (measurable_const_add μ) hT_meas,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT_det,
      Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add μ).aemeasurable
  have hmeas_std : Measurable (fun x : EuclideanSpace ℝ (Fin r) ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ r *
        Real.exp (-(1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ WithLp.ofLp x)))) := by
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul ?_)))
    exact Finset.measurable_sum _ fun i _ ↦
      ((PiLp.continuous_apply 2 _ i).measurable).mul ((PiLp.continuous_apply 2 _ i).measurable)
  rw [multivariateGaussian, hstd]
  change (volume.withDensity _).map eAff = _
  rw [map_withDensity_of_map_eq_smul eAff hmap_vol hmeas_std]
  congr 1
  ext y
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet_abs, ← mul_assoc, heAff_symm]
  unfold gaussianDensity
  congr 2
  have hdot : WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (y - μ)) ⬝ᵥ
      WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (y - μ)) =
      WithLp.ofLp (y - μ) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (y - μ)) := by
    change (A⁻¹ *ᵥ WithLp.ofLp (y - μ)) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp (y - μ)) = _
    rw [mulVec_dotProduct, hAinv_symm, Matrix.mulVec_mulVec, hAinv_mul]
  rw [hdot]

private lemma posDef_posteriorPrecision {r q : ℕ}
    {C₀ : Matrix (Fin r) (Fin r) ℝ} (hC₀ : C₀.PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (J : Matrix (Fin q) (Fin r) ℝ) :
    (C₀⁻¹ + Jᵀ * Γ⁻¹ * J).PosDef := by
  have h1 : C₀⁻¹.PosDef := hC₀.inv
  have h2 : (Jᵀ * Γ⁻¹ * J).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.inv.posSemidef.conjTranspose_mul_mul_same J
  exact h1.add_posSemidef h2

private lemma complete_square_affine {r q : ℕ}
    {C₀ : Matrix (Fin r) (Fin r) ℝ} (hC₀ : C₀.PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (θ₀ θbar : EuclideanSpace ℝ (Fin r))
    (y s : EuclideanSpace ℝ (Fin q))
    (J : Matrix (Fin q) (Fin r) ℝ) :
    ∃ K : ℝ, ∀ θ : EuclideanSpace ℝ (Fin r),
      (1 / 2 : ℝ) * (WithLp.ofLp (θ - θ₀) ⬝ᵥ (C₀⁻¹ *ᵥ WithLp.ofLp (θ - θ₀))) +
      (1 / 2 : ℝ) * (WithLp.ofLp (s + Matrix.toEuclideanLin J (θ - θbar) - y) ⬝ᵥ
        (Γ⁻¹ *ᵥ WithLp.ofLp (s + Matrix.toEuclideanLin J (θ - θbar) - y))) =
      (1 / 2 : ℝ) *
        (WithLp.ofLp (θ - affinePosteriorMean C₀ Γ θ₀ θbar y s J) ⬝ᵥ
          ((affinePosteriorCov C₀ Γ J)⁻¹ *ᵥ
            WithLp.ofLp (θ - affinePosteriorMean C₀ Γ θ₀ θbar y s J))) + K := by
  set P : Matrix (Fin r) (Fin r) ℝ := C₀⁻¹ + Jᵀ * Γ⁻¹ * J
  have hP : P.PosDef := posDef_posteriorPrecision hC₀ hΓ J
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hCinv : (affinePosteriorCov C₀ Γ J)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP_unit
  set b : Fin q → ℝ := WithLp.ofLp y - WithLp.ofLp s + J *ᵥ WithLp.ofLp θbar
  set rhs : Fin r → ℝ := C₀⁻¹ *ᵥ WithLp.ofLp θ₀ + (Jᵀ * Γ⁻¹) *ᵥ b
  set θhat : Fin r → ℝ := P⁻¹ *ᵥ rhs
  have hPθhat : P *ᵥ θhat = rhs := by
    simp only [θhat, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]
  have hC₀inv_symm : C₀⁻¹ᵀ = C₀⁻¹ := hC₀.inv.isHermitian.eq
  have hΓinv_symm : Γ⁻¹ᵀ = Γ⁻¹ := hΓ.inv.isHermitian.eq
  have hP_symm : Pᵀ = P := hP.isHermitian.eq
  refine ⟨(1 / 2 : ℝ) * (WithLp.ofLp θ₀ ⬝ᵥ (C₀⁻¹ *ᵥ WithLp.ofLp θ₀) +
      b ⬝ᵥ (Γ⁻¹ *ᵥ b) - θhat ⬝ᵥ (P *ᵥ θhat)), fun θ ↦ ?_⟩
  set x : Fin r → ℝ := WithLp.ofLp θ
  set x₀ : Fin r → ℝ := WithLp.ofLp θ₀
  have hres : WithLp.ofLp (s + Matrix.toEuclideanLin J (θ - θbar) - y) = J *ᵥ x - b := by
    ext i
    change WithLp.ofLp s i + (J *ᵥ (WithLp.ofLp θ - WithLp.ofLp θbar)) i - WithLp.ofLp y i =
      (J *ᵥ x - (WithLp.ofLp y - WithLp.ofLp s + J *ᵥ WithLp.ofLp θbar)) i
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, x]
    ring
  rw [hCinv, hres]
  change (1 / 2 : ℝ) * ((x - x₀) ⬝ᵥ (C₀⁻¹ *ᵥ (x - x₀))) +
      (1 / 2 : ℝ) * ((J *ᵥ x - b) ⬝ᵥ (Γ⁻¹ *ᵥ (J *ᵥ x - b))) =
    (1 / 2 : ℝ) * ((x - θhat) ⬝ᵥ (P *ᵥ (x - θhat))) +
      (1 / 2 : ℝ) * (x₀ ⬝ᵥ (C₀⁻¹ *ᵥ x₀) + b ⬝ᵥ (Γ⁻¹ *ᵥ b) - θhat ⬝ᵥ (P *ᵥ θhat))
  have hquad : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (_ : Mᵀ = M) (u v : Fin m → ℝ),
      (u - v) ⬝ᵥ (M *ᵥ (u - v)) = u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ (M *ᵥ v)) + v ⬝ᵥ (M *ᵥ v) := by
    intro m M hM u v
    have hcross : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
      rw [dotProduct_comm, mulVec_dotProduct, hM, dotProduct_comm]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
    ring
  rw [hquad C₀⁻¹ hC₀inv_symm x x₀, hquad Γ⁻¹ hΓinv_symm (J *ᵥ x) b, hquad P hP_symm x θhat,
    hPθhat]
  have hJquad : (J *ᵥ x) ⬝ᵥ (Γ⁻¹ *ᵥ (J *ᵥ x)) = x ⬝ᵥ ((Jᵀ * Γ⁻¹ * J) *ᵥ x) := by
    rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hJlin : (J *ᵥ x) ⬝ᵥ (Γ⁻¹ *ᵥ b) = x ⬝ᵥ ((Jᵀ * Γ⁻¹) *ᵥ b) := by
    rw [mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hPx : x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (C₀⁻¹ *ᵥ x) + x ⬝ᵥ ((Jᵀ * Γ⁻¹ * J) *ᵥ x) := by
    simp only [P, Matrix.add_mulVec, dotProduct_add]
  have hPrhs : x ⬝ᵥ rhs = x ⬝ᵥ (C₀⁻¹ *ᵥ x₀) + x ⬝ᵥ ((Jᵀ * Γ⁻¹) *ᵥ b) := by
    simp only [rhs, x₀, dotProduct_add]
  rw [hJquad, hJlin, hPx, hPrhs]
  ring

private lemma continuous_quadForm {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin r) ↦
      (1 / 2 : ℝ) * (WithLp.ofLp (θ - v) ⬝ᵥ (M *ᵥ WithLp.ofLp (θ - v)))) := by
  have hEq : (fun θ : EuclideanSpace ℝ (Fin r) ↦
      (1 / 2 : ℝ) * (WithLp.ofLp (θ - v) ⬝ᵥ (M *ᵥ WithLp.ofLp (θ - v)))) =
      fun θ ↦ (1 / 2 : ℝ) * ⟪θ - v, Matrix.toEuclideanCLM (𝕜 := ℝ) M (θ - v)⟫ := by
    ext θ; rw [Matrix.inner_toEuclideanCLM]
  rw [hEq]
  refine continuous_const.mul (Continuous.inner (continuous_id.sub continuous_const) ?_)
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp (continuous_id.sub continuous_const)

private lemma affine_gaussian_posterior_eq {r q : ℕ}
    {C₀ : Matrix (Fin r) (Fin r) ℝ} (hC₀ : C₀.PosDef)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (θ₀ θbar : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin q))
    (S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)) :
    (multivariateGaussian θ₀ C₀).tilted
      (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel S θbar) θ) =
      multivariateGaussian
        (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
        (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)) := by
  set J := jacobianMatrix S θbar
  set θhat := affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) J
  set C := affinePosteriorCov C₀ Γ J
  have hC : C.PosDef := (posDef_posteriorPrecision hC₀ hΓ J).inv
  set c₀ : ℝ := (Real.sqrt C₀.det)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ r
  set c₁ : ℝ := (Real.sqrt C.det)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ r
  have hc₀ : 0 < c₀ := by have := hC₀.det_pos; positivity
  have hc₁ : 0 < c₁ := by have := hC.det_pos; positivity
  have hprior_raw := multivariateGaussian_eq_withDensity θ₀ hC₀
  have hpost_raw := multivariateGaussian_eq_withDensity θhat hC
  obtain ⟨K, hK⟩ := complete_square_affine hC₀ hΓ θ₀ θbar y (S θbar) J
  let qPrior : EuclideanSpace ℝ (Fin r) → ℝ := fun θ ↦
    (1 / 2 : ℝ) * (WithLp.ofLp (θ - θ₀) ⬝ᵥ (C₀⁻¹ *ᵥ WithLp.ofLp (θ - θ₀)))
  let qPost : EuclideanSpace ℝ (Fin r) → ℝ := fun θ ↦
    (1 / 2 : ℝ) * (WithLp.ofLp (θ - θhat) ⬝ᵥ (C⁻¹ *ᵥ WithLp.ofLp (θ - θhat)))
  let Φaff : EuclideanSpace ℝ (Fin r) → ℝ := fun θ ↦
    negLogLikelihood Γ y (affineObservationModel S θbar) θ
  have hprior : multivariateGaussian θ₀ C₀ =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (c₀ * Real.exp (-qPrior θ))) := by
    convert hprior_raw using 2
    ext θ; simp only [gaussianDensity, c₀, qPrior, neg_mul]
  have hpost : multivariateGaussian θhat C =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (c₁ * Real.exp (-qPost θ))) := by
    convert hpost_raw using 2
    ext θ; simp only [gaussianDensity, c₁, qPost, neg_mul]
  have hsum : ∀ θ, qPrior θ + Φaff θ = qPost θ + K := fun θ ↦ by
    have hmod : affineObservationModel S θbar θ =
        S θbar + Matrix.toEuclideanLin J (θ - θbar) := by
      rw [affineObservationModel, toEuclideanLin_jacobianMatrix]
    simpa [qPrior, qPost, Φaff, negLogLikelihood, hmod] using hK θ
  have hprod : ∀ θ,
      c₀ * Real.exp (-qPrior θ) * Real.exp (-Φaff θ) =
        (c₀ * Real.exp (-K) / c₁) * (c₁ * Real.exp (-qPost θ)) := fun θ ↦ by
    have hexp : Real.exp (-qPrior θ) * Real.exp (-Φaff θ) =
        Real.exp (-K) * Real.exp (-qPost θ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith [hsum θ]
    calc c₀ * Real.exp (-qPrior θ) * Real.exp (-Φaff θ)
        = c₀ * (Real.exp (-qPrior θ) * Real.exp (-Φaff θ)) := by ring
      _ = c₀ * (Real.exp (-K) * Real.exp (-qPost θ)) := by rw [hexp]
      _ = (c₀ * Real.exp (-K) / c₁) * (c₁ * Real.exp (-qPost θ)) := by
          field_simp [hc₁.ne']
  have hmeas_post : Measurable (fun θ ↦ c₁ * Real.exp (-qPost θ)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_quadForm C⁻¹ θhat).neg)).measurable
  have hmeas_prior : Measurable (fun θ ↦ ENNReal.ofReal (c₀ * Real.exp (-qPrior θ))) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_quadForm C₀⁻¹ θ₀).neg)).measurable.ennreal_ofReal
  have hpost_int_one : ∫ θ, c₁ * Real.exp (-qPost θ) ∂volume = 1 := by
    have huniv : (multivariateGaussian θhat C) Set.univ = 1 := measure_univ
    rw [hpost, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hint : Integrable (fun θ ↦ c₁ * Real.exp (-qPost θ)) volume := by
      refine ⟨hmeas_post.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.eNorm_eq_ofReal (by positivity : 0 ≤ c₁ * Real.exp (-qPost _))]
      rw [huniv]
      exact ENNReal.one_lt_top
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun θ ↦ by positivity)
    rw [huniv, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity) zero_le_one).mp h1
  have hZ : ∫ θ, Real.exp (-Φaff θ) ∂(multivariateGaussian θ₀ C₀) = c₀ * Real.exp (-K) / c₁ := by
    rw [hprior, integral_withDensity_eq_integral_toReal_smul hmeas_prior
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc ∫ θ, (ENNReal.ofReal (c₀ * Real.exp (-qPrior θ))).toReal • Real.exp (-Φaff θ) ∂volume
        = ∫ θ, (c₀ * Real.exp (-K) / c₁) * (c₁ * Real.exp (-qPost θ)) ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hprod θ]
      _ = (c₀ * Real.exp (-K) / c₁) * ∫ θ, c₁ * Real.exp (-qPost θ) ∂volume :=
          integral_const_mul _ _
      _ = c₀ * Real.exp (-K) / c₁ := by rw [hpost_int_one, mul_one]
  have hcont_Φaff : Continuous Φaff := by
    have hEq : Φaff = fun θ ↦
        (1 / 2 : ℝ) * ⟪affineObservationModel S θbar θ - y,
          Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹ (affineObservationModel S θbar θ - y)⟫ := by
      ext θ; exact negLogLikelihood_eq_inner Γ y (affineObservationModel S θbar) θ
    rw [hEq]
    have hcont_aff : Continuous (fun θ ↦ affineObservationModel S θbar θ - y) :=
      (continuous_const.add ((fderiv ℝ S θbar).continuous.comp
        (continuous_id.sub continuous_const))).sub continuous_const
    refine continuous_const.mul (Continuous.inner hcont_aff ?_)
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹).continuous.comp hcont_aff
  have hmeas_lik : Measurable (fun θ ↦
      ENNReal.ofReal (Real.exp (-Φaff θ) / (c₀ * Real.exp (-K) / c₁))) :=
    ((Real.continuous_exp.comp hcont_Φaff.neg).div_const _).measurable.ennreal_ofReal
  change (multivariateGaussian θ₀ C₀).tilted (fun θ ↦ -Φaff θ) = multivariateGaussian θhat C
  rw [Measure.tilted, hZ, hprior, ← withDensity_mul volume hmeas_prior hmeas_lik, hpost]
  congr 1
  ext θ
  have hZpos : 0 < c₀ * Real.exp (-K) / c₁ := by positivity
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_div_assoc', hprod θ, mul_div_cancel_left₀ _ hZpos.ne']

private lemma gaussianDensity_props {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r)) {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    (∀ x, 0 ≤ gaussianDensity μ M x) ∧
    Integrable (fun x ↦ ENNReal.ofReal (gaussianDensity μ M x)) volume ∧
    Integrable (gaussianDensity μ M) volume ∧
    ∫ x, gaussianDensity μ M x ∂volume = 1 := by
  have hdet : 0 < M.det := hM.det_pos
  have hnn : ∀ x, 0 ≤ gaussianDensity μ M x := fun x ↦ by
    unfold gaussianDensity; positivity
  have hcont : Continuous (gaussianDensity μ M) := by
    have hEq : gaussianDensity μ M = fun x ↦
        (Real.sqrt M.det)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ r *
          Real.exp (-((1 / 2 : ℝ) * (WithLp.ofLp (x - μ) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (x - μ))))) := by
      ext x; simp only [gaussianDensity, neg_mul]
    rw [hEq]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_quadForm M⁻¹ μ).neg)
  have huniv : ∫⁻ x, ENNReal.ofReal (gaussianDensity μ M x) ∂volume = 1 := by
    have h1 : (multivariateGaussian μ M) Set.univ = 1 := measure_univ
    rwa [multivariateGaussian_eq_withDensity μ hM, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h1
  have hint_enn : Integrable (fun x ↦ ENNReal.ofReal (gaussianDensity μ M x)) volume := by
    refine ⟨(hcont.measurable.ennreal_ofReal).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_eq_self, huniv]
    exact ENNReal.one_lt_top
  have hint : Integrable (gaussianDensity μ M) volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
    rw [huniv]
    exact ENNReal.one_lt_top
  have hint_one : ∫ x, gaussianDensity μ M x ∂volume = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
    rw [huniv, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp h1
  exact ⟨hnn, hint_enn, hint, hint_one⟩

private lemma tendsto_tvDist_hellingerDist_multivariateGaussian {r : ℕ}
    {μ : EuclideanSpace ℝ (Fin r)} {μ_N : ℕ → EuclideanSpace ℝ (Fin r)}
    {M : Matrix (Fin r) (Fin r) ℝ} {M_N : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosDef) (hMN : ∀ N, (M_N N).PosDef)
    (hμ : Tendsto μ_N atTop (𝓝 μ))
    (hM_tend : Tendsto M_N atTop (𝓝 M)) :
    Tendsto (fun N ↦ tvDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M))
      atTop (𝓝 0) ∧
    Tendsto (fun N ↦
        hellingerDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M))
      atTop (𝓝 0) := by
  obtain ⟨hp_nn, hp_int_enn, hp_int, hp_one⟩ := gaussianDensity_props μ hM
  have hpN_props := fun N ↦ gaussianDensity_props (μ_N N) (hMN N)
  have hdet_tend : Tendsto (fun N ↦ (M_N N).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto M).comp hM_tend
  have hsqrt_det_inv : Tendsto (fun N ↦ (Real.sqrt (M_N N).det)⁻¹) atTop (𝓝 (Real.sqrt M.det)⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp hdet_tend).inv₀ (Real.sqrt_pos.mpr hM.det_pos).ne'
  have hMinv_cont : ContinuousAt Inv.inv M := by
    refine continuousAt_matrix_inv _ ?_
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hM.det_pos.ne'
  have hMinv_tend : Tendsto (fun N ↦ (M_N N)⁻¹) atTop (𝓝 M⁻¹) :=
    hMinv_cont.tendsto.comp hM_tend
  have hpt : ∀ x, Tendsto (fun N ↦ gaussianDensity (μ_N N) (M_N N) x) atTop
      (𝓝 (gaussianDensity μ M x)) := fun x ↦ by
    have hsub : Tendsto (fun N ↦ x - μ_N N) atTop (𝓝 (x - μ)) := tendsto_const_nhds.sub hμ
    have hx_sub : Tendsto (fun N ↦ WithLp.ofLp (x - μ_N N)) atTop (𝓝 (WithLp.ofLp (x - μ))) :=
      ((PiLp.continuous_ofLp 2 _).tendsto _).comp hsub
    have hMvec : Tendsto (fun N ↦ (M_N N)⁻¹ *ᵥ WithLp.ofLp (x - μ_N N)) atTop
        (𝓝 (M⁻¹ *ᵥ WithLp.ofLp (x - μ))) :=
      ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
        (hMinv_tend.prodMk_nhds hx_sub)
    have hMvec' : Tendsto (fun N ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M_N N)⁻¹ (x - μ_N N)) atTop
        (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (x - μ))) :=
      ((PiLp.continuous_toLp 2 _).tendsto _).comp hMvec
    have hdot : Tendsto (fun N ↦ WithLp.ofLp (x - μ_N N) ⬝ᵥ ((M_N N)⁻¹ *ᵥ WithLp.ofLp (x - μ_N N)))
        atTop (𝓝 (WithLp.ofLp (x - μ) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (x - μ)))) := by
      simpa only [Matrix.inner_toEuclideanCLM] using hsub.inner (𝕜 := ℝ) hMvec'
    have hexp : Tendsto (fun N ↦ Real.exp (-(1 / 2 : ℝ) *
        (WithLp.ofLp (x - μ_N N) ⬝ᵥ ((M_N N)⁻¹ *ᵥ WithLp.ofLp (x - μ_N N))))) atTop
        (𝓝 (Real.exp (-(1 / 2 : ℝ) * (WithLp.ofLp (x - μ) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (x - μ)))))) :=
      (Real.continuous_exp.tendsto _).comp (hdot.const_mul (-(1 / 2 : ℝ)))
    exact (hsqrt_det_inv.mul tendsto_const_nhds).mul hexp
  have hL1 : Tendsto (fun N ↦ ∫ x, |gaussianDensity (μ_N N) (M_N N) x - gaussianDensity μ M x|
      ∂volume) atTop (𝓝 0) :=
    tendsto_integral_abs_sub_of_nonneg_tendsto (fun N ↦ (hpN_props N).1) hp_nn
      (fun N ↦ (hpN_props N).2.2.1) hp_int (fun N ↦ by rw [(hpN_props N).2.2.2, hp_one])
      (ae_of_all _ hpt)
  have htv : Tendsto (fun N ↦
      tvDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M)) atTop (𝓝 0) := by
    refine hL1.congr fun N ↦ ?_
    rw [multivariateGaussian_eq_withDensity (μ_N N) (hMN N),
      multivariateGaussian_eq_withDensity μ hM,
      tvDist_withDensity_eq_integral (hpN_props N).2.1 hp_int_enn]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal ((hpN_props N).1 x), ENNReal.toReal_ofReal (hp_nn x)]
  have hhell : Tendsto (fun N ↦
      hellingerDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M))
      atTop (𝓝 0) := by
    have h_upper : Tendsto (fun N ↦ Real.sqrt ((1 / 2 : ℝ) *
        tvDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ (1 / 2 : ℝ) *
          tvDist (multivariateGaussian (μ_N N) (M_N N)) (multivariateGaussian μ M))
          atTop (𝓝 0) := by
        simpa using htv.const_mul (1 / 2 : ℝ)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h2
    exact squeeze_zero (fun _ ↦ Real.sqrt_nonneg _)
      (fun N ↦ hellingerDist_le_sqrt_half_tvDist _ _) h_upper
  exact ⟨htv, hhell⟩

private lemma tendsto_apply_of_tendstoUniformlyOn
    {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {F : ℕ → α → β} {f : α → β} {x : ℕ → α} {x₀ : α} {K : Set α}
    (hx_mem : ∀ N, x N ∈ K) (hx_lim : Tendsto x atTop (𝓝 x₀))
    (hf_cont : ContinuousAt f x₀)
    (hF : TendstoUniformlyOn F f atTop K) :
    Tendsto (fun N ↦ F N (x N)) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hF) (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hf_cont.tendsto.comp hx_lim) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 : dist (F N (x N)) (f (x N)) < ε / 2 := by
    simpa [dist_comm] using hN₁ N (le_of_max_le_left hN) (x N) (hx_mem N)
  have h2 : dist (f (x N)) (f x₀) < ε / 2 := hN₂ N (le_of_max_le_right hN)
  calc dist (F N (x N)) (f x₀)
      ≤ dist (F N (x N)) (f (x N)) + dist (f (x N)) (f x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma gaussian_inference_affine_posterior
    {r q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {S_N : ℕ → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    (hS : ContDiffOn ℝ 1 S D)
    (hconv : ∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn S_N S atTop K ∧
      TendstoUniformlyOn (fun N θ ↦ fderiv ℝ (S_N N) θ) (fderiv ℝ S) atTop K)
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    {θbar : EuclideanSpace ℝ (Fin r)} (hθbar : θbar ∈ D)
    {θbar_N : ℕ → EuclideanSpace ℝ (Fin r)}
    (hθbarN_mem : ∀ N, θbar_N N ∈ D) (hθbar_tend : Tendsto θbar_N atTop (𝓝 θbar))
    (θ₀ : EuclideanSpace ℝ (Fin r))
    {C₀ : Matrix (Fin r) (Fin r) ℝ} (hC₀ : C₀.PosDef) :
    (multivariateGaussian θ₀ C₀).tilted
      (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel S θbar) θ) =
      multivariateGaussian
        (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
        (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)) ∧
    (∀ N, (multivariateGaussian θ₀ C₀).tilted
      (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel (S_N N) (θbar_N N)) θ) =
      multivariateGaussian
        (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
          (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
        (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))) ∧
    Tendsto (fun N ↦
      affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
        (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
      atTop (𝓝 (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))) ∧
    Tendsto (fun N ↦
      affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))
      atTop (𝓝 (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))) ∧
    Tendsto (fun N ↦
      tvDist
        (multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
            (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
          (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
        (multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
          (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
      atTop (𝓝 0) ∧
    Tendsto (fun N ↦
      hellingerDist
        (multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
            (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
          (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
        (multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
          (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
      atTop (𝓝 0) := by
  let K : Set (EuclideanSpace ℝ (Fin r)) := insert θbar (Set.range θbar_N)
  have hK : IsCompact K := hθbar_tend.isCompact_insert_range
  have hKD : K ⊆ D := Set.insert_subset hθbar (Set.range_subset_iff.mpr hθbarN_mem)
  have hmemK : ∀ N, θbar_N N ∈ K := fun N ↦ Set.mem_insert_of_mem θbar (Set.mem_range_self N)
  obtain ⟨hconvS, hconvDS⟩ := hconv K hK hKD
  have hS_contAt : ContinuousAt S θbar := hS.continuousOn.continuousAt (hD.mem_nhds hθbar)
  have hDS_contAt : ContinuousAt (fderiv ℝ S) θbar :=
    (hS.continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt (hD.mem_nhds hθbar)
  have hS_pt : Tendsto (fun N ↦ S_N N (θbar_N N)) atTop (𝓝 (S θbar)) :=
    tendsto_apply_of_tendstoUniformlyOn hmemK hθbar_tend hS_contAt hconvS
  have hDS_pt : Tendsto (fun N ↦ fderiv ℝ (S_N N) (θbar_N N)) atTop (𝓝 (fderiv ℝ S θbar)) :=
    tendsto_apply_of_tendstoUniformlyOn hmemK hθbar_tend hDS_contAt hconvDS
  have hJ_pt : Tendsto (fun N ↦ jacobianMatrix (S_N N) (θbar_N N)) atTop
      (𝓝 (jacobianMatrix S θbar)) :=
    (continuous_toMatrix_fderiv.tendsto _).comp hDS_pt
  have hP_pt : Tendsto (fun N ↦ C₀⁻¹ + (jacobianMatrix (S_N N) (θbar_N N))ᵀ * Γ⁻¹ *
      jacobianMatrix (S_N N) (θbar_N N)) atTop
      (𝓝 (C₀⁻¹ + (jacobianMatrix S θbar)ᵀ * Γ⁻¹ * jacobianMatrix S θbar)) := by
    have hcont : Continuous (fun J : Matrix (Fin q) (Fin r) ℝ ↦ C₀⁻¹ + Jᵀ * Γ⁻¹ * J) :=
      continuous_const.add
        ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
    exact (hcont.tendsto _).comp hJ_pt
  have hP_pos : (C₀⁻¹ + (jacobianMatrix S θbar)ᵀ * Γ⁻¹ * jacobianMatrix S θbar).PosDef :=
    posDef_posteriorPrecision hC₀ hΓ (jacobianMatrix S θbar)
  have hinv_cont : ContinuousAt Inv.inv
      (C₀⁻¹ + (jacobianMatrix S θbar)ᵀ * Γ⁻¹ * jacobianMatrix S θbar) := by
    refine continuousAt_matrix_inv _ ?_
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hP_pos.det_pos.ne'
  have hC_pt : Tendsto (fun N ↦ affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))) atTop
      (𝓝 (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))) :=
    hinv_cont.tendsto.comp hP_pt
  have hmean_pt : Tendsto (fun N ↦
      affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
        (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
      atTop (𝓝 (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))) := by
    have hθbar_ofLp : Tendsto (fun N ↦ WithLp.ofLp (θbar_N N)) atTop (𝓝 (WithLp.ofLp θbar)) :=
      ((PiLp.continuous_ofLp 2 _).tendsto _).comp hθbar_tend
    have hS_ofLp : Tendsto (fun N ↦ WithLp.ofLp (S_N N (θbar_N N))) atTop
        (𝓝 (WithLp.ofLp (S θbar))) :=
      ((PiLp.continuous_ofLp 2 _).tendsto _).comp hS_pt
    have hJθbar : Tendsto (fun N ↦ jacobianMatrix (S_N N) (θbar_N N) *ᵥ WithLp.ofLp (θbar_N N))
        atTop (𝓝 (jacobianMatrix S θbar *ᵥ WithLp.ofLp θbar)) :=
      ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
        (hJ_pt.prodMk_nhds hθbar_ofLp)
    have hb : Tendsto (fun N ↦ WithLp.ofLp y - WithLp.ofLp (S_N N (θbar_N N)) +
        jacobianMatrix (S_N N) (θbar_N N) *ᵥ WithLp.ofLp (θbar_N N))
        atTop (𝓝 (WithLp.ofLp y - WithLp.ofLp (S θbar) +
          jacobianMatrix S θbar *ᵥ WithLp.ofLp θbar)) :=
      (tendsto_const_nhds.sub hS_ofLp).add hJθbar
    have hJΓ : Tendsto (fun N ↦ (jacobianMatrix (S_N N) (θbar_N N))ᵀ * Γ⁻¹)
        atTop (𝓝 ((jacobianMatrix S θbar)ᵀ * Γ⁻¹)) :=
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).tendsto _).comp hJ_pt
    have hrhs : Tendsto (fun N ↦ C₀⁻¹ *ᵥ WithLp.ofLp θ₀ +
        ((jacobianMatrix (S_N N) (θbar_N N))ᵀ * Γ⁻¹) *ᵥ
          (WithLp.ofLp y - WithLp.ofLp (S_N N (θbar_N N)) +
            jacobianMatrix (S_N N) (θbar_N N) *ᵥ WithLp.ofLp (θbar_N N)))
        atTop (𝓝 (C₀⁻¹ *ᵥ WithLp.ofLp θ₀ +
          ((jacobianMatrix S θbar)ᵀ * Γ⁻¹) *ᵥ
            (WithLp.ofLp y - WithLp.ofLp (S θbar) +
              jacobianMatrix S θbar *ᵥ WithLp.ofLp θbar))) :=
      tendsto_const_nhds.add
        (((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hJΓ.prodMk_nhds hb))
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hC_pt.prodMk_nhds hrhs))
  have hC_pos : (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)).PosDef := hP_pos.inv
  have hCN_pos : ∀ N, (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))).PosDef :=
    fun N ↦ (posDef_posteriorPrecision hC₀ hΓ (jacobianMatrix (S_N N) (θbar_N N))).inv
  obtain ⟨htv, hhell⟩ :=
    tendsto_tvDist_hellingerDist_multivariateGaussian hC_pos hCN_pos hmean_pt hC_pt
  exact ⟨affine_gaussian_posterior_eq hC₀ hΓ θ₀ θbar y S,
    fun N ↦ affine_gaussian_posterior_eq hC₀ hΓ θ₀ (θbar_N N) y (S_N N),
    hmean_pt, hC_pt, htv, hhell⟩

/-- **Corollary (`cor:gaussian-inference`)**: Gaussian inference from averaged observations.

Parameterized by the output of `thm:derivatives` (`S, S_N ∈ C¹(D)` with `S_N → S` and
`DS_N → DS` uniformly on every compact `K ⊆ D`):
- (i) `Φ_N`, `∇Φ_N`, and `F_N` converge uniformly to `Φ`, `∇Φ`, and `F` on every compact `K ⊆ D`.
- (ii) For any Borel prior probability measure `π₀` supported on `D` (`π₀ Dᶜ = 0`), without
  requiring compact support, the tilted nonlinear posteriors `dπ_N ∝ e^{-Φ_N} dπ₀` converge to
  `dπ ∝ e^{-Φ} dπ₀` in total variation and Hellinger distance.
- (iii) For any `θbar ∈ D` and any sequence `θbar_N` in `D` with `θbar_N → θbar` (in particular,
  the constant sequence `θbar_N := fun _ ↦ θbar`), in the linearised affine observation model with
  Gaussian prior `N(θ₀, C₀)` (`C₀ > 0`) and noise covariance `Γ > 0`, the continuum and discrete
  posteriors are `N(θ̂, C)` and `N(θ̂_N, C_N)`, the discrete posterior means `θ̂_N` and covariances
  `C_N` converge to `θ̂` and `C`, and `N(θ̂_N, C_N)` converges to `N(θ̂, C)` in total variation and
  Hellinger distance. -/
theorem gaussian_inference
    {r q : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {S : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {S_N : ℕ → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    (hS : ContDiffOn ℝ 1 S D)
    (hSN : ∀ N, ContDiffOn ℝ 1 (S_N N) D)
    (hconv : ∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn S_N S atTop K ∧
      TendstoUniformlyOn (fun N θ ↦ fderiv ℝ (S_N N) θ) (fderiv ℝ S) atTop K)
    (y : EuclideanSpace ℝ (Fin q))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    (∀ K, IsCompact K → K ⊆ D →
      TendstoUniformlyOn (fun N ↦ negLogLikelihood Γ y (S_N N))
        (negLogLikelihood Γ y S) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gradient (negLogLikelihood Γ y (S_N N)))
        (gradient (negLogLikelihood Γ y S)) atTop K ∧
      TendstoUniformlyOn (fun N ↦ gaussNewtonMatrix Γ (S_N N))
        (gaussNewtonMatrix Γ S) atTop K) ∧
    (∀ (π₀ : Measure (EuclideanSpace ℝ (Fin r))),
      [IsProbabilityMeasure π₀] → π₀ Dᶜ = 0 →
      Tendsto (fun N ↦
        tvDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y (S_N N) θ))
          (π₀.tilted (fun θ ↦ -negLogLikelihood Γ y S θ))) atTop (𝓝 0)) ∧
    (∀ θbar ∈ D, ∀ (θbar_N : ℕ → EuclideanSpace ℝ (Fin r)),
      (∀ N, θbar_N N ∈ D) → Tendsto θbar_N atTop (𝓝 θbar) →
      ∀ (θ₀ : EuclideanSpace ℝ (Fin r)) {C₀ : Matrix (Fin r) (Fin r) ℝ},
      C₀.PosDef →
      (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel S θbar) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
          (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar)) ∧
      (∀ N, (multivariateGaussian θ₀ C₀).tilted
        (fun θ ↦ -negLogLikelihood Γ y (affineObservationModel (S_N N) (θbar_N N)) θ) =
        multivariateGaussian
          (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
            (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
          (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))) ∧
      Tendsto (fun N ↦
        affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
          (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N)))
        atTop (𝓝 (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))) ∧
      Tendsto (fun N ↦
        tvDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        hellingerDist
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ (θbar_N N) y
              (S_N N (θbar_N N)) (jacobianMatrix (S_N N) (θbar_N N)))
            (affinePosteriorCov C₀ Γ (jacobianMatrix (S_N N) (θbar_N N))))
          (multivariateGaussian
            (affinePosteriorMean C₀ Γ θ₀ θbar y (S θbar) (jacobianMatrix S θbar))
            (affinePosteriorCov C₀ Γ (jacobianMatrix S θbar))))
        atTop (𝓝 0)) := by
  refine ⟨fun K hK hKD ↦ gaussian_inference_uniform hD hS hSN hconv y hΓ hK hKD,
    fun π₀ _ hπ₀ ↦ ?_,
    fun θbar hθbar _ hθbarN_mem hθbar_tend θ₀ _ hC₀ ↦
      gaussian_inference_affine_posterior hD hS hconv y hΓ hθbar hθbarN_mem hθbar_tend θ₀ hC₀⟩
  have hconvS_pt : ∀ θ ∈ D, Tendsto (fun N ↦ S_N N θ) atTop (𝓝 (S θ)) := fun θ hθ ↦
    (hconv {θ} isCompact_singleton (Set.singleton_subset_iff.mpr hθ)).1.tendsto_at
      (Set.mem_singleton θ)
  exact gaussian_inference_nonlinear_posteriors hD hS hSN hconvS_pt y hΓ π₀ hπ₀

end GaussianInference

end LaguerreLaplacian

end
