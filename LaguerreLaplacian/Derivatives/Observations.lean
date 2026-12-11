/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase3External

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth Averaged Observations (`lem:review-observations`)

This file proves Lemma 4.2 (`lem:review-observations`, `sections/applications.tex:38-50`) via
Gauss--Green integration by parts (`EXT-PDE-1b`, `ext_gauss_green_ibp_lipschitz`):
- `integral_sourceData_μ_eq`: expresses `∫ f ∂S.μ` as `∫ x in S.Ω, S.ρ x * f x ∂volume`;
- `integral_inner_gradient_eq_inner_obsWeightLp`: for any Lipschitz potential `ψ` on `S.Ω` and
  `L²(S.μ)` representative `ψLp`, `∫ x, ⟪g x, gradient ψ x⟫ ∂S.μ = ⟪obsWeightLp S hρ hg, ψLp⟫`;
- `lem_review_observations`: `C¹(D)` regularity of `avgObservation S g φ`, the derivative formula
  `∂_{θ_a} S(θ) = ⟪h_g, ∂_{θ_a} φ_θ⟫_{L²(μ)}`, and the Cauchy--Schwarz derivative error bound.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace
open LaguerreLaplacian

namespace LaguerreLaplacian.Derivatives

section Observations

/-- Integration against `S.μ = (volume.restrict S.Ω).withDensity (ofReal ∘ S.ρ)` equals
weighted Lebesgue integration over `S.Ω`. -/
lemma integral_sourceData_μ_eq {d : ℕ} (S : SourceData d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂S.μ = ∫ x in S.Ω, S.ρ x * f x ∂volume := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (S.ρ x)) (volume.restrict S.Ω) :=
    (S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume.restrict S.Ω), ENNReal.ofReal (S.ρ x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [SourceData.μ, integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine setIntegral_congr_ae S.measurableSet_Ω (ae_of_all _ fun x hx ↦ ?_)
  rw [ENNReal.toReal_ofReal (S.pos_ρ x hx).le, smul_eq_mul]

/-- Integration-by-parts identity for a single Lipschitz potential `ψ` on `S.Ω`:
`∫ x, ⟪g x, gradient ψ x⟫ ∂S.μ = ⟪obsWeightLp S hρ hg, ψLp⟫` (`sections/applications.tex:49`). -/
lemma integral_inner_gradient_eq_inner_obsWeightLp {d : ℕ} [NeZero d]
    (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 1 g S.Ω)
    (hg_bdry : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier S.Ω)),
      ∀ u, IsOutwardUnitNormal S.Ω x u → ⟪g x, u⟫ = 0)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_lip : ∃ L : ℝ≥0, LipschitzOnWith L ψ S.Ω)
    {ψLp : Lp ℝ 2 S.μ}
    (hψ_rep : (ψLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] ψ) :
    ∫ x, ⟪g x, gradient ψ x⟫ ∂S.μ = ⟪obsWeightLp S hρ hg, ψLp⟫ := by
  classical
  obtain ⟨_, hnu_ex, hibp⟩ :=
    ext_gauss_green_ibp_lipschitz S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    if h : ∃ u, IsOutwardUnitNormal S.Ω x u then h.choose else 0
  have hν : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier S.Ω)),
      IsOutwardUnitNormal S.Ω x (ν x) := by
    filter_upwards [hnu_ex] with x hx
    have hex : ∃ u, IsOutwardUnitNormal S.Ω x u := hx.exists
    simpa only [ν, hex, ↓reduceDIte] using hex.choose_spec
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ S.ρ x • g x
  have hF : ContDiffOn ℝ 1 F S.Ω := hρ.smul hg
  have hibp_eq := hibp ν hν F hF ψ hψ_lip
  have hbdry_zero :
      ∫ x in frontier S.Ω, ψ x * ⟪F x, ν x⟫
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg_bdry, hν] with x hgx hνx
    simp only [F, real_inner_smul_left, hgx (ν x) hνx, mul_zero, Pi.zero_apply]
  rw [hbdry_zero] at hibp_eq
  have hlhs : ∫ x, ⟪g x, gradient ψ x⟫ ∂S.μ = ∫ x in S.Ω, ⟪F x, gradient ψ x⟫ ∂volume := by
    rw [integral_sourceData_μ_eq]
    refine setIntegral_congr_ae S.measurableSet_Ω (ae_of_all _ fun x _ ↦ ?_)
    simp only [F, real_inner_smul_left]
  have hrhs : ⟪obsWeightLp S hρ hg, ψLp⟫ = -(∫ x in S.Ω, ψ x * vecDivOn S.Ω F x ∂volume) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(obsWeightLp S hρ hg : EuclideanSpace ℝ (Fin d) → ℝ) x, ψLp x⟫) =ᵐ[S.μ]
        (fun x ↦ obsWeight S g x * ψ x) := by
      filter_upwards [(memLp_of_continuousOn S (continuousOn_obsWeight S hρ hg)).coeFn_toLp,
        hψ_rep] with x h1 h2
      change ⟪(toLpOfContinuousOn S (continuousOn_obsWeight S hρ hg) :
          EuclideanSpace ℝ (Fin d) → ℝ) x, ψLp x⟫ = obsWeight S g x * ψ x
      rw [toLpOfContinuousOn, h1, h2]
      simp [mul_comm]
    rw [integral_congr_ae hae, integral_sourceData_μ_eq, ← integral_neg]
    refine setIntegral_congr_ae S.measurableSet_Ω (ae_of_all _ fun x hx ↦ ?_)
    have hρ_ne : S.ρ x ≠ 0 := (S.pos_ρ x hx).ne'
    simp only [obsWeight, F]
    field_simp [hρ_ne]
  rw [hlhs, hrhs]
  linarith

/-- Pointwise inner-product identity on `D`:
`avgObservation S g φ θ = ⟪obsWeightLp S hρ hg, φLp θ⟫` for all `θ ∈ D`. -/
lemma avgObservation_eq_inner_obsWeightLp {d r : ℕ} [NeZero d]
    (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 1 g S.Ω)
    (hg_bdry : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier S.Ω)),
      ∀ u, IsOutwardUnitNormal S.Ω x u → ⟪g x, u⟫ = 0)
    {D : Set (EuclideanSpace ℝ (Fin r))}
    {φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_lip : ∀ θ ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (φ θ) S.Ω)
    {φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 S.μ}
    (hφ_rep : ∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] φ θ)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) :
    avgObservation S g φ θ = ⟪obsWeightLp S hρ hg, φLp θ⟫ :=
  integral_inner_gradient_eq_inner_obsWeightLp S hρ hg hg_bdry (hφ_lip θ hθ) (hφ_rep θ hθ)

/-- Full Fréchet derivative formula on `D`:
`fderiv ℝ (avgObservation S g φ) θ = (innerSL ℝ (obsWeightLp S hρ hg)).comp (fderiv ℝ φLp θ)`. -/
lemma fderiv_avgObservation_eq_comp {d r : ℕ} [NeZero d]
    (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ 1 g S.Ω)
    (hg_bdry : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier S.Ω)),
      ∀ u, IsOutwardUnitNormal S.Ω x u → ⟪g x, u⟫ = 0)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_lip : ∀ θ ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (φ θ) S.Ω)
    {φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 S.μ}
    (hφ_rep : ∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] φ θ)
    (hφ_diff : ContDiffOn ℝ 1 φLp D)
    {θ : EuclideanSpace ℝ (Fin r)} (hθ : θ ∈ D) :
    fderiv ℝ (avgObservation S g φ) θ =
      (innerSL ℝ (obsWeightLp S hρ hg)).comp (fderiv ℝ φLp θ) := by
  have hdiff_at : DifferentiableAt ℝ φLp θ :=
    (hφ_diff.differentiableOn one_ne_zero θ hθ).differentiableAt (hD.mem_nhds hθ)
  have hcomp : HasFDerivAt (fun θ' ↦ innerSL ℝ (obsWeightLp S hρ hg) (φLp θ'))
      ((innerSL ℝ (obsWeightLp S hρ hg)).comp (fderiv ℝ φLp θ)) θ :=
    (innerSL ℝ (obsWeightLp S hρ hg)).hasFDerivAt.comp θ hdiff_at.hasFDerivAt
  have hev : avgObservation S g φ =ᶠ[𝓝 θ] fun θ' ↦ innerSL ℝ (obsWeightLp S hρ hg) (φLp θ') := by
    filter_upwards [hD.mem_nhds hθ] with θ' hθ'
    exact avgObservation_eq_inner_obsWeightLp S hρ hg hg_bdry hφ_lip hφ_rep hθ'
  exact (hcomp.congr_of_eventuallyEq hev).fderiv

/-- **Lemma 4.2 (`lem:review-observations`, `sections/applications.tex:38-47`):**
Smooth averaged observations via Gauss--Green integration by parts.

For `ρ ∈ C¹(Ω)` positive and `g ∈ C¹(Ω; ℝ^d)` with vanishing normal component `H^{d-1}`-a.e.
on `∂Ω`, any family of Lipschitz potentials `θ ↦ φ_θ ∈ C¹(D; L²(μ))` yields a `C¹(D)`
averaged observation `S(θ) = ∫_Ω ⟪g, ∇φ_θ⟫ dμ` with
`∂_{θ_a} S(θ) = ⟪h_g, ∂_{θ_a} φ_θ⟫_{L²(μ)}`, and the Cauchy--Schwarz error bound holds for
any second family of Lipschitz potentials `ψ_θ ∈ C¹(D; L²(μ))`. -/
theorem lem_review_observations {d r : ℕ} [NeZero d]
    (S : SourceData d)
    (hρ : ContDiffOn ℝ 1 S.ρ S.Ω)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg : ContDiffOn ℝ 1 g S.Ω)
    (hg_bdry : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier S.Ω)),
      ∀ u, IsOutwardUnitNormal S.Ω x u → ⟪g x, u⟫ = 0)
    {D : Set (EuclideanSpace ℝ (Fin r))} (hD : IsOpen D)
    (φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_lip : ∀ θ ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (φ θ) S.Ω)
    (φLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 S.μ)
    (hφ_rep : ∀ θ ∈ D, (φLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] φ θ)
    (hφ_diff : ContDiffOn ℝ 1 φLp D) :
    ContDiffOn ℝ 1 (avgObservation S g φ) D ∧
    (∀ θ ∈ D, ∀ a : Fin r,
      fderiv ℝ (avgObservation S g φ) θ (EuclideanSpace.single a 1) =
        ⟪obsWeightLp S hρ hg, fderiv ℝ φLp θ (EuclideanSpace.single a 1)⟫) ∧
    (∀ (ψ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : ∀ θ ∈ D, ∃ L : ℝ≥0, LipschitzOnWith L (ψ θ) S.Ω)
      (ψLp : EuclideanSpace ℝ (Fin r) → Lp ℝ 2 S.μ)
      (_ : ∀ θ ∈ D, (ψLp θ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ] ψ θ)
      (_ : ContDiffOn ℝ 1 ψLp D),
      ∀ θ ∈ D, ∀ a : Fin r,
        |fderiv ℝ (avgObservation S g ψ) θ (EuclideanSpace.single a 1) -
            fderiv ℝ (avgObservation S g φ) θ (EuclideanSpace.single a 1)| ≤
          ‖obsWeightLp S hρ hg‖ *
            ‖fderiv ℝ ψLp θ (EuclideanSpace.single a 1) -
              fderiv ℝ φLp θ (EuclideanSpace.single a 1)‖) := by
  have hC1 : ContDiffOn ℝ 1 (avgObservation S g φ) D := by
    have hcomp : ContDiffOn ℝ 1 (fun θ ↦ innerSL ℝ (obsWeightLp S hρ hg) (φLp θ)) D :=
      (innerSL ℝ (obsWeightLp S hρ hg)).contDiff.comp_contDiffOn hφ_diff
    exact hcomp.congr fun θ hθ ↦
      avgObservation_eq_inner_obsWeightLp S hρ hg hg_bdry hφ_lip hφ_rep hθ
  have hderiv : ∀ θ ∈ D, ∀ a : Fin r,
      fderiv ℝ (avgObservation S g φ) θ (EuclideanSpace.single a 1) =
        ⟪obsWeightLp S hρ hg, fderiv ℝ φLp θ (EuclideanSpace.single a 1)⟫ := by
    intro θ hθ a
    rw [fderiv_avgObservation_eq_comp S hρ hg hg_bdry hD hφ_lip hφ_rep hφ_diff hθ]
    rfl
  refine ⟨hC1, hderiv, ?_⟩
  intro ψ hψ_lip ψLp hψ_rep hψ_diff θ hθ a
  have hderiv_ψ : fderiv ℝ (avgObservation S g ψ) θ (EuclideanSpace.single a 1) =
      ⟪obsWeightLp S hρ hg, fderiv ℝ ψLp θ (EuclideanSpace.single a 1)⟫ := by
    rw [fderiv_avgObservation_eq_comp S hρ hg hg_bdry hD hψ_lip hψ_rep hψ_diff hθ]
    rfl
  rw [hderiv_ψ, hderiv θ hθ a, ← inner_sub_right]
  exact abs_real_inner_le_norm _ _

end Observations

end LaguerreLaplacian.Derivatives

end
