/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.StructureBasic
public import LaguerreLaplacian.Jumps.StructureCharts
public import LaguerreLaplacian.Jumps.StructureBoundary

/-!
# Structure of the Tear (`lem:jump-structure`)

Assembles Parts (a)--(e) of Lemma 5.2 (`lem:jump-structure`,
`sections/discontinuoustransport.tex:123-159`, `appendices/liftedHessians.tex:10-249`) from:

- `LaguerreLaplacian.Jumps.StructureBasic` (Parts (a), (b), (c)): component regions `Ω_l`,
  bi-Lipschitz transport and `C^{1,1}` Hessian bounds on `Ω_l`, subdifferential convex-hull
  characterization, tear characterization `Σ = {x ∈ int Ω | ¬ DifferentiableAt ℝ φ x}`,
  `volume Σ = 0`, regular-tear segment preimages, and finite `μHE[d - 2]`-measure of the
  triple-closure locus.
- `LaguerreLaplacian.Jumps.StructureCharts` (Part (d)): local `C^{1,1}` graph charts around every
  regular tear point `x₀ ∈ Σ \ J` and global distributional Hessian jump decomposition
  `D²_{vv} φ = ⟪v, H v⟫ dx + ‖[∇φ]‖ ⟪v, n⟫² μHE[d - 1]|_Σ` on `int Ω`.
- `LaguerreLaplacian.Jumps.StructureBoundary` (Part (e)): `σ`-finiteness of `∂Σ = closure Σ ∩ ∂Ω`
  with respect to `μHE[d - 2]`.
-/

@[expose] public section

open MeasureTheory Set

namespace LaguerreLaplacian

open Framework Analysis

/-- **Lemma 5.2 (`lem:jump-structure`, `sections/discontinuoustransport.tex:123-159`,
`appendices/liftedHessians.tex:10-249`):** Structure of the tear `Σ` under `d ≥ 2`, `(H1)`,
and `(J)`. Establishes parts (a)--(e) as `JumpStructureProps`, which immediately constructs
Phase 1's `TearGeometry d k` via `JumpStructureProps.toTearGeometry`. -/
theorem lem_jump_structure {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam) :
    JumpStructureProps S Y_comp φ lam Lam := by
  exact
    { isCompact_Y := hJ.isCompact_Y
      closure_interior_Y := hJ.closure_interior_Y
      disjoint_Y := hJ.disjoint_Y
      lam_pos := hJ.lam_pos
      lam_le_Lam := hJ.lam_le_Lam
      isOpen_componentRegion := jump_isOpen_componentRegion hY hν hφ hJ
      componentRegion_subset_interior := jump_componentRegion_subset_interior hY hν hφ hJ
      pairwise_disjoint_componentRegion := jump_pairwise_disjoint_componentRegion hY hν hφ hJ
      mapsTo_G := jump_mapsTo_G hY hν hφ hJ
      lipschitz_G := jump_lipschitz_G hY hν hφ hJ
      lower_lipschitz_G_on_Y := fun l _ hp _ hq => jump_lower_lipschitz_G_on_Y hJ l hp hq
      preimage_componentRegion_subset := jump_preimage_componentRegion_subset hY hν hφ hJ
      contDiffOn_componentRegion := jump_contDiffOn_componentRegion hY hν hφ hJ
      gradient_on_componentRegion := fun l _ hx =>
        jump_gradient_on_componentRegion hY hν hφ hJ l hx
      hessian_bounds_ae := jump_hessian_bounds_ae hY hν hφ hJ
      tear_eq_not_differentiable := jump_tear_eq_not_differentiable hY hν hφ hJ
      volume_tear_eq_zero := jump_volume_tear_eq_zero hY hν hφ hJ
      cover_Ω := jump_cover_Ω hY hν hφ hJ
      inter_closure_subset_closure_tear := jump_inter_closure_subset_closure_tear hY hν hφ hJ
      subdiff_eq_convexHull := fun x hx => jump_subdiff_eq_convexHull hY hν hφ hJ hx
      mem_tear_iff_two_closures := fun x hx => jump_mem_tear_iff_two_closures hY hν hφ hJ hx
      hausdorff_three_closures_lt_top := jump_hausdorff_three_closures_lt_top hd hY hν hφ hJ
      preimage_regular_tear_subset_segment := jump_preimage_regular_tear_subset_segment hY hν hφ hJ
      local_C11_chart := jump_local_C11_chart hY hν hφ hJ
      hessian_jump_decomp := jump_hessian_jump_decomp hd hY hν hφ hJ
      sigmaFinite_tearBoundary := jump_sigmaFinite_tearBoundary hd hY hν hφ hJ }

end LaguerreLaplacian

end
