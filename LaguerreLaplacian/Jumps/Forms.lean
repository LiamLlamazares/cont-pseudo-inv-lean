/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.External.Phase4External
public import LaguerreLaplacian.Framework.Defs

/-!
# Discontinuous Continuum Quadratic Form (`thm:jumps`)

Sorry-free construction of the discontinuous transport quadratic form `Q` on `L²(μ)`
(`sections/setting.tex:367-372`, `sections/discontinuoustransport.tex:163,464`):

- `sobolevH1On`, `existsUnique_weakGradOn`, `weakGradOn`, `JumpStructureProps.bulkOpen`;
- `jumpDomain : Submodule ℝ (Lp ℝ 2 S.μ)`;
- `jumpBilinForm`, `jumpBilinForm_symm`, `jumpQuadraticForm : NonnegQuadraticForm (Lp ℝ 2 S.μ)`;
- `jumpQuadraticForm_polar_eq`, `const_mem_jumpDomain`, `jumpQuadraticForm_add_const`,
  `dense_jumpDomain` (pure Mathlib via `Lp.dense_hasCompactSupport_contDiff`), and `targetEnergy`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

/-! ## Section 4: Discontinuous Continuum Quadratic Form `jumpQuadraticForm` (Sorry-Free) -/

section DiscontinuousForm

/-- Sobolev subspace `H¹(U)` inside `Lp ℝ 2 S.μ` for any open full-volume subset
`U ⊆ interior S.Ω` (used for `U = interior S.Ω \ Σ`, `sections/discontinuoustransport.tex:163`). -/
def sobolevH1On {d : ℕ} (S : SourceData d)
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω) :
    Submodule ℝ (Lp ℝ 2 S.μ) where
  carrier := { u : Lp ℝ 2 S.μ |
    ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω), HasWeakGradientOn U u g }
  add_mem' := by
    rintro u v ⟨gu, hgu⟩ ⟨gv, hgv⟩
    refine ⟨gu + gv, ?_⟩
    have hadd_u : (u + v : Lp ℝ 2 S.μ) =ᵐ[volume.restrict (U : Set _)] fun x => u x + v x := by
      rw [hU_vol]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_add u v)
    have hadd_g : (gu + gv : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[volume.restrict (U : Set _)]
        fun x => gu x + gv x := by
      rw [hU_vol]; exact Lp.coeFn_add gu gv
    refine ⟨(hgu.1.add hgv.1).ae_eq hadd_u.symm, (hgu.2.1.add hgv.2.1).ae_eq hadd_g.symm,
      fun ψ => ?_⟩
    have hψ := testFunction_memLp_restrict U ψ
    have hdiv := testFunction_vecDiv_memLp_restrict U ψ
    have hl : ∫ x in (U : Set _), ⟪(gu + gv : Lp _ 2 _) x, ψ x⟫ ∂volume =
        ∫ x in (U : Set _), (⟪gu x, ψ x⟫ + ⟪gv x, ψ x⟫) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hadd_g] with x hx
      rw [hx, inner_add_left]
    have hr : ∫ x in (U : Set _), (u + v : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume =
        ∫ x in (U : Set _), (u x * vecDiv ψ x + v x * vecDiv ψ x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hadd_u] with x hx
      rw [hx, add_mul]
    have hi1 : Integrable (fun x => u x * vecDiv ψ x) (volume.restrict (U : Set _)) :=
      hgu.1.integrable_mul hdiv
    have hi2 : Integrable (fun x => v x * vecDiv ψ x) (volume.restrict (U : Set _)) :=
      hgv.1.integrable_mul hdiv
    rw [hl, integral_add (memLp_integrable_inner hgu.2.1 hψ) (memLp_integrable_inner hgv.2.1 hψ),
      hgu.2.2 ψ, hgv.2.2 ψ, hr, integral_add hi1 hi2]
    ring
  zero_mem' := by
    refine ⟨0, ?_, ?_, fun ψ => ?_⟩
    · rw [hU_vol]; exact S.memLp_volume_of_memLp_μ (Lp.memLp (0 : Lp ℝ 2 S.μ))
    · rw [hU_vol]; exact Lp.memLp (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω))
    · have h0u : ((0 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (U : Set _)] 0 := by
        rw [hU_vol]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_zero ℝ 2 S.μ)
      have h0g : ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (U : Set _)] 0 := by
        rw [hU_vol]; exact Lp.coeFn_zero _ 2 (volume.restrict S.Ω)
      have hl : ∫ x in (U : Set _),
          ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) x, ψ x⟫ ∂volume = 0 := by
        calc _ = ∫ (_ : EuclideanSpace ℝ (Fin d)) in (U : Set _), (0 : ℝ) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards [h0g] with x hx; rw [hx]; simp
          _ = 0 := integral_zero _ _
      have hr : ∫ x in (U : Set _), (0 : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume = 0 := by
        calc _ = ∫ (_ : EuclideanSpace ℝ (Fin d)) in (U : Set _), (0 : ℝ) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards [h0u] with x hx; rw [hx]; simp
          _ = 0 := integral_zero _ _
      rw [hl, hr, neg_zero]
  smul_mem' := by
    rintro c u ⟨gu, hgu⟩
    refine ⟨c • gu, ?_⟩
    have hcu : (c • u : Lp ℝ 2 S.μ) =ᵐ[volume.restrict (U : Set _)] fun x => c * u x := by
      rw [hU_vol]
      filter_upwards [S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_smul c u)] with x hx
      simpa [smul_eq_mul] using hx
    have hcg : (c • gu : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[volume.restrict (U : Set _)]
        fun x => c • gu x := by
      rw [hU_vol]; exact Lp.coeFn_smul c gu
    refine ⟨(hgu.1.const_mul c).ae_eq hcu.symm, (hgu.2.1.const_smul c).ae_eq hcg.symm, fun ψ => ?_⟩
    have hl : ∫ x in (U : Set _), ⟪(c • gu : Lp _ 2 _) x, ψ x⟫ ∂volume =
        ∫ x in (U : Set _), c * ⟪gu x, ψ x⟫ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hcg] with x hx
      rw [hx, real_inner_smul_left]
    have hr : ∫ x in (U : Set _), (c • u : Lp ℝ 2 S.μ) x * vecDiv ψ x ∂volume =
        ∫ x in (U : Set _), c * (u x * vecDiv ψ x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hcu] with x hx
      rw [hx, mul_assoc]
    rw [hl, integral_const_mul, hgu.2.2 ψ, hr, integral_const_mul]
    ring

lemma existsUnique_weakGradOn {d : ℕ} (S : SourceData d)
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_vol : volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))) = volume.restrict S.Ω)
    (u : sobolevH1On S U hU_vol) :
    ∃! g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω), HasWeakGradientOn U u.1 g := by
  obtain ⟨g, hg⟩ := u.2
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [hU_vol, Measure.restrict_apply_univ]
        exact S.volume_Ω_ne_top.lt_top⟩
  have hdiff_mem : MemLp (fun x => g' x - g x) 2 (volume.restrict (U : Set _)) :=
    hg'.2.1.sub hg.2.1
  have hdiff_int : IntegrableOn (fun x => g' x - g x) (U : Set _) volume :=
    hdiff_mem.integrable one_le_two
  have hloc : LocallyIntegrableOn (fun x => g' x - g x) (U : Set _) volume :=
    hdiff_int.locallyIntegrableOn
  have hae : ∀ᵐ x ∂volume, x ∈ (U : Set _) → g' x - g x = 0 := by
    refine U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun χ hχ_diff hχ_supp hχ_sub => ?_
    ext i
    rw [PiLp.zero_apply]
    have hcomp : (∫ x, χ x • (g' x - g x) ∂volume).ofLp i =
        ∫ x, ⟪g' x - g x, χ x • EuclideanSpace.single i (1 : ℝ)⟫ ∂volume := by
      have hint_in : IntegrableOn (fun x => χ x • (g' x - g x)) (U : Set _) volume := by
        have hχ_mem : MemLp χ 2 (volume.restrict (U : Set _)) :=
          (hχ_diff.continuous.memLp_of_hasCompactSupport hχ_supp).mono_measure
            Measure.restrict_le_self
        refine (hχ_mem.norm.integrable_mul hdiff_mem.norm).mono'
          (hχ_mem.aestronglyMeasurable.smul hdiff_mem.aestronglyMeasurable)
          (ae_of_all _ fun x => by rw [norm_smul]; exact le_rfl)
      have hint : Integrable (fun x => χ x • (g' x - g x)) volume := by
        have hsupp_sub : Function.support (fun x => χ x • (g' x - g x)) ⊆ (U : Set _) := by
          intro x hx
          exact hχ_sub (subset_tsupport χ fun h0 => hx (by simp [h0]))
        exact (integrableOn_iff_integrable_of_support_subset hsupp_sub).mp hint_in
      have hproj := (EuclideanSpace.proj i).integral_comp_comm hint
      change (EuclideanSpace.proj i) (∫ x, χ x • (g' x - g x) ∂volume) = _
      rw [← hproj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (χ x • (g' x - g x)).ofLp i = _
      dsimp only
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    rw [hcomp]
    let ψ : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun x => χ x • EuclideanSpace.single i (1 : ℝ)
        contDiff' := hχ_diff.smul contDiff_const
        hasCompactSupport' := hχ_supp.smul_right
        tsupport_subset' := (tsupport_smul_subset_left χ _).trans hχ_sub }
    have hset : ∫ x, ⟪g' x - g x, ψ x⟫ ∂volume =
        ∫ x in (U : Set _), ⟪g' x - g x, ψ x⟫ ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ_sub h))
      simp [ψ, h0]
    change ∫ x, ⟪g' x - g x, ψ x⟫ ∂volume = 0
    rw [hset]
    have hψ := testFunction_memLp_restrict U ψ
    have hsub : ∫ x in (U : Set _), ⟪g' x - g x, ψ x⟫ ∂volume =
        (∫ x in (U : Set _), ⟪g' x, ψ x⟫ ∂volume) -
        (∫ x in (U : Set _), ⟪g x, ψ x⟫ ∂volume) := by
      simp_rw [inner_sub_left]
      exact integral_sub (memLp_integrable_inner hg'.2.1 hψ) (memLp_integrable_inner hg.2.1 hψ)
    rw [hsub, hg'.2.2 ψ, hg.2.2 ψ, sub_self]
  apply Lp.ext
  have hae' : ∀ᵐ x ∂volume.restrict (U : Set _), g' x = g x :=
    (ae_restrict_iff' U.isOpen.measurableSet).mpr
      (hae.mono fun x hx hmem => sub_eq_zero.mp (hx hmem))
  rwa [hU_vol] at hae'

/-- Canonical weak gradient linear map on `sobolevH1On S U`. -/
noncomputable def weakGradOn {d : ℕ} (S : SourceData d)
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω) :
    sobolevH1On S U hU_vol →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω) where
  toFun u := (existsUnique_weakGradOn S U hU_vol u).choose
  map_add' u v := by
    refine (existsUnique_weakGradOn S U hU_vol (u + v)).unique
      (existsUnique_weakGradOn S U hU_vol (u + v)).choose_spec.1 ?_
    have hgu := (existsUnique_weakGradOn S U hU_vol u).choose_spec.1
    have hgv := (existsUnique_weakGradOn S U hU_vol v).choose_spec.1
    set gu := (existsUnique_weakGradOn S U hU_vol u).choose
    set gv := (existsUnique_weakGradOn S U hU_vol v).choose
    have hadd_u : ((u + v : sobolevH1On S U hU_vol).1 : Lp ℝ 2 S.μ) =ᵐ[
        volume.restrict (U : Set _)] fun x => u.1 x + v.1 x := by
      rw [hU_vol]; exact S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_add u.1 v.1)
    have hadd_g : (gu + gv : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[volume.restrict (U : Set _)]
        fun x => gu x + gv x := by
      rw [hU_vol]; exact Lp.coeFn_add gu gv
    refine ⟨(hgu.1.add hgv.1).ae_eq hadd_u.symm, (hgu.2.1.add hgv.2.1).ae_eq hadd_g.symm,
      fun ψ => ?_⟩
    have hψ := testFunction_memLp_restrict U ψ
    have hdiv := testFunction_vecDiv_memLp_restrict U ψ
    have hl : ∫ x in (U : Set _), ⟪(gu + gv : Lp _ 2 _) x, ψ x⟫ ∂volume =
        ∫ x in (U : Set _), (⟪gu x, ψ x⟫ + ⟪gv x, ψ x⟫) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hadd_g] with x hx
      rw [hx, inner_add_left]
    have hr : ∫ x in (U : Set _), ((u + v : sobolevH1On S U hU_vol).1 : Lp ℝ 2 S.μ) x *
          vecDiv ψ x ∂volume =
        ∫ x in (U : Set _), (u.1 x * vecDiv ψ x + v.1 x * vecDiv ψ x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hadd_u] with x hx
      rw [hx, add_mul]
    have hi1 : Integrable (fun x => u.1 x * vecDiv ψ x) (volume.restrict (U : Set _)) :=
      hgu.1.integrable_mul hdiv
    have hi2 : Integrable (fun x => v.1 x * vecDiv ψ x) (volume.restrict (U : Set _)) :=
      hgv.1.integrable_mul hdiv
    rw [hl, integral_add (memLp_integrable_inner hgu.2.1 hψ) (memLp_integrable_inner hgv.2.1 hψ),
      hgu.2.2 ψ, hgv.2.2 ψ, hr, integral_add hi1 hi2]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply]
    refine (existsUnique_weakGradOn S U hU_vol (c • u)).unique
      (existsUnique_weakGradOn S U hU_vol (c • u)).choose_spec.1 ?_
    have hgu := (existsUnique_weakGradOn S U hU_vol u).choose_spec.1
    set gu := (existsUnique_weakGradOn S U hU_vol u).choose
    have hcu : ((c • u : sobolevH1On S U hU_vol).1 : Lp ℝ 2 S.μ) =ᵐ[
        volume.restrict (U : Set _)] fun x => c * u.1 x := by
      rw [hU_vol]
      filter_upwards [S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_smul c u.1)] with x hx
      simpa [smul_eq_mul] using hx
    have hcg : (c • gu : Lp _ 2 (volume.restrict S.Ω)) =ᵐ[volume.restrict (U : Set _)]
        fun x => c • gu x := by
      rw [hU_vol]; exact Lp.coeFn_smul c gu
    refine ⟨(hgu.1.const_mul c).ae_eq hcu.symm, (hgu.2.1.const_smul c).ae_eq hcg.symm, fun ψ => ?_⟩
    have hl : ∫ x in (U : Set _), ⟪(c • gu : Lp _ 2 _) x, ψ x⟫ ∂volume =
        ∫ x in (U : Set _), c * ⟪gu x, ψ x⟫ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hcg] with x hx
      rw [hx, real_inner_smul_left]
    have hr : ∫ x in (U : Set _), ((c • u : sobolevH1On S U hU_vol).1 : Lp ℝ 2 S.μ) x *
          vecDiv ψ x ∂volume =
        ∫ x in (U : Set _), c * (u.1 x * vecDiv ψ x) ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hcu] with x hx
      rw [hx, mul_assoc]
    rw [hl, integral_const_mul, hgu.2.2 ψ, hr, integral_const_mul]
    ring

lemma hasWeakGradientOn_weakGradOn {d : ℕ} (S : SourceData d)
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω)
    (u : sobolevH1On S U hU_vol) :
    HasWeakGradientOn U u.1 (weakGradOn S U hU_vol u) :=
  (existsUnique_weakGradOn S U hU_vol u).choose_spec.1

lemma weakGradOn_unique {d : ℕ} (S : SourceData d)
    (U : Opens (EuclideanSpace ℝ (Fin d)))
    (hU_vol : volume.restrict (U : Set _) = volume.restrict S.Ω)
    (u : sobolevH1On S U hU_vol)
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)}
    (hg : HasWeakGradientOn U u.1 g) :
    weakGradOn S U hU_vol u = g :=
  ((existsUnique_weakGradOn S U hU_vol u).unique hg
    (hasWeakGradientOn_weakGradOn S U hU_vol u)).symm

/-- The open bulk domain `U_bulk = int Ω \ Σ` as an `Opens`. -/
noncomputable def JumpStructureProps.bulkOpen {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp, hStruct.isOpen_bulk⟩

lemma JumpStructureProps.bulkOpen_subset_interior {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    (hStruct.bulkOpen : Set _) ⊆ interior S.Ω :=
  Set.sdiff_subset

lemma JumpStructureProps.volume_restrict_bulkOpen_eq {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    volume.restrict (hStruct.bulkOpen : Set _) = volume.restrict S.Ω := by
  rw [← S.volume_restrict_interior_eq]
  apply Measure.restrict_congr_set
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · have h1 : (hStruct.bulkOpen : Set _) \ interior S.Ω = ∅ :=
      Set.sdiff_eq_empty.mpr Set.sdiff_subset
    rw [h1, measure_empty]
  · have h2 : interior S.Ω \ (hStruct.bulkOpen : Set _) ⊆
        tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp := fun x hx => by
      by_contra hnot
      exact hx.2 ⟨hx.1, hnot⟩
    exact measure_mono_null h2 hStruct.volume_tear_eq_zero

private lemma HasWeakGradientOn.mono_open {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasWeakGradientOn U f g) :
    HasWeakGradientOn V f g := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), fun ψ => ?_⟩
  let ψU : 𝓓(U, EuclideanSpace ℝ (Fin d)) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have h1 := h.2.2 ψU
  have hl : ∫ x in (V : Set _), ⟪g x, ψ x⟫ ∂volume = ∫ x in (U : Set _), ⟪g x, ψU x⟫ ∂volume := by
    have hV : ∫ x in (V : Set _), ⟪g x, ψ x⟫ ∂volume = ∫ x, ⟪g x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (ψ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
    have hU : ∫ x in (U : Set _), ⟪g x, ψU x⟫ ∂volume = ∫ x, ⟪g x, ψ x⟫ ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (hVU (ψ.tsupport_subset hm))
        change ⟪g x, ψ x⟫ = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
    rw [hV, hU]
  have hr : ∫ x in (V : Set _), f x * vecDiv ψ x ∂volume =
      ∫ x in (U : Set _), f x * vecDiv ψU x ∂volume := by
    have hV : ∫ x in (V : Set _), f x * vecDiv ψ x ∂volume = ∫ x, f x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (ψ.tsupport_subset hm)
        rw [vecDiv_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have hU : ∫ x in (U : Set _), f x * vecDiv ψU x ∂volume = ∫ x, f x * vecDiv ψ x ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport (ψ : _ → _) := fun hm => hx (hVU (ψ.tsupport_subset hm))
        change f x * vecDiv ψ x = 0
        rw [vecDiv_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [hV, hU]
  rw [hl, hr, h1]

private lemma ae_sideTrace_tendsto_on_tear {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq) :
    (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)),
      ∃ hx : x ∈ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y \
          junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
        let S_act := activeClosures hStruct.toTearGeometry.G hStruct.toTearGeometry.Y x
        have hne : S_act.Nonempty := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide : 0 < 2)
            (hStruct.toTearGeometry.two_closures_of_mem_tear x hx.1))
        Tendsto (fun r => ⨍ y in Metric.ball x r ∩
              componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y (S_act.min' hne),
            u.1 y ∂volume) (𝓝[>] 0) (𝓝 (hStruct.toTearGeometry.traceMinus u.1 x)) ∧
        Tendsto (fun r => ⨍ y in Metric.ball x r ∩
              componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y (S_act.max' hne),
            u.1 y ∂volume) (𝓝[>] 0) (𝓝 (hStruct.toTearGeometry.tracePlus u.1 x))) ∧
    AEStronglyMeasurable (hStruct.toTearGeometry.traceJump u.1)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)) := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
    hStruct.hausdorff_junctions_eq_zero hd
  have hchart : ∀ x₀ : { x // x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y },
      ∃ (i j : Fin k) (r s₀ : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (Lh : ℝ≥0),
        IsLocalC11Chart g x₀.1 i j r s₀ h Lh :=
    fun x₀ => hStruct.local_C11_chart x₀.1 x₀.2
  choose iC jC rC sC hC LhC hchart_spec using hchart
  let cyl : { x // x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y } →
      Set (EuclideanSpace ℝ (Fin d)) :=
    fun x₀ => graphCylinder x₀.1 (g.tearNormal x₀.1) (rC x₀) (sC x₀)
  have hcyl_open : ∀ x₀, IsOpen (cyl x₀) := fun x₀ => isOpen_graphCylinder _ _ _ _
  have hcyl_mem : ∀ x₀, x₀.1 ∈ cyl x₀ := by
    intro x₀
    have hc := hchart_spec x₀
    simp only [cyl, graphCylinder, Set.mem_ofPred_eq, sub_self, projPerp, inner_zero_left,
      zero_smul, norm_zero, abs_zero]
    exact ⟨hc.r_pos, hc.s₀_pos⟩
  obtain ⟨I, hI_count, hI_eq⟩ := TopologicalSpace.isOpen_iUnion_countable cyl hcyl_open
  have hcover_reg : tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y ⊆ ⋃ x₀ ∈ I, cyl x₀ := by
    intro x hx
    rw [hI_eq]
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hcyl_mem ⟨x, hx⟩⟩
  have hchart_props : ∀ x₀,
      let C := cyl x₀
      (∀ᵐ x ∂(μTear.restrict C),
        ∃ hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
          let S_act := activeClosures g.G g.Y x
          have hne : S_act.Nonempty := Finset.card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (S_act.min' hne),
              u.1 y ∂volume) (𝓝[>] 0) (𝓝 (g.traceMinus u.1 x)) ∧
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (S_act.max' hne),
              u.1 y ∂volume) (𝓝[>] 0) (𝓝 (g.tracePlus u.1 x))) ∧
      AEStronglyMeasurable (g.traceJump u.1) (μTear.restrict C) := by
    intro x₀
    have hc := hchart_spec x₀
    set u₀ := g.tearNormal x₀.1
    set C := cyl x₀
    set Cminus := { x ∈ C | ⟪x - x₀.1, u₀⟫ < hC x₀ (projPerp u₀ (x - x₀.1)) }
    set Cplus := { x ∈ C | hC x₀ (projPerp u₀ (x - x₀.1)) < ⟪x - x₀.1, u₀⟫ }
    have hCm_lip : IsBoundedLipschitzDomain Cminus := hc.isBoundedLipschitz_subGraph
    have hCp_lip : IsBoundedLipschitzDomain Cplus := hc.isBoundedLipschitz_superGraph
    have hCm_sub_i : Cminus ⊆ componentRegion g.G g.Y (iC x₀) := hc.subGraph_subset
    have hCp_sub_j : Cplus ⊆ componentRegion g.G g.Y (jC x₀) := hc.superGraph_subset
    have hCm_sub_bulk : Cminus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
      ⟨hStruct.componentRegion_subset_interior (iC x₀) (hCm_sub_i hy),
        fun htear => htear.2 (Set.mem_iUnion.mpr ⟨iC x₀, hCm_sub_i hy⟩)⟩
    have hCp_sub_bulk : Cplus ⊆ (hStruct.bulkOpen : Set _) := fun y hy =>
      ⟨hStruct.componentRegion_subset_interior (jC x₀) (hCp_sub_j hy),
        fun htear => htear.2 (Set.mem_iUnion.mpr ⟨jC x₀, hCp_sub_j hy⟩)⟩
    have hwg_m : HasWeakGradientOn ⟨Cminus, hCm_lip.1⟩ u.1
        (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u) :=
      (hasWeakGradientOn_weakGradOn S _ _ u).mono_open hCm_sub_bulk
    have hwg_p : HasWeakGradientOn ⟨Cplus, hCp_lip.1⟩ u.1
        (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq u) :=
      (hasWeakGradientOn_weakGradOn S _ _ u).mono_open hCp_sub_bulk
    obtain ⟨_, _, _, _, _, _, _, htr_m⟩ := ext_lipschitz_domain_trace_gauss_green hd hCm_lip
    obtain ⟨_, _, _, _, _, _, _, htr_p⟩ := ext_lipschitz_domain_trace_gauss_green hd hCp_lip
    obtain ⟨htend_m, hmem_m, _, _⟩ := htr_m hwg_m
    obtain ⟨htend_p, hmem_p, _, _⟩ := htr_p hwg_p
    have hTearC_sub_fm : tear g.Ω g.G g.Y ∩ C ⊆ frontier Cminus := by
      intro x ⟨hx_tear, hxC⟩
      have hheq : ⟪x - x₀.1, u₀⟫ = hC x₀ (projPerp u₀ (x - x₀.1)) :=
        (hc.mem_tear_iff x hxC).mp hx_tear
      refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hcyl_open x₀) x hxC
      let t := min (ε / 2) (δ / 2)
      have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
      have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal x₀.2
      let y := x - t • u₀
      have hy_dist : dist x y < ε := by
        rw [dist_eq_norm, show x - y = t • u₀ by dsimp only [y]; abel,
          norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hyC : y ∈ C := hball (by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm,
          show x - y = t • u₀ by dsimp only [y]; abel,
          norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ))
      have hproj_eq : projPerp u₀ (y - x₀.1) = projPerp u₀ (x - x₀.1) := by
        have hyx : y - x₀.1 = (x - x₀.1) - t • u₀ := by dsimp only [y]; abel
        simp only [projPerp, hyx, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, sub_smul]
        abel
      have hlt_y : ⟪y - x₀.1, u₀⟫ < hC x₀ (projPerp u₀ (y - x₀.1)) := by
        have hyx : y - x₀.1 = (x - x₀.1) - t • u₀ := by dsimp only [y]; abel
        rw [hproj_eq, ← hheq, hyx, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
        linarith
      exact ⟨y, ⟨hyC, hlt_y⟩, hy_dist⟩
    have hTearC_sub_fp : tear g.Ω g.G g.Y ∩ C ⊆ frontier Cplus := by
      intro x ⟨hx_tear, hxC⟩
      have hheq : ⟪x - x₀.1, u₀⟫ = hC x₀ (projPerp u₀ (x - x₀.1)) :=
        (hc.mem_tear_iff x hxC).mp hx_tear
      refine ⟨?_, fun hx_int => lt_irrefl _ (hheq ▸ (interior_subset hx_int).2)⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hcyl_open x₀) x hxC
      let t := min (ε / 2) (δ / 2)
      have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
      have hu₀_norm : ‖u₀‖ = 1 := g.norm_tearNormal x₀.2
      let y := x + t • u₀
      have hy_dist : dist x y < ε := by
        rw [dist_eq_norm, show x - y = -(t • u₀) by dsimp only [y]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hyC : y ∈ C := hball (by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm,
          show x - y = -(t • u₀) by dsimp only [y]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, hu₀_norm, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ))
      have hproj_eq : projPerp u₀ (y - x₀.1) = projPerp u₀ (x - x₀.1) := by
        have hyx : y - x₀.1 = (x - x₀.1) + t • u₀ := by dsimp only [y]; abel
        simp only [projPerp, hyx, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, add_smul]
        abel
      have hgt_y : hC x₀ (projPerp u₀ (y - x₀.1)) < ⟪y - x₀.1, u₀⟫ := by
        have hyx : y - x₀.1 = (x - x₀.1) + t • u₀ := by dsimp only [y]; abel
        rw [hproj_eq, ← hheq, hyx, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
        linarith
      exact ⟨y, ⟨hyC, hgt_y⟩, hy_dist⟩
    have hμTearC_eq : μTear.restrict C =
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y ∩ C) := by
      rw [Measure.restrict_restrict (hcyl_open x₀).measurableSet, Set.inter_comm]
    have hle_fm : μTear.restrict C ≤
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cminus) := by
      rw [hμTearC_eq]; exact Measure.restrict_mono hTearC_sub_fm le_rfl
    have hle_fp : μTear.restrict C ≤
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Cplus) := by
      rw [hμTearC_eq]; exact Measure.restrict_mono hTearC_sub_fp le_rfl
    have hC_inter_i : C ∩ componentRegion g.G g.Y (iC x₀) = Cminus := by
      ext y; constructor
      · rintro ⟨hyC, hyi⟩
        refine ⟨hyC, ?_⟩
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hy_tear := (hc.mem_tear_iff y hyC).mpr heq.symm
          exact hy_tear.2 (Set.mem_iUnion.mpr ⟨iC x₀, hyi⟩)
        · have hyj := hCp_sub_j ⟨hyC, hlt⟩
          exact Set.disjoint_left.mp (hStruct.pairwise_disjoint_componentRegion hc.i_lt_j.ne)
            hyi hyj
      · intro hy; exact ⟨hy.1, hCm_sub_i hy⟩
    have hC_inter_j : C ∩ componentRegion g.G g.Y (jC x₀) = Cplus := by
      ext y; constructor
      · rintro ⟨hyC, hyj⟩
        refine ⟨hyC, ?_⟩
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hy_tear := (hc.mem_tear_iff y hyC).mpr heq
          exact hy_tear.2 (Set.mem_iUnion.mpr ⟨jC x₀, hyj⟩)
        · have hyi := hCm_sub_i ⟨hyC, hlt⟩
          exact Set.disjoint_left.mp (hStruct.pairwise_disjoint_componentRegion hc.i_lt_j.ne)
            hyi hyj
      · intro hy; exact ⟨hy.1, hCp_sub_j hy⟩
    have hside_eq_on : ∀ x ∈ tear g.Ω g.G g.Y ∩ C,
        sideTrace (componentRegion g.G g.Y (iC x₀)) u.1 x = sideTrace Cminus u.1 x ∧
        sideTrace (componentRegion g.G g.Y (jC x₀)) u.1 x = sideTrace Cplus u.1 x ∧
        g.traceMinus u.1 x = sideTrace Cminus u.1 x ∧
        g.tracePlus u.1 x = sideTrace Cplus u.1 x := by
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hcyl_open x₀) x hx.2
      have hev_i : (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (iC x₀),
            u.1 y ∂volume) =ᶠ[𝓝[>] (0 : ℝ)]
          fun r => ⨍ y in Metric.ball x r ∩ Cminus, u.1 y ∂volume := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
        have hsub : Metric.ball x r ⊆ C := (Metric.ball_subset_ball hr.2.le).trans hball
        have heq : Metric.ball x r ∩ componentRegion g.G g.Y (iC x₀) =
            Metric.ball x r ∩ Cminus := by
          rw [← hC_inter_i]; ext y; simp only [Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [heq]
      have hev_j : (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (jC x₀),
            u.1 y ∂volume) =ᶠ[𝓝[>] (0 : ℝ)]
          fun r => ⨍ y in Metric.ball x r ∩ Cplus, u.1 y ∂volume := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
        have hsub : Metric.ball x r ⊆ C := (Metric.ball_subset_ball hr.2.le).trans hball
        have heq : Metric.ball x r ∩ componentRegion g.G g.Y (jC x₀) = Metric.ball x r ∩ Cplus := by
          rw [← hC_inter_j]; ext y; simp only [Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [heq]
      have hsi : sideTrace (componentRegion g.G g.Y (iC x₀)) u.1 x = sideTrace Cminus u.1 x :=
        congrArg lim (Filter.map_congr hev_i)
      have hsj : sideTrace (componentRegion g.G g.Y (jC x₀)) u.1 x = sideTrace Cplus u.1 x :=
        congrArg lim (Filter.map_congr hev_j)
      have hreg_x : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
        ⟨hx.1, (hc.tear_inter_cyl_subset hx).2⟩
      have hi_cl : x ∈ closure (componentRegion g.G g.Y (iC x₀)) :=
        (hc.tear_inter_cyl_subset hx).1.1
      have hj_cl : x ∈ closure (componentRegion g.G g.Y (jC x₀)) :=
        (hc.tear_inter_cyl_subset hx).1.2
      have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hreg_x hc.i_lt_j hi_cl hj_cl
      have hne : (activeClosures g.G g.Y x).Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      have hmin : (activeClosures g.G g.Y x).min' hne = iC x₀ := by
        apply le_antisymm (Finset.min'_le _ _ (by rw [hSeq]; simp))
        refine Finset.le_min' _ hne _ fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact le_rfl
        · exact hc.i_lt_j.le
      have hmax : (activeClosures g.G g.Y x).max' hne = jC x₀ := by
        apply le_antisymm _ (Finset.le_max' _ _ (by rw [hSeq]; simp))
        refine Finset.max'_le _ hne _ fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hc.i_lt_j.le
        · exact le_rfl
      refine ⟨hsi, hsj, ?_, ?_⟩
      · simp only [TearGeometry.traceMinus, hreg_x, ↓reduceDIte, hmin]; exact hsi
      · simp only [TearGeometry.tracePlus, hreg_x, ↓reduceDIte, hmax]; exact hsj
    have hTear_meas : MeasurableSet (tear g.Ω g.G g.Y ∩ C) :=
      (isOpen_interior.measurableSet.diff
        (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)).inter
        (hcyl_open x₀).measurableSet
    have hjump_ae : g.traceJump u.1 =ᵐ[μTear.restrict C]
        fun x => sideTrace Cplus u.1 x - sideTrace Cminus u.1 x := by
      rw [hμTearC_eq]
      filter_upwards [ae_restrict_mem hTear_meas] with x hx
      have hs := hside_eq_on x hx
      simp only [TearGeometry.traceJump, hs.2.2.1, hs.2.2.2]
    refine ⟨?_, ?_⟩
    · have h1 := (Measure.absolutelyContinuous_of_le hle_fm).ae_le htend_m
      have h2 := (Measure.absolutelyContinuous_of_le hle_fp).ae_le htend_p
      have h3 : ∀ᵐ x ∂(μTear.restrict C), x ∈ tear g.Ω g.G g.Y ∩ C := by
        rw [hμTearC_eq]; exact ae_restrict_mem hTear_meas
      filter_upwards [h1, h2, h3] with x hxm hxp hx
      have hs := hside_eq_on x hx
      have hreg_x : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y :=
        ⟨hx.1, (hc.tear_inter_cyl_subset hx).2⟩
      have hi_cl : x ∈ closure (componentRegion g.G g.Y (iC x₀)) :=
        (hc.tear_inter_cyl_subset hx).1.1
      have hj_cl : x ∈ closure (componentRegion g.G g.Y (jC x₀)) :=
        (hc.tear_inter_cyl_subset hx).1.2
      have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hreg_x hc.i_lt_j hi_cl hj_cl
      have hne : (activeClosures g.G g.Y x).Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      have hmin : (activeClosures g.G g.Y x).min' hne = iC x₀ := by
        apply le_antisymm (Finset.min'_le _ _ (by rw [hSeq]; simp))
        refine Finset.le_min' _ hne _ fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact le_rfl
        · exact hc.i_lt_j.le
      have hmax : (activeClosures g.G g.Y x).max' hne = jC x₀ := by
        apply le_antisymm _ (Finset.le_max' _ _ (by rw [hSeq]; simp))
        refine Finset.max'_le _ hne _ fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hc.i_lt_j.le
        · exact le_rfl
      have havg_of_abs : ∀ {V : Set (EuclideanSpace ℝ (Fin d))},
          IsOpen V → x ∈ closure V → MemLp u.1 2 (volume.restrict V) →
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ V, |u.1 y - sideTrace V u.1 x| ∂volume)
            (𝓝[>] 0) (𝓝 0) →
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ V, u.1 y ∂volume)
            (𝓝[>] 0) (𝓝 (sideTrace V u.1 x)) := by
        intro V hV_open hxV huV ht
        rw [Metric.tendsto_nhds]
        intro ε hε
        have ht' := Metric.tendsto_nhds.mp ht ε hε
        filter_upwards [ht', Ioo_mem_nhdsGT zero_lt_one] with r hr hrI
        have hopen : IsOpen (Metric.ball x r ∩ V) := Metric.isOpen_ball.inter hV_open
        have hne_ball : (Metric.ball x r ∩ V).Nonempty := by
          obtain ⟨y, hyV, hyd⟩ := Metric.mem_closure_iff.mp hxV r hrI.1
          exact ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hyV⟩
        have hvol_pos : 0 < volume (Metric.ball x r ∩ V) := hopen.measure_pos volume hne_ball
        have hvol_fin : volume (Metric.ball x r ∩ V) ≠ ⊤ :=
          ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
        have hint_u : IntegrableOn u.1 (Metric.ball x r ∩ V) volume := by
          have hmem_loc : MemLp u.1 2 (volume.restrict (Metric.ball x r ∩ V)) :=
            huV.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
          have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ V)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin.lt_top⟩
          exact hmem_loc.integrable one_le_two
        have hconst_avg : (⨍ _ in Metric.ball x r ∩ V, sideTrace V u.1 x ∂volume) =
            sideTrace V u.1 x := setAverage_const hvol_pos.ne' hvol_fin (sideTrace V u.1 x)
        rw [Real.dist_eq] at hr ⊢
        have hdiff_avg : (⨍ y in Metric.ball x r ∩ V, u.1 y ∂volume) - sideTrace V u.1 x =
            ⨍ y in Metric.ball x r ∩ V, (u.1 y - sideTrace V u.1 x) ∂volume := by
          conv_lhs => rw [← hconst_avg]
          exact (average_sub hint_u (integrableOn_const hvol_fin)).symm
        rw [hdiff_avg]
        have habs_le : |⨍ y in Metric.ball x r ∩ V, (u.1 y - sideTrace V u.1 x) ∂volume| ≤
            ⨍ y in Metric.ball x r ∩ V, |u.1 y - sideTrace V u.1 x| ∂volume := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm (fun y => u.1 y - sideTrace V u.1 x)
        have hr_nonneg : 0 ≤ ⨍ y in Metric.ball x r ∩ V, |u.1 y - sideTrace V u.1 x| ∂volume :=
          integral_nonneg fun _ => abs_nonneg _
        rw [sub_zero, abs_of_nonneg hr_nonneg] at hr
        exact habs_le.trans_lt hr
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hcyl_open x₀) x hx.2
      refine ⟨hreg_x, ?_, ?_⟩
      · rw [hmin, hs.2.2.1]
        refine (havg_of_abs hCm_lip.1 (hTearC_sub_fm hx).1 hwg_m.1 hxm).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
        have hsub : Metric.ball x r ⊆ C := (Metric.ball_subset_ball hr.2.le).trans hball
        have heq : Metric.ball x r ∩ componentRegion g.G g.Y (iC x₀) =
            Metric.ball x r ∩ Cminus := by
          rw [← hC_inter_i]; ext y; simp only [Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [heq]
      · rw [hmax, hs.2.2.2]
        refine (havg_of_abs hCp_lip.1 (hTearC_sub_fp hx).1 hwg_p.1 hxp).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
        have hsub : Metric.ball x r ⊆ C := (Metric.ball_subset_ball hr.2.le).trans hball
        have heq : Metric.ball x r ∩ componentRegion g.G g.Y (jC x₀) = Metric.ball x r ∩ Cplus := by
          rw [← hC_inter_j]; ext y; simp only [Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsub h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [heq]
    · have hm_m : AEStronglyMeasurable (sideTrace Cminus u.1) (μTear.restrict C) :=
        hmem_m.aestronglyMeasurable.mono_measure hle_fm
      have hm_p : AEStronglyMeasurable (sideTrace Cplus u.1) (μTear.restrict C) :=
        hmem_p.aestronglyMeasurable.mono_measure hle_fp
      exact (hm_p.sub hm_m).congr hjump_ae.symm
  have hU_compl : μTear (⋃ x₀ ∈ I, cyl x₀)ᶜ = 0 := by
    have hsub : tear g.Ω g.G g.Y ∩ (⋃ x₀ ∈ I, cyl x₀)ᶜ ⊆ junctions g.Ω g.G g.Y := by
      intro x ⟨hx_tear, hx_not⟩
      by_contra hnotJ
      exact hx_not (hcover_reg ⟨hx_tear, hnotJ⟩)
    dsimp only [μTear]
    have hU_meas : MeasurableSet (⋃ x₀ ∈ I, cyl x₀)ᶜ :=
      (MeasurableSet.biUnion hI_count fun x₀ _ => (hcyl_open x₀).measurableSet).compl
    rw [Measure.restrict_apply hU_meas, Set.inter_comm]
    exact measure_mono_null hsub hJ0
  refine ⟨?_, ?_⟩
  · have h_all : ∀ᵐ x ∂μTear, ∀ x₀ ∈ I, x ∈ cyl x₀ →
        ∃ hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
          let S_act := activeClosures g.G g.Y x
          have hne : S_act.Nonempty := Finset.card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (S_act.min' hne),
              u.1 y ∂volume) (𝓝[>] 0) (𝓝 (g.traceMinus u.1 x)) ∧
          Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y (S_act.max' hne),
              u.1 y ∂volume) (𝓝[>] 0) (𝓝 (g.tracePlus u.1 x)) := by
      rw [ae_ball_iff hI_count]
      intro x₀ _
      exact (ae_restrict_iff' (hcyl_open x₀).measurableSet).mp (hchart_props x₀).1
    have hmem_U : ∀ᵐ x ∂μTear, x ∈ ⋃ x₀ ∈ I, cyl x₀ := by
      rw [ae_iff]; exact hU_compl
    filter_upwards [h_all, hmem_U] with x hall hmem
    obtain ⟨x₀, hx₀I, hxC⟩ := Set.mem_iUnion₂.mp hmem
    exact hall x₀ hx₀I hxC
  · have : Countable I := hI_count.to_subtype
    have hmeas_union :
        AEStronglyMeasurable (g.traceJump u.1) (μTear.restrict (⋃ x₀ ∈ I, cyl x₀)) := by
      rw [Set.biUnion_eq_iUnion]
      exact aestronglyMeasurable_iUnion_iff.mpr fun x₀ => (hchart_props x₀.1).2
    have hres_eq : μTear.restrict (⋃ x₀ ∈ I, cyl x₀) = μTear :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hU_compl)
    rwa [hres_eq] at hmeas_union

private lemma aestronglyMeasurable_jumpWeight {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    AEStronglyMeasurable (fun x => S.ρ x / ‖hStruct.toTearGeometry.jumpGradPhi x‖)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)) := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hTear_sub : tear g.Ω g.G g.Y ⊆ S.Ω := fun _ hx => interior_subset hx.1
  have hρ_meas : AEStronglyMeasurable S.ρ μTear :=
    (S.continuousOn_ρ.mono hTear_sub).aestronglyMeasurable hTear_m
  have hnorm_meas : AEStronglyMeasurable (fun x => ‖g.jumpGradPhi x‖) μTear := by
    classical
    have hinv_cont : ∀ l : Fin k, ContinuousOn
        (fun x => if hx : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l hx else 0)
        (closure (componentRegion g.G g.Y l)) := by
      intro l
      have hlip : LipschitzOnWith ⟨Lam, (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le⟩
          (fun x => if hx : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l hx else 0)
          (closure (componentRegion g.G g.Y l)) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        simp only [hx, hy, ↓reduceDIte]
        have hlow : Lam⁻¹ * dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤
            dist (g.G (g.gradPhiAt l hx)) (g.G (g.gradPhiAt l hy)) :=
          hStruct.lower_lipschitz_G_on_Y l (g.gradPhiAt l hx) (g.gradPhiAt_mem_Y l hx)
            (g.gradPhiAt l hy) (g.gradPhiAt_mem_Y l hy)
        rw [g.G_gradPhiAt l hx, g.G_gradPhiAt l hy] at hlow
        have hLam : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
        have hmul : dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤ Lam * dist x y := by
          rw [inv_mul_eq_div, div_le_iff₀ hLam] at hlow
          linarith
        exact hmul
      exact hlip.continuousOn
    let piece : Fin k × Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun p =>
      if p.1 < p.2 then
        (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) ∩
          closure (componentRegion g.G g.Y p.1) ∩ closure (componentRegion g.G g.Y p.2)
      else ∅
    have hJ_m : MeasurableSet (junctions g.Ω g.G g.Y) := by
      have hT3 : { x | 3 ≤ (activeClosures g.G g.Y x).card } =
          ⋃ S_f : { S_f : Finset (Fin k) // 3 ≤ S_f.card },
            ⋂ l ∈ S_f.1, closure (componentRegion g.G g.Y l) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
        constructor
        · intro hc
          exact ⟨activeClosures g.G g.Y x, hc, fun l hl => by simpa [activeClosures] using hl⟩
        · rintro ⟨S_f, hc, hm⟩
          exact hc.trans (Finset.card_le_card fun l hl => by simpa [activeClosures] using hm l hl)
      have hT3_closed : IsClosed { x | 3 ≤ (activeClosures g.G g.Y x).card } := by
        rw [hT3]
        exact isClosed_iUnion_of_finite fun _ => isClosed_biInter fun _ _ => isClosed_closure
      exact hTear_m.inter hT3_closed.measurableSet
    have hpiece_m : ∀ p, MeasurableSet (piece p) := by
      intro p; dsimp only [piece]; split_ifs
      · exact ((hTear_m.diff hJ_m).inter isClosed_closure.measurableSet).inter
          isClosed_closure.measurableSet
      · exact MeasurableSet.empty
    have hpiece_meas : ∀ p,
        AEStronglyMeasurable (fun x => ‖g.jumpGradPhi x‖) (μTear.restrict (piece p)) := by
      intro p
      by_cases hp : p.1 < p.2
      · have hcont_p : ContinuousOn
            (fun x => ‖(if hx : x ∈ closure (componentRegion g.G g.Y p.2) then
                  g.gradPhiAt p.2 hx else 0) -
                (if hx : x ∈ closure (componentRegion g.G g.Y p.1) then
                  g.gradPhiAt p.1 hx else 0)‖)
            (piece p) := by
          have hsub1 : piece p ⊆ closure (componentRegion g.G g.Y p.1) := by
            simp only [piece, hp, ↓reduceIte]; exact fun _ h => h.1.2
          have hsub2 : piece p ⊆ closure (componentRegion g.G g.Y p.2) := by
            simp only [piece, hp, ↓reduceIte]; exact fun _ h => h.2
          exact (((hinv_cont p.2).mono hsub2).sub ((hinv_cont p.1).mono hsub1)).norm
        have hae : (fun x => ‖g.jumpGradPhi x‖) =ᵐ[μTear.restrict (piece p)]
            fun x => ‖(if hx : x ∈ closure (componentRegion g.G g.Y p.2) then
                  g.gradPhiAt p.2 hx else 0) -
                (if hx : x ∈ closure (componentRegion g.G g.Y p.1) then
                  g.gradPhiAt p.1 hx else 0)‖ := by
          filter_upwards [ae_restrict_mem (hpiece_m p)] with x hx
          simp only [piece, hp, ↓reduceIte] at hx
          rw [g.jumpGradPhi_eq hx.1.1 hp hx.1.2 hx.2]
          simp [hx.1.2, hx.2]
        exact (hcont_p.aestronglyMeasurable (hpiece_m p)).congr hae.symm
      · have hpe : piece p = ∅ := by simp [piece, hp]
        rw [hpe, Measure.restrict_empty]
        exact aestronglyMeasurable_zero_measure _
    have hcov_reg : tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y ⊆ ⋃ p, piece p := by
      intro x hx
      have h2 := g.two_closures_of_mem_tear x hx.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have ha' : x ∈ closure (componentRegion g.G g.Y a) := by simpa [activeClosures] using ha
      have hb' : x ∈ closure (componentRegion g.G g.Y b) := by simpa [activeClosures] using hb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine Set.mem_iUnion.mpr ⟨(a, b), ?_⟩
        simp only [piece, hlt, ↓reduceIte]; exact ⟨⟨hx, ha'⟩, hb'⟩
      · refine Set.mem_iUnion.mpr ⟨(b, a), ?_⟩
        simp only [piece, hgt, ↓reduceIte]; exact ⟨⟨hx, hb'⟩, ha'⟩
    have hunion_meas :
        AEStronglyMeasurable (fun x => ‖g.jumpGradPhi x‖) (μTear.restrict (⋃ p, piece p)) :=
      aestronglyMeasurable_iUnion_iff.mpr hpiece_meas
    have hJ_zero_on : AEStronglyMeasurable (fun x => ‖g.jumpGradPhi x‖)
        (μTear.restrict (junctions g.Ω g.G g.Y)) := by
      have hae : (fun x => ‖g.jumpGradPhi x‖) =ᵐ[μTear.restrict (junctions g.Ω g.G g.Y)]
          fun _ => 0 := by
        filter_upwards [ae_restrict_mem hJ_m] with x hx
        have hnot : x ∉ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := fun h => h.2 hx
        simp [TearGeometry.jumpGradPhi, hnot]
      exact aestronglyMeasurable_const.congr hae.symm
    have hfull : μTear.restrict ((⋃ p, piece p) ∪ junctions g.Ω g.G g.Y) = μTear := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [ae_restrict_mem hTear_m] with x hx
      by_cases hxJ : x ∈ junctions g.Ω g.G g.Y
      · exact Or.inr hxJ
      · exact Or.inl (hcov_reg ⟨hx, hxJ⟩)
    rw [← hfull]
    exact aestronglyMeasurable_union_iff.mpr ⟨hunion_meas, hJ_zero_on⟩
  have hinv_meas : AEStronglyMeasurable (fun x => (‖g.jumpGradPhi x‖)⁻¹) μTear :=
    hnorm_meas.aemeasurable.inv.aestronglyMeasurable
  have hmul_meas : AEStronglyMeasurable (fun x => S.ρ x * (‖g.jumpGradPhi x‖)⁻¹) μTear :=
    hρ_meas.mul hinv_meas
  simpa only [div_eq_mul_inv] using hmul_meas

private lemma traceJump_add_ae {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u v : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq) :
    hStruct.toTearGeometry.traceJump (u + v).1 =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)]
      fun x => hStruct.toTearGeometry.traceJump u.1 x + hStruct.toTearGeometry.traceJump v.1 x := by
  set g := hStruct.toTearGeometry
  have hu := (ae_sideTrace_tendsto_on_tear hd hStruct u).1
  have hv := (ae_sideTrace_tendsto_on_tear hd hStruct v).1
  have hadd_ae : ∀ l : Fin k,
      ((u + v : sobolevH1On S _ _).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] fun y => u.1 y + v.1 y := fun l =>
    ae_restrict_of_ae_restrict_of_subset
      ((hStruct.componentRegion_subset_interior l).trans interior_subset)
      (S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_add u.1 v.1))
  filter_upwards [hu, hv] with x hxu hxv
  obtain ⟨hx, hum, hup⟩ := hxu
  obtain ⟨_, hvm, hvp⟩ := hxv
  have hadd_side : ∀ (l : Fin k) (a b : ℝ),
      Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y l, u.1 y ∂volume)
        (𝓝[>] 0) (𝓝 a) →
      Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y l, v.1 y ∂volume)
        (𝓝[>] 0) (𝓝 b) →
      sideTrace (componentRegion g.G g.Y l) (u + v).1 x = a + b := by
    intro l a b ha hb
    unfold sideTrace
    apply Filter.Tendsto.limUnder_eq
    refine (ha.add hb).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r _
    have hvol_fin : volume (Metric.ball x r ∩ componentRegion g.G g.Y l) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have : IsFiniteMeasure (volume.restrict (Metric.ball x r ∩ componentRegion g.G g.Y l)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin.lt_top⟩
    have hsub_Ω : Metric.ball x r ∩ componentRegion g.G g.Y l ⊆ S.Ω :=
      Set.inter_subset_right.trans
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
    have hint_u : IntegrableOn u.1 (Metric.ball x r ∩ componentRegion g.G g.Y l) volume :=
      ((S.memLp_volume_of_memLp_μ (Lp.memLp u.1)).mono_measure
        (Measure.restrict_mono hsub_Ω le_rfl)).integrable one_le_two
    have hint_v : IntegrableOn v.1 (Metric.ball x r ∩ componentRegion g.G g.Y l) volume :=
      ((S.memLp_volume_of_memLp_μ (Lp.memLp v.1)).mono_measure
        (Measure.restrict_mono hsub_Ω le_rfl)).integrable one_le_two
    rw [← average_add hint_u hint_v]
    exact average_congr (Filter.EventuallyEq.symm
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hadd_ae l)))
  change x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y at hx
  have hm_eq : g.traceMinus (u + v).1 x = g.traceMinus u.1 x + g.traceMinus v.1 x := by
    conv_lhs => simp only [TearGeometry.traceMinus, hx, ↓reduceDIte]
    exact hadd_side _ _ _ hum hvm
  have hp_eq : g.tracePlus (u + v).1 x = g.tracePlus u.1 x + g.tracePlus v.1 x := by
    conv_lhs => simp only [TearGeometry.tracePlus, hx, ↓reduceDIte]
    exact hadd_side _ _ _ hup hvp
  simp only [TearGeometry.traceJump, hm_eq, hp_eq]
  ring

private lemma traceJump_smul_ae {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (c : ℝ)
    (u : sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq) :
    hStruct.toTearGeometry.traceJump (c • u).1 =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)]
      fun x => c * hStruct.toTearGeometry.traceJump u.1 x := by
  set g := hStruct.toTearGeometry
  have hu := (ae_sideTrace_tendsto_on_tear hd hStruct u).1
  have hsmul_ae : ∀ l : Fin k,
      ((c • u : sobolevH1On S _ _).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] fun y => c * u.1 y := fun l => by
    have h1 := S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_smul c u.1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      ((hStruct.componentRegion_subset_interior l).trans interior_subset) h1] with y hy
    simpa [smul_eq_mul] using hy
  filter_upwards [hu] with x hxu
  obtain ⟨hx, hum, hup⟩ := hxu
  have hsmul_side : ∀ (l : Fin k) (a : ℝ),
      Tendsto (fun r => ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y l, u.1 y ∂volume)
        (𝓝[>] 0) (𝓝 a) →
      sideTrace (componentRegion g.G g.Y l) (c • u).1 x = c * a := by
    intro l a ha
    unfold sideTrace
    apply Filter.Tendsto.limUnder_eq
    refine (ha.const_mul c).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r _
    calc c * ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y l, u.1 y ∂volume
        = ⨍ y in Metric.ball x r ∩ componentRegion g.G g.Y l, c * u.1 y ∂volume :=
          (integral_const_mul c _).symm
      _ = _ := average_congr (Filter.EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hsmul_ae l)))
  change x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y at hx
  have hm_eq : g.traceMinus (c • u).1 x = c * g.traceMinus u.1 x := by
    conv_lhs => simp only [TearGeometry.traceMinus, hx, ↓reduceDIte]
    exact hsmul_side _ _ hum
  have hp_eq : g.tracePlus (c • u).1 x = c * g.tracePlus u.1 x := by
    conv_lhs => simp only [TearGeometry.tracePlus, hx, ↓reduceDIte]
    exact hsmul_side _ _ hup
  simp only [TearGeometry.traceJump, hm_eq, hp_eq]
  ring

private lemma traceJump_zero_eq {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    hStruct.toTearGeometry.traceJump ((0 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have h0 : ∀ l : Fin k, ((0 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l)]
      fun _ => (0 : ℝ) := fun l =>
    ae_restrict_of_ae_restrict_of_subset
      ((hStruct.componentRegion_subset_interior l).trans interior_subset)
      (S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_zero ℝ 2 S.μ))
  rw [hStruct.toTearGeometry.traceJump_congr_ae h0 x]
  unfold TearGeometry.traceJump TearGeometry.tracePlus TearGeometry.traceMinus sideTrace
  split_ifs
  · simp [average_zero]
  · simp

/-- Effective domain `D(Q) = { u ∈ H¹(int Ω \ Σ) : ∫_Σ (ρ [u]² / |[∇φ]|) dH^{d-1} < ∞ }` of the
discontinuous transport quadratic form (`sections/setting.tex:368`,
`sections/discontinuoustransport.tex:163`, eq. `eq:jump-domain`), proved sorry-free as a
`Submodule ℝ (Lp ℝ 2 S.μ)`. -/
def jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    Submodule ℝ (Lp ℝ 2 S.μ) where
  carrier := { u : Lp ℝ 2 S.μ |
    u ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ∧
    IntegrableOn
      (fun x => S.ρ x * (hStruct.toTearGeometry.traceJump u x) ^ 2 /
        ‖hStruct.toTearGeometry.jumpGradPhi x‖)
      (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) }
  add_mem' := by
    rintro u v ⟨hu_h1, hu_int⟩ ⟨hv_h1, hv_int⟩
    have huv_h1 := (sobolevH1On S _ _).add_mem hu_h1 hv_h1
    refine ⟨huv_h1, ?_⟩
    set g := hStruct.toTearGeometry
    set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
    have hadd := traceJump_add_ae hd hStruct ⟨u, hu_h1⟩ ⟨v, hv_h1⟩
    have hmeas_j := (ae_sideTrace_tendsto_on_tear hd hStruct ⟨u + v, huv_h1⟩).2
    have hmeas_w := aestronglyMeasurable_jumpWeight hStruct
    have hmeas : AEStronglyMeasurable
        (fun x => S.ρ x * (g.traceJump (u + v : Lp ℝ 2 S.μ) x) ^ 2 / ‖g.jumpGradPhi x‖) μTear := by
      have heq : (fun x => S.ρ x * (g.traceJump (u + v : Lp ℝ 2 S.μ) x) ^ 2 / ‖g.jumpGradPhi x‖) =
          fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump (u + v : Lp ℝ 2 S.μ) x) ^ 2 := by
        ext x; ring
      rw [heq]
      exact hmeas_w.mul (hmeas_j.pow 2)
    have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
      isOpen_interior.measurableSet.diff
        (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
    refine Integrable.mono' ((hu_int.add hv_int).const_mul 2) hmeas ?_
    filter_upwards [hadd, ae_restrict_mem hTear_m] with x hx hxTear
    have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hxTear.1)).le
    have hquot_nn : 0 ≤ S.ρ x / ‖g.jumpGradPhi x‖ := div_nonneg hρ_nn (norm_nonneg _)
    have hnonneg :
        0 ≤ S.ρ x * (g.traceJump (u + v : Lp ℝ 2 S.μ) x) ^ 2 / ‖g.jumpGradPhi x‖ := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    change S.ρ x * (hStruct.toTearGeometry.traceJump (⟨u, hu_h1⟩ + ⟨v, hv_h1⟩ :
        sobolevH1On S _ _).1 x) ^ 2 / ‖g.jumpGradPhi x‖ ≤ _
    rw [hx]
    have hsq : (g.traceJump u x + g.traceJump v x) ^ 2 ≤
        2 * ((g.traceJump u x) ^ 2 + (g.traceJump v x) ^ 2) := by
      nlinarith [sq_nonneg (g.traceJump u x - g.traceJump v x)]
    calc S.ρ x * (g.traceJump u x + g.traceJump v x) ^ 2 / ‖g.jumpGradPhi x‖
        = (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump u x + g.traceJump v x) ^ 2 := by ring
      _ ≤ (S.ρ x / ‖g.jumpGradPhi x‖) * (2 * ((g.traceJump u x) ^ 2 + (g.traceJump v x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hquot_nn
      _ = 2 * (S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖ +
            S.ρ x * (g.traceJump v x) ^ 2 / ‖g.jumpGradPhi x‖) := by ring
  zero_mem' := by
    refine ⟨(sobolevH1On S _ _).zero_mem, ?_⟩
    have h0 : (fun x => S.ρ x * (hStruct.toTearGeometry.traceJump
          ((0 : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 /
        ‖hStruct.toTearGeometry.jumpGradPhi x‖) = fun _ => 0 := by
      ext x; rw [traceJump_zero_eq hStruct x]; simp
    rw [h0]
    exact integrableOn_zero
  smul_mem' := by
    rintro c u ⟨hu_h1, hu_int⟩
    have hcu_h1 := (sobolevH1On S _ _).smul_mem c hu_h1
    refine ⟨hcu_h1, ?_⟩
    set g := hStruct.toTearGeometry
    have hsmul := traceJump_smul_ae hd hStruct c ⟨u, hu_h1⟩
    have hcongr :
        (fun x => S.ρ x * (g.traceJump (c • u : Lp ℝ 2 S.μ) x) ^ 2 / ‖g.jumpGradPhi x‖) =ᵐ[
        (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)]
        fun x => c ^ 2 * (S.ρ x * (g.traceJump u x) ^ 2 / ‖g.jumpGradPhi x‖) := by
      filter_upwards [hsmul] with x hx
      change S.ρ x * (hStruct.toTearGeometry.traceJump (c • (⟨u, hu_h1⟩ :
          sobolevH1On S _ _)).1 x) ^ 2 / ‖g.jumpGradPhi x‖ = _
      rw [hx]; ring
    exact (hu_int.const_mul (c ^ 2)).congr hcongr.symm

private lemma bulkIntegrable {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u v : jumpDomain hd S hStruct) :
    Integrable
      (fun x => ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨u.1, u.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
            ⟨v.1, v.2.1⟩ x)⟫) S.μ := by
  have hu : MemLp (weakGradOn S _ _ ⟨u.1, u.2.1⟩) 2 S.μ :=
    S.memLp_μ_of_memLp_volume (Lp.memLp _)
  have hv : MemLp (weakGradOn S _ _ ⟨v.1, v.2.1⟩) 2 S.μ :=
    S.memLp_μ_of_memLp_volume (Lp.memLp _)
  have hA_meas : ∀ i j, AEStronglyMeasurable (fun x => (hessianMatrix φ x)⁻¹ i j) S.μ := fun i j =>
    ((Matrix.measurable_iff.mp
      (measurable_matrix_inv.comp (measurable_hessianMatrix φ))) i j).aestronglyMeasurable
  have hAv_meas : AEStronglyMeasurable
      (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
        (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)) S.μ := by
    have hfun : (fun x => Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)) =
        fun x => ∑ i : Fin d,
          (∑ j : Fin d, (hessianMatrix φ x)⁻¹ i j *
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x).ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
      ext x m
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        Pi.single_apply]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (hA_meas i j).mul
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
          hv.aestronglyMeasurable)).smul aestronglyMeasurable_const
  have hmeas : AEStronglyMeasurable
      (fun x => ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫) S.μ :=
    continuous_inner.comp_aestronglyMeasurable (hu.aestronglyMeasurable.prodMk hAv_meas)
  have hAb : ∀ᵐ x ∂S.μ, ∀ w : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹ w‖ ≤ lam⁻¹ * ‖w‖ := by
    rw [S.ae_μ_iff_ae_volume_Ω, ← hStruct.volume_restrict_bulkOpen_eq]
    filter_upwards [hStruct.hessian_bounds_ae] with x hx
    exact (matrix_inv_props_of_loewner_ge hStruct.lam_pos hx.1 hx.2.1).2.2
  refine Integrable.mono' ((hu.norm.integrable_mul hv.norm).const_mul lam⁻¹) hmeas ?_
  filter_upwards [hAb] with x hx
  rw [Real.norm_eq_abs]
  calc |⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫|
      ≤ ‖weakGradOn S _ _ ⟨u.1, u.2.1⟩ x‖ *
          ‖Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖weakGradOn S _ _ ⟨u.1, u.2.1⟩ x‖ *
          (lam⁻¹ * ‖weakGradOn S _ _ ⟨v.1, v.2.1⟩ x‖) :=
        mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
    _ = lam⁻¹ * (‖weakGradOn S _ _ ⟨u.1, u.2.1⟩ x‖ *
          ‖weakGradOn S _ _ ⟨v.1, v.2.1⟩ x‖) := by ring

private lemma surfaceIntegrable {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u v : jumpDomain hd S hStruct) :
    IntegrableOn
      (fun x => S.ρ x * hStruct.toTearGeometry.traceJump u.1 x *
        hStruct.toTearGeometry.traceJump v.1 x / ‖hStruct.toTearGeometry.jumpGradPhi x‖)
      (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  set g := hStruct.toTearGeometry
  set μTear : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)
  have hmu := (ae_sideTrace_tendsto_on_tear hd hStruct ⟨u.1, u.2.1⟩).2
  have hmv := (ae_sideTrace_tendsto_on_tear hd hStruct ⟨v.1, v.2.1⟩).2
  have hmw := aestronglyMeasurable_jumpWeight hStruct
  have hmeas : AEStronglyMeasurable
      (fun x => S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖) μTear := by
    have heq : (fun x => S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖) =
        fun x => (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump u.1 x * g.traceJump v.1 x) := by
      ext x; ring
    rw [heq]
    exact hmw.mul (hmu.mul hmv)
  have hTear_m : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  refine Integrable.mono' ((u.2.2.add v.2.2).const_mul (1 / 2 : ℝ)) hmeas ?_
  filter_upwards [ae_restrict_mem hTear_m] with x hxTear
  have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hxTear.1)).le
  have hquot_nn : 0 ≤ S.ρ x / ‖g.jumpGradPhi x‖ := div_nonneg hρ_nn (norm_nonneg _)
  rw [Real.norm_eq_abs,
    show S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖ =
      (S.ρ x / ‖g.jumpGradPhi x‖) * (g.traceJump u.1 x * g.traceJump v.1 x) by ring,
    abs_mul, abs_of_nonneg hquot_nn]
  have hab : |g.traceJump u.1 x * g.traceJump v.1 x| ≤
      (1 / 2 : ℝ) * ((g.traceJump u.1 x) ^ 2 + (g.traceJump v.1 x) ^ 2) := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|g.traceJump u.1 x| - |g.traceJump v.1 x|),
      sq_abs (g.traceJump u.1 x), sq_abs (g.traceJump v.1 x)]
  calc (S.ρ x / ‖g.jumpGradPhi x‖) * |g.traceJump u.1 x * g.traceJump v.1 x|
      ≤ (S.ρ x / ‖g.jumpGradPhi x‖) *
          ((1 / 2 : ℝ) * ((g.traceJump u.1 x) ^ 2 + (g.traceJump v.1 x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hab hquot_nn
    _ = (1 / 2 : ℝ) * (S.ρ x * (g.traceJump u.1 x) ^ 2 / ‖g.jumpGradPhi x‖ +
          S.ρ x * (g.traceJump v.1 x) ^ 2 / ‖g.jumpGradPhi x‖) := by ring

/-- Symmetric bilinear form associated with `Q` in `thm:jumps` (`sections/setting.tex:371`):
`Q(u, v) = ∫_{Ω \ Σ} ∇u · H⁻¹ ∇v dμ + ∫_Σ (ρ [u][v] / |[∇φ]|) dH^{d-1}`. -/
noncomputable def jumpBilinForm {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    jumpDomain hd S hStruct →ₗ[ℝ] jumpDomain hd S hStruct →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v =>
        (∫ x, ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
            ⟨u.1, u.2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
              ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) +
        (∫ x in tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y,
          S.ρ x * hStruct.toTearGeometry.traceJump u.1 x *
            hStruct.toTearGeometry.traceJump v.1 x /
            ‖hStruct.toTearGeometry.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
      map_add' := fun v₁ v₂ => by
        set g := hStruct.toTearGeometry
        have hwg : (weakGradOn S _ _ ⟨(v₁ + v₂).1, (v₁ + v₂).2.1⟩ :
            Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
            fun x => weakGradOn S _ _ ⟨v₁.1, v₁.2.1⟩ x +
              weakGradOn S _ _ ⟨v₂.1, v₂.2.1⟩ x := by
          have heq : (⟨(v₁ + v₂).1, (v₁ + v₂).2.1⟩ : sobolevH1On S _ _) =
              ⟨v₁.1, v₁.2.1⟩ + ⟨v₂.1, v₂.2.1⟩ := rfl
          rw [heq, map_add]
          exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_add _ _)
        have hbulk : (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
              Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
                (weakGradOn S _ _ ⟨(v₁ + v₂).1, (v₁ + v₂).2.1⟩ x)⟫ ∂S.μ) =
            (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
              Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
                (weakGradOn S _ _ ⟨v₁.1, v₁.2.1⟩ x)⟫ ∂S.μ) +
            (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
              Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
                (weakGradOn S _ _ ⟨v₂.1, v₂.2.1⟩ x)⟫ ∂S.μ) := by
          rw [← integral_add (bulkIntegrable hd S hStruct u v₁)
            (bulkIntegrable hd S hStruct u v₂)]
          refine integral_congr_ae ?_
          filter_upwards [hwg] with x hx
          rw [hx, map_add, inner_add_right]
        have hsurf : (∫ x in tear g.Ω g.G g.Y,
              S.ρ x * g.traceJump u.1 x * g.traceJump (v₁ + v₂).1 x / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
            (∫ x in tear g.Ω g.G g.Y,
              S.ρ x * g.traceJump u.1 x * g.traceJump v₁.1 x / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
            (∫ x in tear g.Ω g.G g.Y,
              S.ρ x * g.traceJump u.1 x * g.traceJump v₂.1 x / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
          rw [← integral_add (surfaceIntegrable hd S hStruct u v₁)
            (surfaceIntegrable hd S hStruct u v₂)]
          refine integral_congr_ae ?_
          filter_upwards [traceJump_add_ae hd hStruct ⟨v₁.1, v₁.2.1⟩ ⟨v₂.1, v₂.2.1⟩] with x hx
          change S.ρ x * g.traceJump u.1 x *
              g.traceJump (⟨v₁.1, v₁.2.1⟩ + ⟨v₂.1, v₂.2.1⟩ : sobolevH1On S _ _).1 x /
              ‖g.jumpGradPhi x‖ = _
          rw [hx]; ring
        rw [hbulk, hsurf]; ring
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        set g := hStruct.toTearGeometry
        have hwg : (weakGradOn S _ _ ⟨(c • v).1, (c • v).2.1⟩ :
            Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
            fun x => c • weakGradOn S _ _ ⟨v.1, v.2.1⟩ x := by
          have heq : (⟨(c • v).1, (c • v).2.1⟩ : sobolevH1On S _ _) =
              c • ⟨v.1, v.2.1⟩ := rfl
          rw [heq, map_smul]
          exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_smul c _)
        have hbulk : (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
              Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
                (weakGradOn S _ _ ⟨(c • v).1, (c • v).2.1⟩ x)⟫ ∂S.μ) =
            c * ∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
              Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
                (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hwg] with x hx
          rw [hx, map_smul, real_inner_smul_right]
        have hsurf : (∫ x in tear g.Ω g.G g.Y,
              S.ρ x * g.traceJump u.1 x * g.traceJump (c • v).1 x / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
            c * ∫ x in tear g.Ω g.G g.Y,
              S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [traceJump_smul_ae hd hStruct c ⟨v.1, v.2.1⟩] with x hx
          change S.ρ x * g.traceJump u.1 x *
              g.traceJump (c • (⟨v.1, v.2.1⟩ : sobolevH1On S _ _)).1 x /
              ‖g.jumpGradPhi x‖ = _
          rw [hx]; ring
        rw [hbulk, hsurf]; ring }
  map_add' u₁ u₂ := by
    ext v
    set g := hStruct.toTearGeometry
    have hwg : (weakGradOn S _ _ ⟨(u₁ + u₂).1, (u₁ + u₂).2.1⟩ :
        Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
        fun x => weakGradOn S _ _ ⟨u₁.1, u₁.2.1⟩ x +
          weakGradOn S _ _ ⟨u₂.1, u₂.2.1⟩ x := by
      have heq : (⟨(u₁ + u₂).1, (u₁ + u₂).2.1⟩ : sobolevH1On S _ _) =
          ⟨u₁.1, u₁.2.1⟩ + ⟨u₂.1, u₂.2.1⟩ := rfl
      rw [heq, map_add]
      exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_add _ _)
    have hbulk : (∫ x, ⟪weakGradOn S _ _ ⟨(u₁ + u₂).1, (u₁ + u₂).2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) =
        (∫ x, ⟪weakGradOn S _ _ ⟨u₁.1, u₁.2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) +
        (∫ x, ⟪weakGradOn S _ _ ⟨u₂.1, u₂.2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) := by
      rw [← integral_add (bulkIntegrable hd S hStruct u₁ v)
        (bulkIntegrable hd S hStruct u₂ v)]
      refine integral_congr_ae ?_
      filter_upwards [hwg] with x hx
      rw [hx, inner_add_left]
    have hsurf : (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * g.traceJump (u₁ + u₂).1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
        (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * g.traceJump u₁.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) +
        (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * g.traceJump u₂.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← integral_add (surfaceIntegrable hd S hStruct u₁ v)
        (surfaceIntegrable hd S hStruct u₂ v)]
      refine integral_congr_ae ?_
      filter_upwards [traceJump_add_ae hd hStruct ⟨u₁.1, u₁.2.1⟩ ⟨u₂.1, u₂.2.1⟩] with x hx
      change S.ρ x * g.traceJump (⟨u₁.1, u₁.2.1⟩ + ⟨u₂.1, u₂.2.1⟩ : sobolevH1On S _ _).1 x *
          g.traceJump v.1 x / ‖g.jumpGradPhi x‖ = _
      rw [hx]; ring
    change (_ : ℝ) + _ = ((_ : ℝ) + _) + ((_ : ℝ) + _)
    rw [hbulk, hsurf]; ring
  map_smul' c u := by
    ext v
    set g := hStruct.toTearGeometry
    have hwg : (weakGradOn S _ _ ⟨(c • u).1, (c • u).2.1⟩ :
        Lp _ 2 (volume.restrict S.Ω)) =ᵐ[S.μ]
        fun x => c • weakGradOn S _ _ ⟨u.1, u.2.1⟩ x := by
      have heq : (⟨(c • u).1, (c • u).2.1⟩ : sobolevH1On S _ _) =
          c • ⟨u.1, u.2.1⟩ := rfl
      rw [heq, map_smul]
      exact S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_smul c _)
    have hbulk : (∫ x, ⟪weakGradOn S _ _ ⟨(c • u).1, (c • u).2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) =
        c * ∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
          Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
            (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hwg] with x hx
      rw [hx, real_inner_smul_left]
    have hsurf : (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * g.traceJump (c • u).1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
        c * ∫ x in tear g.Ω g.G g.Y,
          S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [traceJump_smul_ae hd hStruct c ⟨u.1, u.2.1⟩] with x hx
      change S.ρ x * g.traceJump (c • (⟨u.1, u.2.1⟩ : sobolevH1On S _ _)).1 x *
          g.traceJump v.1 x / ‖g.jumpGradPhi x‖ = _
      rw [hx]; ring
    change (_ : ℝ) + _ = c * ((_ : ℝ) + _)
    rw [hbulk, hsurf]; ring

lemma jumpBilinForm_symm {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u v : jumpDomain hd S hStruct) :
    jumpBilinForm hd S hStruct u v = jumpBilinForm hd S hStruct v u := by
  set g := hStruct.toTearGeometry
  have hsymm : ∀ᵐ x ∂S.μ, (hessianMatrix φ x)⁻¹.IsHermitian := by
    rw [S.ae_μ_iff_ae_volume_Ω, ← hStruct.volume_restrict_bulkOpen_eq]
    filter_upwards [hStruct.hessian_bounds_ae] with x hx
    exact (matrix_inv_props_of_loewner_ge hStruct.lam_pos hx.1 hx.2.1).1
  have hbulk : (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨v.1, v.2.1⟩ x)⟫ ∂S.μ) =
      ∫ x, ⟪weakGradOn S _ _ ⟨v.1, v.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x)⟫ ∂S.μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsymm] with x hx
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff (A := (hessianMatrix φ x)⁻¹)).mpr hx
    rw [real_inner_comm, ← hsym]
  have hsurf : (∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump u.1 x * g.traceJump v.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump v.1 x * g.traceJump u.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  change (_ : ℝ) + _ = (_ : ℝ) + _
  rw [hbulk, hsurf]

/-- The discontinuous continuum quadratic form `Q` of `thm:jumps` (`sections/setting.tex:367`):
`Q(u) = ∫_{Ω \ Σ} ∇u · H⁻¹ ∇u dμ + ∫_Σ (ρ [u]² / |[∇φ]|) dH^{d-1}` on `D(Q) = jumpDomain`,
constructed completely sorry-free as a `Framework.NonnegQuadraticForm (Lp ℝ 2 S.μ)`. -/
noncomputable def jumpQuadraticForm {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    NonnegQuadraticForm (Lp ℝ 2 S.μ) where
  domain := jumpDomain hd S hStruct
  form :=
    { toFun := fun u => jumpBilinForm hd S hStruct u u
      toFun_smul := fun c u => by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      exists_companion' := ⟨(2 : ℝ) • jumpBilinForm hd S hStruct, fun u v => by
        simp only [LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
          jumpBilinForm_symm hd S hStruct v u]
        ring⟩ }
  nonneg := fun u => by
    set g := hStruct.toTearGeometry
    change (0 : ℝ) ≤ (∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x)⟫ ∂S.μ) +
      (∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump u.1 x * g.traceJump u.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
    have hpsd : ∀ᵐ x ∂S.μ, (hessianMatrix φ x)⁻¹.PosSemidef := by
      rw [S.ae_μ_iff_ae_volume_Ω, ← hStruct.volume_restrict_bulkOpen_eq]
      filter_upwards [hStruct.hessian_bounds_ae] with x hx
      exact (matrix_inv_props_of_loewner_ge hStruct.lam_pos hx.1 hx.2.1).2.1
    have hbulk : 0 ≤ ∫ x, ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x)⟫ ∂S.μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpsd] with x hx
      have hnn := hx.dotProduct_mulVec_nonneg (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x).ofLp
      have heq : ⟪weakGradOn S _ _ ⟨u.1, u.2.1⟩ x,
            Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
              (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x)⟫ =
          (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x).ofLp ⬝ᵥ
            ((hessianMatrix φ x)⁻¹ *ᵥ (weakGradOn S _ _ ⟨u.1, u.2.1⟩ x).ofLp) := by
        simp only [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin]
        refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [heq]; simpa using hnn
    have hsurf : 0 ≤ ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump u.1 x * g.traceJump u.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine setIntegral_nonneg
        (isOpen_interior.measurableSet.diff
          (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet))
        fun x hx => ?_
      have hρ : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx.1)).le
      have hsq : 0 ≤ g.traceJump u.1 x * g.traceJump u.1 x := mul_self_nonneg _
      have heq : S.ρ x * g.traceJump u.1 x * g.traceJump u.1 x / ‖g.jumpGradPhi x‖ =
          S.ρ x * (g.traceJump u.1 x * g.traceJump u.1 x) / ‖g.jumpGradPhi x‖ := by ring
      rw [heq]
      exact div_nonneg (mul_nonneg hρ hsq) (norm_nonneg _)
    exact add_nonneg hbulk hsurf

lemma jumpQuadraticForm_polar_eq {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u v : (jumpQuadraticForm hd S hStruct).domain) :
    (jumpQuadraticForm hd S hStruct).polar u v = jumpBilinForm hd S hStruct u v := by
  let u' : jumpDomain hd S hStruct := u
  let v' : jumpDomain hd S hStruct := v
  rw [NonnegQuadraticForm.polar_eq_quarter]
  change (1 / 4 : ℝ) * (jumpBilinForm hd S hStruct (u' + v') (u' + v') -
      jumpBilinForm hd S hStruct (u' - v') (u' - v')) = jumpBilinForm hd S hStruct u' v'
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    jumpBilinForm_symm hd S hStruct v' u']
  ring

private lemma sideTrace_of_continuous {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure U) :
    sideTrace U g x = g x := by
  unfold sideTrace
  apply Filter.Tendsto.limUnder_eq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hne : (Metric.ball x r ∩ U).Nonempty := by
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx r hr.1
    exact ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hyU⟩
  have hvol_pos : 0 < volume (Metric.ball x r ∩ U) :=
    (Metric.isOpen_ball.inter hU_open).measure_pos volume hne
  have hvol_fin : volume (Metric.ball x r ∩ U) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hint : IntegrableOn g (Metric.ball x r ∩ U) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  have hconst : (⨍ _ in Metric.ball x r ∩ U, g x ∂volume) = g x :=
    setAverage_const hvol_pos.ne' hvol_fin (g x)
  rw [Real.dist_eq, ← hconst, ← average_sub hint (integrableOn_const hvol_fin)]
  have habs_le : |⨍ y in Metric.ball x r ∩ U, (g y - g x) ∂volume| ≤
      ⨍ y in Metric.ball x r ∩ U, |g y - g x| ∂volume := by
    simp_rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm (fun y => g y - g x)
  have hbound : (⨍ y in Metric.ball x r ∩ U, |g y - g x| ∂volume) ≤ ε / 2 := by
    have hint_abs : IntegrableOn (fun y => |g y - g x|) (Metric.ball x r ∩ U) volume :=
      (hint.sub (integrableOn_const hvol_fin)).norm
    have hconst_eps : (⨍ _ in Metric.ball x r ∩ U, (ε / 2) ∂volume) = ε / 2 :=
      setAverage_const hvol_pos.ne' hvol_fin (ε / 2)
    have hinv_ne : ((volume.restrict (Metric.ball x r ∩ U)) Set.univ)⁻¹ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ, ENNReal.inv_ne_top]
      exact hvol_pos.ne'
    rw [← hconst_eps]
    refine integral_mono_ae (hint_abs.smul_measure hinv_ne)
      ((integrableOn_const hvol_fin).smul_measure hinv_ne) ?_
    have hsmul : ∀ᵐ y ∂(((volume.restrict (Metric.ball x r ∩ U)) Set.univ)⁻¹ •
        volume.restrict (Metric.ball x r ∩ U)), y ∈ Metric.ball x r ∩ U := by
      have h1 : ∀ᵐ y ∂volume.restrict (Metric.ball x r ∩ U), y ∈ Metric.ball x r ∩ U :=
        ae_restrict_mem (Metric.isOpen_ball.inter hU_open).measurableSet
      exact Measure.ae_smul_measure h1 _
    filter_upwards [hsmul] with y hy
    rw [← Real.dist_eq]
    exact (hball ((Metric.mem_ball.mp hy.1).trans hr.2)).le
  exact (habs_le.trans hbound).trans_lt (half_lt_self hε)

private lemma traceJump_of_continuous {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    hStruct.toTearGeometry.traceJump f x = 0 := by
  set g := hStruct.toTearGeometry
  have hopen : ∀ l, IsOpen (componentRegion g.G g.Y l) := hStruct.isOpen_componentRegion
  unfold TearGeometry.traceJump TearGeometry.tracePlus TearGeometry.traceMinus
  split_ifs with hx
  · dsimp only
    set S_act := activeClosures g.G g.Y x
    have hne : S_act.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    have hmin_cl : x ∈ closure (componentRegion g.G g.Y (S_act.min' hne)) := by
      have hm : S_act.min' hne ∈ S_act := S_act.min'_mem hne
      simpa [S_act, activeClosures] using hm
    have hmax_cl : x ∈ closure (componentRegion g.G g.Y (S_act.max' hne)) := by
      have hm : S_act.max' hne ∈ S_act := S_act.max'_mem hne
      simpa [S_act, activeClosures] using hm
    rw [sideTrace_of_continuous (hopen _) hf hmax_cl,
      sideTrace_of_continuous (hopen _) hf hmin_cl, sub_self]
  · simp

/-- Constant functions belong to `jumpDomain` with zero weak gradient and zero jump
(sorry-free). -/
lemma const_mem_jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) (c : ℝ) :
    Lp.const 2 S.μ c ∈ jumpDomain hd S hStruct := by
  have : NeZero d := ⟨by omega⟩
  have hwg : HasWeakGradientOn hStruct.bulkOpen (Lp.const 2 S.μ c)
      (0 : Lp _ 2 (volume.restrict S.Ω)) :=
    (hasWeakGradientOn_const S c).mono_open hStruct.bulkOpen_subset_interior
  refine ⟨⟨0, hwg⟩, ?_⟩
  have hj0 : ∀ x, hStruct.toTearGeometry.traceJump (Lp.const 2 S.μ c) x = 0 := by
    intro x
    have hae : ∀ l, (Lp.const 2 S.μ c : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l)]
        fun _ => c := fun l =>
      ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
        (S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_const 2 S.μ c))
    rw [hStruct.toTearGeometry.traceJump_congr_ae hae x]
    exact traceJump_of_continuous hStruct continuous_const x
  have hfun : (fun x => S.ρ x * (hStruct.toTearGeometry.traceJump (Lp.const 2 S.μ c) x) ^ 2 /
      ‖hStruct.toTearGeometry.jumpGradPhi x‖) = fun _ => 0 := by
    ext x; rw [hj0 x]; simp
  rw [hfun]
  exact integrableOn_zero

/-- Constant invariance `Q(u + c • 1) = Q(u)` (`sections/discontinuoustransport.tex:464`,
feeding `prop_convergence_L2` directly, sorry-free). -/
lemma jumpQuadraticForm_add_const {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : (jumpQuadraticForm hd S hStruct).domain) (c : ℝ) :
    (jumpQuadraticForm hd S hStruct).form
      (u + c • ⟨Lp.const 2 S.μ (1 : ℝ), const_mem_jumpDomain hd S hStruct 1⟩) =
      (jumpQuadraticForm hd S hStruct).form u := by
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set oneD : jumpDomain hd S hStruct :=
    ⟨Lp.const 2 S.μ (1 : ℝ), const_mem_jumpDomain hd S hStruct 1⟩
  have hone_wg : weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
      ⟨oneD.1, oneD.2.1⟩ = 0 :=
    weakGradOn_unique S _ _ _ ((hasWeakGradientOn_const S 1).mono_open
      hStruct.bulkOpen_subset_interior)
  have hone_jump : ∀ x, g.traceJump oneD.1 x = 0 := by
    intro x
    have hae : ∀ l, (oneD.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] fun _ => (1 : ℝ) := fun l =>
      ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
        (S.ae_μ_iff_ae_volume_Ω.mp (Lp.coeFn_const 2 S.μ 1))
    rw [g.traceJump_congr_ae hae x]
    exact traceJump_of_continuous hStruct continuous_const x
  have hbilin_zero : ∀ w : jumpDomain hd S hStruct, jumpBilinForm hd S hStruct oneD w = 0 := by
    intro w
    change (∫ x, ⟪weakGradOn S _ _ ⟨oneD.1, oneD.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨w.1, w.2.1⟩ x)⟫ ∂S.μ) +
      (∫ x in tear g.Ω g.G g.Y, S.ρ x * g.traceJump oneD.1 x *
        g.traceJump w.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) = 0
    have hb : (∫ x, ⟪weakGradOn S _ _ ⟨oneD.1, oneD.2.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S _ _ ⟨w.1, w.2.1⟩ x)⟫ ∂S.μ) = 0 := by
      rw [hone_wg]
      have h0 : (0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict S.Ω)) =ᵐ[S.μ] 0 :=
        S.ae_μ_iff_ae_volume_Ω.mpr (Lp.coeFn_zero _ 2 _)
      calc ∫ x, ⟪(0 : Lp _ 2 (volume.restrict S.Ω)) x, _⟫ ∂S.μ
          = ∫ _, (0 : ℝ) ∂S.μ := integral_congr_ae (h0.mono fun x hx => by
              dsimp only; rw [hx]; simp)
        _ = 0 := integral_zero _ _
    have hs : (∫ x in tear g.Ω g.G g.Y, S.ρ x * g.traceJump oneD.1 x *
        g.traceJump w.1 x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
      have h0 : (fun x => S.ρ x * g.traceJump oneD.1 x *
          g.traceJump w.1 x / ‖g.jumpGradPhi x‖) =
          fun _ => 0 := by ext x; rw [hone_jump x]; simp
      rw [h0, integral_zero]
    rw [hb, hs, add_zero]
  let u' : jumpDomain hd S hStruct := u
  change jumpBilinForm hd S hStruct (u' + c • oneD) (u' + c • oneD) =
    jumpBilinForm hd S hStruct u' u'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hbilin_zero, jumpBilinForm_symm hd S hStruct u' oneD]
  ring

/-- Density of `D(Q) = jumpDomain` in `Lp ℝ 2 S.μ` (`sections/setting.tex:369`,
`sections/discontinuoustransport.tex:464`), proved completely sorry-free using pure Mathlib
via `C_c^∞(ℝ^d) ⊆ sobolevH1 S ⊆ jumpDomain` and `Lp.dense_hasCompactSupport_contDiff`. -/
lemma dense_jumpDomain {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    Dense ((jumpQuadraticForm hd S hStruct).domain : Set (Lp ℝ 2 S.μ)) := by
  have : NeZero d := ⟨by omega⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (μ := S.μ) (p := 2) (by norm_num)
  refine hdense.mono ?_
  rintro f ⟨g, hfg, hg_supp, hg_diff⟩
  obtain ⟨hg_mem, ⟨gw, hgw⟩, _⟩ := contDiff_hasCompactSupport_mem_sobolevH1 S hg_diff hg_supp
  have hfeq : f = hg_mem.toLp := Lp.ext (hfg.trans hg_mem.coeFn_toLp.symm)
  rw [hfeq]
  refine ⟨⟨gw, hgw.mono_open hStruct.bulkOpen_subset_interior⟩, ?_⟩
  have hj0 : ∀ x, hStruct.toTearGeometry.traceJump hg_mem.toLp x = 0 := by
    intro x
    have hae : ∀ l, (hg_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l)]
        g :=
      fun l => ae_restrict_of_ae_restrict_of_subset
        ((hStruct.componentRegion_subset_interior l).trans interior_subset)
        (S.ae_μ_iff_ae_volume_Ω.mp hg_mem.coeFn_toLp)
    rw [hStruct.toTearGeometry.traceJump_congr_ae hae x]
    exact traceJump_of_continuous hStruct hg_diff.continuous x
  have hfun : (fun x => S.ρ x * (hStruct.toTearGeometry.traceJump hg_mem.toLp x) ^ 2 /
      ‖hStruct.toTearGeometry.jumpGradPhi x‖) = fun _ => 0 := by
    ext x; rw [hj0 x]; simp
  rw [hfun]
  exact integrableOn_zero

/-- Target-space lifted energy `Q̄(a) = ∫_{(∇φ*)⁻¹(int Ω)} ρ(∇φ*(p)) a(p) · adj(D²φ*(p)) a(p) dp`
(`sections/discontinuoustransport.tex:372,414`, eq. `eq:target-energy`). -/
noncomputable def targetEnergy {d : ℕ} (S : SourceData d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let G := gradient (legendreConj S.Ω φ)
  ∫ p in G ⁻¹' interior S.Ω,
    S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫ ∂volume

end DiscontinuousForm

end LaguerreLaplacian

end
