/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.Forms
public import LaguerreLaplacian.Jumps.JumpStructure
public import LaguerreLaplacian.Transport.SampleGeometry

import LaguerreLaplacian.Analysis.MoreauProximal
import LaguerreLaplacian.Jumps.AffineLiftLipschitz
import LaguerreLaplacian.Jumps.JumpDense
import LaguerreLaplacian.Jumps.JumpLower
import LaguerreLaplacian.Jumps.LiftedHessian
import LaguerreLaplacian.Jumps.LiftedHessianPhi
import LaguerreLaplacian.Transport.Recovery
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovery Sequences under Discontinuous Transport (`lem:jump-recovery`)

Complete, sorry-free proof of **Lemma 5.4 (`lem:jump-recovery` (a) and (b),
`sections/discontinuoustransport.tex:325-458`)** under `(H1)`, `(H2)`, and `(J)`.

- Part (a) (`lem_jump_recovery_a_of_struct` / `lem_jump_recovery_a`): target-space sampling
  upper bound via `lem_sample_geometry` (`Transport.SampleGeometry`), `lem_lifted_hessian` (a)-(b),
  and `lem_lifted_hessian_phi` (b).
- Part (b) (`lem_jump_recovery_b_of_struct` / `lem_jump_recovery_b`): affine lift
  (`Jumps.AffineLiftLipschitz.jump_lift_lipschitz`), `L²` target-energy convergence via
  mollification (`ext_mollify_lipschitz`), `lem_jump_dense`, `lem_jump_lower`, and diagonal
  extraction.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

/-! ## Section 1: Elementary Matrix, Measure, Cutoff, and Weak-Gradient Helpers -/

section ElementaryHelpers

private lemma frobInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma frobInner_outerProd_outerProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    frobInner (outerProd u u) (outerProd v v) = ⟪u, v⟫ ^ 2 := by
  simp only [frobInner, outerProd, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma toEuclideanLin_apply_ofLp' {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin M v).ofLp = M *ᵥ v.ofLp := rfl

private lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v.ofLp) i = v.ofLp i
  simp

private lemma inner_single_toEuclideanLin_single {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    ⟪EuclideanSpace.single m (1 : ℝ),
      Matrix.toEuclideanLin M (EuclideanSpace.single m (1 : ℝ))⟫ = M m m := by
  rw [EuclideanSpace.inner_single_left]
  change (1 : ℝ) * (M *ᵥ (EuclideanSpace.single m (1 : ℝ)).ofLp) m = M m m
  rw [one_mul, Matrix.mulVec, dotProduct]
  have hsingle : ∀ j : Fin d, (EuclideanSpace.single m (1 : ℝ)).ofLp j = if j = m then 1 else 0 :=
    fun j => by simp [PiLp.single_apply, eq_comm]
  simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma measurable_fderivMatrix_entry' {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Measurable (fun p => fderivMatrix F p i j) := by
  have hentry : (fun p => fderivMatrix F p i j) =
      fun p => ((fderiv ℝ F p) (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
    ext p
    have hlin : fderiv ℝ F p (EuclideanSpace.single j (1 : ℝ)) =
        Matrix.toEuclideanLin (fderivMatrix F p) (EuclideanSpace.single j (1 : ℝ)) := by
      unfold fderivMatrix
      exact congrArg
        (fun L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) =>
          L (EuclideanSpace.single j (1 : ℝ)))
        (Matrix.toEuclideanLin.apply_symm_apply _).symm
    rw [hlin, toEuclideanLin_apply_ofLp', Matrix.mulVec, dotProduct]
    have hsingle : ∀ k : Fin d, (EuclideanSpace.single j (1 : ℝ)).ofLp k = if k = j then 1 else 0 :=
      fun k => by simp [PiLp.single_apply, eq_comm]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hentry]
  exact (PiLp.continuous_apply 2 _ i).measurable.comp
    (measurable_fderiv_apply_const ℝ F (EuclideanSpace.single j (1 : ℝ)))

private lemma measurable_fderivMatrix_adjugate_entry' {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Measurable (fun p => (fderivMatrix F p).adjugate i j) := by
  have hentry : (fun p => (fderivMatrix F p).adjugate i j) =
      fun p => ∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ •
          ∏ k : Fin d, ((fderivMatrix F p).updateRow j (Pi.single i 1)) (σ k) k := by
    ext p
    rw [Matrix.adjugate_apply, Matrix.det_apply]
  rw [hentry]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  refine Measurable.const_smul (Finset.measurable_prod Finset.univ fun k _ => ?_) _
  by_cases hkj : σ k = j
  · simp only [hkj, Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hkj]
    exact measurable_fderivMatrix_entry' F (σ k) k

private lemma measurable_indicator_of_continuousOn_isClosed {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {C : Set X} (hC : IsClosed C) {f : X → Y} (hf : ContinuousOn f C) :
    Measurable (C.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hpre_open : IsOpen ((C.domRestrict f) ⁻¹' U) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hpre_open
  have hinter : C ∩ f ⁻¹' U = C ∩ V := by
    ext x
    constructor
    · rintro ⟨hxC, hxU⟩
      have hx' : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → X) ⁻¹' V := by
        rw [hV_eq]; exact hxU
      exact ⟨hxC, hx'⟩
    · rintro ⟨hxC, hxV⟩
      have hx' : (⟨x, hxC⟩ : C) ∈ (C.domRestrict f) ⁻¹' U := by
        rw [← hV_eq]; exact hxV
      exact ⟨hxC, hx'⟩
  have heq : C.indicator f ⁻¹' U = if (0 : Y) ∈ U then (C ∩ f ⁻¹' U) ∪ Cᶜ else C ∩ f ⁻¹' U := by
    ext x
    by_cases hxC : x ∈ C <;> by_cases h0 : (0 : Y) ∈ U <;>
      simp [Set.indicator, hxC, h0]
  rw [heq, hinter]
  split_ifs
  · exact (hC.measurableSet.inter hV_open.measurableSet).union hC.measurableSet.compl
  · exact hC.measurableSet.inter hV_open.measurableSet

private lemma memLp_iUnion_fintype {α E : Type*} {ι : Type*} [Finite ι]
    [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {U : ι → Set α} {f : α → E}
    (hf : ∀ i, MemLp f p (μ.restrict (U i))) :
    MemLp f p (μ.restrict (⋃ i, U i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hgen : ∀ s : Finset ι, MemLp f p (μ.restrict (⋃ i ∈ s, U i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Measure.restrict_empty]
      exact memLp_measure_zero
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hf a).add_measure ih).mono_measure (Measure.restrict_union_le _ _)
  have heq : (⋃ i, U i) = ⋃ i ∈ Finset.univ, U i := by ext x; simp
  rw [heq]
  exact hgen Finset.univ

private lemma frobInner_outerProd_eq_inner {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (outerProd v v) M = ⟪v, Matrix.toEuclideanLin M v⟫ := by
  simp only [frobInner, outerProd, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, toEuclideanLin_apply_ofLp', Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma frobInner_outerProd_nonneg_of_posSemidef {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ frobInner (outerProd v v) M := by
  rw [frobInner_outerProd_eq_inner]
  have hnn := hM.dotProduct_mulVec_nonneg v.ofLp
  have heq : ⟪v, Matrix.toEuclideanLin M v⟫ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      toEuclideanLin_apply_ofLp']
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  simpa using hnn

private lemma adjugate_conj_unitary' {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ) * D * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ) * D.adjugate * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdet_sq :
      (U : Matrix (Fin d) (Fin d) ℝ).det * (U : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    have h := congrArg Matrix.det hU_mul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h
    exact h
  have hadj_U : (U : Matrix (Fin d) (Fin d) ℝ).adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h1 := Matrix.mul_adjugate (U : Matrix (Fin d) (Fin d) ℝ)
    have h2 : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ).adjugate) =
        (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ).det • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      congrArg ((U : Matrix (Fin d) (Fin d) ℝ)ᴴ * ·) h1
    rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  have hadj_UH : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ.adjugate =
      (U : Matrix (Fin d) (Fin d) ℝ).det • (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← Matrix.adjugate_conjTranspose, hadj_U, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_UH, hadj_U,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet_sq, one_smul,
    Matrix.mul_assoc]

/-- If `0 ≤ M ≤ C • I` (in Loewner order), then `0 ≤ adj M ≤ C^(d - 1) • I`. -/
private lemma adjugate_posSemidef_le_of_bounds {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hM_psd : M.PosSemidef) (hM_le : M ≤ C • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    M.adjugate.PosSemidef ∧
    M.adjugate ≤ (C ^ (d - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  set U := hM_herm.eigenvectorUnitary
  set ev := hM_herm.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := fun i => hM_psd.eigenvalues_nonneg i
  have hev_le : ∀ i, ev i ≤ C := by
    intro i
    have hsub : (C • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef := Matrix.le_iff.mp hM_le
    have hnn := hsub.dotProduct_mulVec_nonneg (hM_herm.eigenvectorBasis i).ofLp
    have heig := hM_herm.mulVec_eigenvectorBasis i
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
    have hdot1 : (hM_herm.eigenvectorBasis i).ofLp ⬝ᵥ (hM_herm.eigenvectorBasis i).ofLp = 1 := by
      have h1 := hM_herm.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hM_herm.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
      simpa [dotProduct, sq] using hsq
    have hdot2 :
        (hM_herm.eigenvectorBasis i).ofLp ⬝ᵥ (M *ᵥ (hM_herm.eigenvectorBasis i).ofLp) = ev i := by
      rw [heig, dotProduct_smul, smul_eq_mul, hdot1, mul_one]
    rw [hdot1, hdot2, mul_one] at hnn
    linarith
  have hspec : M = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal ev *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    have h := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hadj : M.adjugate = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i => ∏ j ∈ Finset.univ.erase i, ev j) *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    rw [hspec, adjugate_conj_unitary' U (Matrix.diagonal ev), Matrix.adjugate_diagonal]
  have hprod_nn : ∀ i : Fin d, 0 ≤ ∏ j ∈ Finset.univ.erase i, ev j :=
    fun i => Finset.prod_nonneg fun j _ => hev_nn j
  have hprod_le : ∀ i : Fin d, ∏ j ∈ Finset.univ.erase i, ev j ≤ C ^ (d - 1) := by
    intro i
    calc
      ∏ j ∈ Finset.univ.erase i, ev j
          ≤ ∏ _j ∈ Finset.univ.erase i, C := by
            gcongr
            · exact fun j _ => hev_nn j
            · exact hev_le _
      _ = C ^ (Finset.univ.erase i).card := by rw [Finset.prod_const]
      _ = C ^ (d - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  constructor
  · rw [hadj]
    have hD_psd : (Matrix.diagonal (fun i : Fin d => ∏ j ∈ Finset.univ.erase i, ev j)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr hprod_nn
    simpa [Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)
  · rw [Matrix.le_iff]
    have hdiff : (C ^ (d - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) - M.adjugate =
        (U : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (fun i => C ^ (d - 1) - ∏ j ∈ Finset.univ.erase i, ev j) *
          (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
      rw [hadj]
      have h1 : (C ^ (d - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          (U : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun _ : Fin d => C ^ (d - 1)) *
            (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiff]
    have hD_psd : (Matrix.diagonal
        (fun i : Fin d => C ^ (d - 1) - ∏ j ∈ Finset.univ.erase i, ev j)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hprod_le i)
    simpa [Matrix.mul_assoc] using hD_psd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)

private lemma inner_posSemidef_le_smul {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hM_psd : M.PosSemidef) (hM_le : M ≤ C • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin M v⟫ ∧ ⟪v, Matrix.toEuclideanLin M v⟫ ≤ C * ‖v‖ ^ 2 := by
  have h1 : 0 ≤ ⟪v, Matrix.toEuclideanLin M v⟫ := by
    rw [← frobInner_outerProd_eq_inner]
    exact frobInner_outerProd_nonneg_of_posSemidef hM_psd v
  have h2 : 0 ≤ ⟪v, Matrix.toEuclideanLin (C • (1 : Matrix (Fin d) (Fin d) ℝ) - M) v⟫ := by
    rw [← frobInner_outerProd_eq_inner]
    exact frobInner_outerProd_nonneg_of_posSemidef (Matrix.le_iff.mp hM_le) v
  have hlin : ⟪v, Matrix.toEuclideanLin (C • (1 : Matrix (Fin d) (Fin d) ℝ) - M) v⟫ =
      C * ‖v‖ ^ 2 - ⟪v, Matrix.toEuclideanLin M v⟫ := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact ⟨h1, by linarith⟩

/-- 1D Euclidean Hausdorff measure of a line segment `[a, b]` equals `ENNReal.ofReal ‖b - a‖`. -/
private lemma euclideanHausdorffMeasure_one_segment {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (segment ℝ a b) = ENNReal.ofReal ‖b - a‖ := by
  by_cases hab : a = b
  · subst hab
    rw [segment_same, sub_self, norm_zero, ENNReal.ofReal_zero]
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, Nat.cast_one]
    have h0 : (μH[(1 : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) ({a} : Set _) = 0 :=
      (Measure.hausdorffMeasure_zero_or_top zero_lt_one {a}).resolve_right
        (by rw [Measure.hausdorffMeasure_zero_singleton]; exact ENNReal.one_ne_top)
    rw [h0, smul_zero]
  set L : ℝ := ‖b - a‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  set n : EuclideanSpace ℝ (Fin d) := L⁻¹ • (b - a)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => a + t • n
  have hγ_iso : Isometry γ := by
    refine Isometry.of_dist_eq fun t₁ t₂ => ?_
    simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hn_norm, mul_one,
      Real.norm_eq_abs]
  have hγ_img : γ '' Icc (0 : ℝ) L = segment ℝ a b := by
    ext p
    simp only [Set.mem_image, Set.mem_Icc, segment_eq_image, γ]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      refine ⟨t / L, ⟨div_nonneg ht0 hL_pos.le, (div_le_one hL_pos).mpr htL⟩, ?_⟩
      dsimp only [n]
      rw [smul_smul, show t / L = t * L⁻¹ from div_eq_mul_inv t L]
      module
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s * L, ⟨mul_nonneg hs0 hL_pos.le, by nlinarith⟩, ?_⟩
      dsimp only [n]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one]
      module
  rw [← hγ_img]
  have h1 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (γ '' Icc (0 : ℝ) L) =
      (μHE[1] : Measure ℝ) (Icc (0 : ℝ) L) := by
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, Nat.cast_one]
    rw [hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
  have h2 : (μHE[1] : Measure ℝ) (Icc (0 : ℝ) L) = volume (Icc (0 : ℝ) L) := by
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    simpa only [hfin] using
      congrArg (fun μ : Measure ℝ => μ (Icc (0 : ℝ) L))
        (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  rw [h1, h2, Real.volume_Icc, sub_zero]

/-- 1D Euclidean Hausdorff integral on a segment `[a, b]` equals the 1D Lebesgue integral along its
unit-speed parameterization (for continuous `g`). -/
private lemma setIntegral_segment_euclideanHausdorffMeasure_one_continuous {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    ∫ p in segment ℝ a b, g p ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ t in Icc (0 : ℝ) ‖b - a‖, g (a + t • (‖b - a‖⁻¹ • (b - a))) ∂volume := by
  set L : ℝ := ‖b - a‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  set n : EuclideanSpace ℝ (Fin d) := L⁻¹ • (b - a)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => a + t • n
  have hγ_iso : Isometry γ := by
    refine Isometry.of_dist_eq fun t₁ t₂ => ?_
    simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hn_norm, mul_one,
      Real.norm_eq_abs]
  have hγ_img : γ '' Icc (0 : ℝ) L = segment ℝ a b := by
    ext p
    simp only [Set.mem_image, Set.mem_Icc, segment_eq_image, γ]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      refine ⟨t / L, ⟨div_nonneg ht0 hL_pos.le, (div_le_one hL_pos).mpr htL⟩, ?_⟩
      dsimp only [n]
      rw [smul_smul, show t / L = t * L⁻¹ from div_eq_mul_inv t L]
      module
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s * L, ⟨mul_nonneg hs0 hL_pos.le, by nlinarith⟩, ?_⟩
      dsimp only [n]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one]
      module
  have hmap : Measure.map γ (volume.restrict (Icc (0 : ℝ) L)) =
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (segment ℝ a b) := by
    ext A hA
    rw [Measure.map_apply hγ_iso.continuous.measurable hA,
      Measure.restrict_apply (hγ_iso.continuous.measurable hA),
      Measure.restrict_apply hA]
    have h1 : (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (γ '' (γ ⁻¹' A ∩ Icc (0 : ℝ) L)) =
        (μHE[1] : Measure ℝ) (γ ⁻¹' A ∩ Icc (0 : ℝ) L) := by
      simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, Nat.cast_one]
      rw [hγ_iso.hausdorffMeasure_image (Or.inl zero_le_one)]
    have h2 : (μHE[1] : Measure ℝ) (γ ⁻¹' A ∩ Icc (0 : ℝ) L) =
        volume (γ ⁻¹' A ∩ Icc (0 : ℝ) L) := by
      have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      simpa only [hfin] using
        congrArg (fun μ : Measure ℝ => μ (γ ⁻¹' A ∩ Icc (0 : ℝ) L))
          (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
    have h3 : γ '' (γ ⁻¹' A ∩ Icc (0 : ℝ) L) = A ∩ segment ℝ a b := by
      rw [Set.image_preimage_inter, hγ_img]
    rw [← h2, ← h1, h3]
  rw [← hmap, integral_map hγ_iso.continuous.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Adding a constant to `φ` leaves `moreauProx` unchanged. -/
private lemma moreauProx_sub_const {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : ContinuousOn φ Ω) (hφ_conv : ConvexOn ℝ Ω φ)
    (c : ℝ) :
    moreauProx Ω (fun x => φ x - c) hΩ_comp hΩ_ne (hφ_cont.sub continuousOn_const)
        (hφ_conv.sub (concaveOn_const c hφ_conv.1)) =
      moreauProx Ω φ hΩ_comp hΩ_ne hφ_cont hφ_conv := by
  funext w
  set x₀ := moreauProx Ω (fun x => φ x - c) hΩ_comp hΩ_ne (hφ_cont.sub continuousOn_const)
    (hφ_conv.sub (concaveOn_const c hφ_conv.1)) w
  apply moreauProx_unique hΩ_comp hΩ_ne hφ_cont hφ_conv
  · exact moreauProx_mem hΩ_comp hΩ_ne (hφ_cont.sub continuousOn_const)
      (hφ_conv.sub (concaveOn_const c hφ_conv.1)) w
  · intro y hy
    have hmin : (φ x₀ - c) + 1 / 2 * ‖x₀ - w‖ ^ 2 ≤ (φ y - c) + 1 / 2 * ‖y - w‖ ^ 2 :=
      moreauProx_isMinOn hΩ_comp hΩ_ne (hφ_cont.sub continuousOn_const)
        (hφ_conv.sub (concaveOn_const c hφ_conv.1)) w hy
    change φ x₀ + 1 / 2 * ‖x₀ - w‖ ^ 2 ≤ φ y + 1 / 2 * ‖y - w‖ ^ 2
    linarith

/-- Explicit continuous compactly supported cutoff `0 ≤ ζ ≤ 1` in `interior S.Ω` equal to `1`
wherever `infDist x (frontier S.Ω) ≥ η`. -/
private lemma exists_interior_cutoff {d : ℕ} [NeZero d] (S : SourceData d)
    {η : ℝ} (hη : 0 < η) :
    ∃ ζ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ interior S.Ω ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ S.Ω, η ≤ Metric.infDist x (frontier S.Ω) → ζ x = 1) := by
  let ζ : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    by
      classical
      exact if x ∈ S.Ω then min 1 (max 0 (2 * Metric.infDist x (frontier S.Ω) / η - 1)) else 0
  have hζ_zero_near : ∀ x, x ∉ S.Ω ∨ Metric.infDist x (frontier S.Ω) < η / 2 → ζ x = 0 := by
    intro x hx
    rcases hx with hxΩ | hlt
    · simp only [ζ, hxΩ, ↓reduceIte]
    · by_cases hxΩ : x ∈ S.Ω
      · simp only [ζ, hxΩ, ↓reduceIte]
        have hle : 2 * Metric.infDist x (frontier S.Ω) / η - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hη]
          linarith
        simp [max_eq_left hle]
      · simp only [ζ, hxΩ, ↓reduceIte]
  have hζ_cont : Continuous ζ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hgt : η / 2 ≤ Metric.infDist x (frontier S.Ω)
    · by_cases hxΩ : x ∈ S.Ω
      · have hx_int : x ∈ interior S.Ω := by
          by_contra hnot
          have hfr : x ∈ frontier S.Ω := ⟨subset_closure hxΩ, hnot⟩
          have h0 : Metric.infDist x (frontier S.Ω) = 0 := Metric.infDist_zero_of_mem hfr
          linarith
        have hev : ζ =ᶠ[𝓝 x] fun y =>
            min 1 (max 0 (2 * Metric.infDist y (frontier S.Ω) / η - 1)) := by
          filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
          simp only [ζ, interior_subset hy, ↓reduceIte]
        exact ContinuousAt.congr (by fun_prop) hev.symm
      · have hev : ζ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [S.isCompact_Ω.isClosed.isOpen_compl.mem_nhds hxΩ] with y hy
          have hy' : y ∉ S.Ω := hy
          simp only [ζ, hy', ↓reduceIte]
        exact continuousAt_const.congr hev.symm
    · push Not at hgt
      have hopen : IsOpen { y | Metric.infDist y (frontier S.Ω) < η / 2 } :=
        isOpen_lt (Metric.continuous_infDist_pt (frontier S.Ω)) continuous_const
      have hev : ζ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact hζ_zero_near y (Or.inr hy)
      exact continuousAt_const.congr hev.symm
  have hK_closed : IsClosed { x ∈ S.Ω | η / 2 ≤ Metric.infDist x (frontier S.Ω) } :=
    S.isCompact_Ω.isClosed.inter
      (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier S.Ω)))
  have hK_comp : IsCompact { x ∈ S.Ω | η / 2 ≤ Metric.infDist x (frontier S.Ω) } :=
    S.isCompact_Ω.of_isClosed_subset hK_closed fun _ hx => hx.1
  have hK_sub_int : { x ∈ S.Ω | η / 2 ≤ Metric.infDist x (frontier S.Ω) } ⊆ interior S.Ω := by
    intro x ⟨hxΩ, hge⟩
    by_contra hnot
    have hfr : x ∈ frontier S.Ω := ⟨subset_closure hxΩ, hnot⟩
    have h0 : Metric.infDist x (frontier S.Ω) = 0 := Metric.infDist_zero_of_mem hfr
    linarith
  have hsupp : tsupport ζ ⊆ { x ∈ S.Ω | η / 2 ≤ Metric.infDist x (frontier S.Ω) } := by
    refine closure_minimal (fun x hx => ?_) hK_closed
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    exact hx (hζ_zero_near x hnot)
  refine ⟨ζ, hζ_cont, hK_comp.of_isClosed_subset isClosed_closure hsupp, hsupp.trans hK_sub_int,
    fun x => ?_, fun x hxΩ hge => ?_⟩
  · by_cases hxΩ : x ∈ S.Ω
    · simp only [ζ, hxΩ, ↓reduceIte]
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · simp only [ζ, hxΩ, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
  · simp only [ζ, hxΩ, ↓reduceIte]
    have h1 : 1 ≤ 2 * Metric.infDist x (frontier S.Ω) / η - 1 := by
      have : 2 ≤ 2 * Metric.infDist x (frontier S.Ω) / η := by
        rw [le_div_iff₀ hη]; linarith
      linarith
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

/-- Local Lipschitzness on open balls covering a segment `[a, b]` implies global Lipschitzness
between its endpoints `a` and `b`. -/
private lemma lipschitz_segment_of_local {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {a b : EuclideanSpace ℝ (Fin d)}
    (hloc : ∀ x ∈ segment ℝ a b, ∃ r > 0, ∀ y ∈ Metric.ball x r ∩ segment ℝ a b,
      ∀ z ∈ Metric.ball x r ∩ segment ℝ a b, |v y - v z| ≤ L * ‖y - z‖) :
    |v a - v b| ≤ L * ‖a - b‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => (1 - t) • a + t • b
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht =>
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hγ_dist : ∀ s t : ℝ, ‖γ s - γ t‖ = |s - t| * ‖a - b‖ := fun s t => by
    have heq : γ s - γ t = (t - s) • (a - b) := by dsimp [γ]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  by_cases hab : a = b
  · subst hab; simp
  have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s₁ ∈ Metric.ball t δ ∩ Icc (0 : ℝ) 1,
      ∀ s₂ ∈ Metric.ball t δ ∩ Icc (0 : ℝ) 1,
        |v (γ s₁) - v (γ s₂)| ≤ L * |s₁ - s₂| * ‖a - b‖ := by
    intro t ht
    obtain ⟨r, hr, hball⟩ := hloc (γ t) (hγ_mem t ht)
    refine ⟨r / ‖a - b‖, div_pos hr hnorm_pos, fun s₁ hs₁ s₂ hs₂ => ?_⟩
    have hm₁ : γ s₁ ∈ Metric.ball (γ t) r ∩ segment ℝ a b := by
      refine ⟨?_, hγ_mem s₁ hs₁.2⟩
      rw [Metric.mem_ball, dist_eq_norm, hγ_dist s₁ t]
      have hlt : |s₁ - t| < r / ‖a - b‖ := by simpa [Metric.mem_ball, Real.dist_eq] using hs₁.1
      exact (mul_lt_mul_of_pos_right hlt hnorm_pos).trans_eq (div_mul_cancel₀ r hnorm_pos.ne')
    have hm₂ : γ s₂ ∈ Metric.ball (γ t) r ∩ segment ℝ a b := by
      refine ⟨?_, hγ_mem s₂ hs₂.2⟩
      rw [Metric.mem_ball, dist_eq_norm, hγ_dist s₂ t]
      have hlt : |s₂ - t| < r / ‖a - b‖ := by simpa [Metric.mem_ball, Real.dist_eq] using hs₂.1
      exact (mul_lt_mul_of_pos_right hlt hnorm_pos).trans_eq (div_mul_cancel₀ r hnorm_pos.ne')
    have hle := hball (γ s₁) hm₁ (γ s₂) hm₂
    rw [hγ_dist s₁ s₂, ← mul_assoc] at hle
    exact hle
  -- Choose a uniform Lebesgue number `δ > 0` on the compact interval `[0, 1]`.
  choose r_cov hr_cov_pos hr_cov using fun t : { t : ℝ // t ∈ Icc (0 : ℝ) 1 } => hcov t.1 t.2
  have hball_cov : Icc (0 : ℝ) 1 ⊆
      ⋃ t : { t : ℝ // t ∈ Icc (0 : ℝ) 1 }, Metric.ball t.1 (r_cov t / 2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr_cov_pos ⟨t, ht⟩))⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : { t : ℝ // t ∈ Icc (0 : ℝ) 1 } => Metric.ball t.1 (r_cov t / 2))
    (fun _ => Metric.isOpen_ball) hball_cov
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := hF h0
    simp [hemp] at this
  let δ : ℝ := F.inf' hFne fun t => r_cov t / 2
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro t _
    exact half_pos (hr_cov_pos t)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ_pos
    linarith
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNp]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hstep : ∀ m : Fin N,
      |v (γ (((m.val : ℝ) + 1) / (N : ℝ))) - v (γ ((m.val : ℝ) / (N : ℝ)))| ≤
        L * (1 / (N : ℝ)) * ‖a - b‖ := by
    intro m
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    set s₁ : ℝ := (m.val : ℝ) / (N : ℝ)
    set s₂ : ℝ := ((m.val : ℝ) + 1) / (N : ℝ)
    have hs₁_mem : s₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNp.le,
        (div_le_one hNp).mpr (Nat.cast_le.mpr m.isLt.le)⟩
    have hs₂_mem : s₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by positivity) hNp.le,
        (div_le_one hNp).mpr (by exact_mod_cast Nat.succ_le_of_lt m.isLt)⟩
    obtain ⟨t, htF, hs₁_ball⟩ := Set.mem_iUnion₂.mp (hF hs₁_mem)
    have hr_t_pos : 0 < r_cov t := hr_cov_pos t
    have hδ_le : δ ≤ r_cov t / 2 := Finset.inf'_le (fun u => r_cov u / 2) htF
    have hs₁_in : s₁ ∈ Metric.ball t.1 (r_cov t) ∩ Icc (0 : ℝ) 1 :=
      ⟨Metric.ball_subset_ball (half_le_self hr_t_pos.le) hs₁_ball, hs₁_mem⟩
    have hs₂_in : s₂ ∈ Metric.ball t.1 (r_cov t) ∩ Icc (0 : ℝ) 1 := by
      refine ⟨?_, hs₂_mem⟩
      rw [Metric.mem_ball] at hs₁_ball ⊢
      have hdist12 : dist s₂ s₁ = 1 / (N : ℝ) := by
        rw [Real.dist_eq, show s₂ - s₁ = 1 / (N : ℝ) by dsimp [s₁, s₂]; ring,
          abs_of_pos (div_pos one_pos hNp)]
      calc
        dist s₂ t.1 ≤ dist s₂ s₁ + dist s₁ t.1 := dist_triangle s₂ s₁ t.1
        _ < δ + r_cov t / 2 := add_lt_add (hdist12 ▸ hstep_lt) hs₁_ball
        _ ≤ r_cov t / 2 + r_cov t / 2 := by linarith
        _ = r_cov t := add_halves (r_cov t)
    have hle := hr_cov t s₂ hs₂_in s₁ hs₁_in
    have hsub : |s₂ - s₁| = 1 / (N : ℝ) := by
      rw [show s₂ - s₁ = 1 / (N : ℝ) by dsimp [s₁, s₂]; ring, abs_of_pos (div_pos one_pos hNp)]
    rwa [hsub] at hle
  have htele : v (γ 1) - v (γ 0) =
      ∑ m : Fin N, (v (γ (((m.val : ℝ) + 1) / (N : ℝ))) - v (γ ((m.val : ℝ) / (N : ℝ)))) := by
    have hsum : ∀ n : ℕ, ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      v (γ (((i : ℝ) + 1) / (N : ℝ))) - v (γ ((i : ℝ) / (N : ℝ))))]
    have heq := hsum N (fun i => v (γ ((i : ℝ) / (N : ℝ))))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at heq
    rw [heq, div_self (Nat.cast_ne_zero.mpr hN_pos.ne')]
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  conv_lhs => rw [abs_sub_comm, ← hγ0, ← hγ1, htele]
  calc
    |∑ m : Fin N, (v (γ (((m.val : ℝ) + 1) / (N : ℝ))) - v (γ ((m.val : ℝ) / (N : ℝ))))|
        ≤ ∑ m : Fin N, |v (γ (((m.val : ℝ) + 1) / (N : ℝ))) - v (γ ((m.val : ℝ) / (N : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin N, L * (1 / (N : ℝ)) * ‖a - b‖ := Finset.sum_le_sum fun m _ => hstep m
    _ = L * ‖a - b‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          field_simp [hNne]

/-- Patching weak gradients across a finite pairwise-disjoint union of open sets. -/
private lemma hasWeakGradientOn_iUnion_disjoint {d k : ℕ}
    {U : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : ∀ l, IsOpen (U l))
    (hU_disj : Pairwise (Function.onFun Disjoint U))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hwg : ∀ l, HasWeakGradientOn ⟨U l, hU_open l⟩ f g) :
    HasWeakGradientOn ⟨⋃ l, U l, isOpen_iUnion hU_open⟩ f g := by
  have hf_mem : MemLp f 2 (volume.restrict (⋃ l, U l)) :=
    memLp_iUnion_fintype fun l => (hwg l).1
  have hg_mem : MemLp g 2 (volume.restrict (⋃ l, U l)) :=
    memLp_iUnion_fintype fun l => (hwg l).2.1
  refine ⟨hf_mem, hg_mem, fun χ => ?_⟩
  have hχ_piece : ∀ l : Fin k, ∃ χ_l : 𝓓(⟨U l, hU_open l⟩, EuclideanSpace ℝ (Fin d)),
      (∀ x, χ_l x = (U l).indicator χ x) ∧
      (∀ x ∈ U l, vecDiv χ_l x = vecDiv χ x) := by
    intro l
    set K_l : Set (EuclideanSpace ℝ (Fin d)) := tsupport χ ∩ U l
    have hK_eq : K_l = tsupport χ \ ⋃ j ∈ (Finset.univ.erase l), U j := by
      ext x
      simp only [K_l, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_erase,
        not_exists]
      constructor
      · rintro ⟨hxK, hxl⟩
        refine ⟨hxK, fun j ⟨hjl, _⟩ hxj => Set.disjoint_left.mp (hU_disj hjl) hxj hxl⟩
      · rintro ⟨hxK, hnot⟩
        refine ⟨hxK, ?_⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (χ.tsupport_subset hxK)
        by_cases hjl : j = l
        · exact hjl ▸ hj
        · exact absurd hj (hnot j ⟨hjl, Finset.mem_univ j⟩)
    have hK_closed : IsClosed K_l := by
      rw [hK_eq]
      exact isClosed_closure.sdiff (isOpen_biUnion fun j _ => hU_open j)
    have hK_comp : IsCompact K_l :=
      χ.hasCompactSupport.of_isClosed_subset hK_closed Set.inter_subset_left
    have htsupp_sub : tsupport ((U l).indicator χ) ⊆ K_l := by
      refine closure_minimal (fun x hx => ?_) hK_closed
      simp only [Function.mem_support] at hx
      by_cases hxl : x ∈ U l
      · rw [Set.indicator_of_mem hxl] at hx
        exact ⟨subset_closure hx, hxl⟩
      · rw [Set.indicator_of_notMem hxl] at hx
        exact absurd rfl hx
    have hdiff : ContDiff ℝ ∞ ((U l).indicator χ) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxl : x ∈ U l
      · have hev : (U l).indicator χ =ᶠ[𝓝 x] χ := by
          filter_upwards [(hU_open l).mem_nhds hxl] with y hy
          exact Set.indicator_of_mem hy _
        exact (χ.contDiff.contDiffAt).congr_of_eventuallyEq hev
      · have hxnotK : x ∉ K_l := fun h => hxl h.2
        have hev : (U l).indicator χ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds hxnotK] with y hy
          by_contra hne
          exact hy (htsupp_sub (subset_closure hne))
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let χ_l : 𝓓(⟨U l, hU_open l⟩, EuclideanSpace ℝ (Fin d)) :=
      { toFun := (U l).indicator χ
        contDiff' := hdiff
        hasCompactSupport' := hK_comp.of_isClosed_subset isClosed_closure htsupp_sub
        tsupport_subset' := htsupp_sub.trans Set.inter_subset_right }
    refine ⟨χ_l, fun _ => rfl, fun x hxl => ?_⟩
    have hev : (χ_l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 x] χ := by
      filter_upwards [(hU_open l).mem_nhds hxl] with y hy
      exact Set.indicator_of_mem hy _
    simp only [vecDiv_eq_sum_fderiv, hev.fderiv_eq]
  choose χ_l hχ_l_eq hχ_l_div using hχ_piece
  have h_int_lhs : IntegrableOn (fun x => ⟪g x, χ x⟫) (⋃ l, U l) volume := by
    obtain ⟨C, hC⟩ :=
      χ.hasCompactSupport.exists_bound_of_continuousOn χ.contDiff.continuous.continuousOn
    have hχ_mem : MemLp χ 2 (volume.restrict (⋃ l, U l)) := by
      have hmeas : AEStronglyMeasurable χ (volume.restrict (⋃ l, U l)) :=
        χ.contDiff.continuous.aestronglyMeasurable
      have hfin : volume (tsupport χ) < ⊤ := χ.hasCompactSupport.measure_lt_top
      have hdom : MemLp ((tsupport χ).indicator (fun _ => max C 0)) 2
          (volume.restrict (⋃ l, U l)) :=
        memLp_indicator_const (2 : ℝ≥0∞) isClosed_closure.measurableSet.nullMeasurableSet (max C 0)
          (Or.inr ((Measure.restrict_apply_le _ _).trans_lt hfin).ne)
      refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport χ
      · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left C 0)
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact memLp_integrable_inner hg_mem hχ_mem
  have h_int_rhs : IntegrableOn (fun x => f x * vecDiv χ x) (⋃ l, U l) volume := by
    have hdiv_cont : Continuous (vecDiv χ) := by
      rw [show vecDiv χ = fun x =>
          ∑ i : Fin d, (fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))).ofLp i from
        funext (vecDiv_eq_sum_fderiv χ)]
      have hfd := χ.contDiff.continuous_fderiv (by simp)
      have hterm : ∀ i : Fin d,
          Continuous (fun x => (fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))).ofLp i) := fun i =>
        (PiLp.continuous_apply 2 _ i).comp
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace.single i (1 : ℝ))).continuous.comp hfd)
      fun_prop
    have hdiv_supp : HasCompactSupport (vecDiv χ) := by
      refine χ.hasCompactSupport.of_isClosed_subset isClosed_closure ?_
      refine closure_minimal (fun x hx => ?_) isClosed_closure
      by_contra hnot
      have hev : (χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : vecDiv χ x = 0 := by
        simp [vecDiv_eq_sum_fderiv, hev.fderiv_eq]
      exact hx h0
    obtain ⟨C, hC⟩ := hdiv_supp.exists_bound_of_continuousOn hdiv_cont.continuousOn
    have hdiv_mem : MemLp (vecDiv χ) 2 (volume.restrict (⋃ l, U l)) := by
      have hfin : volume (tsupport (vecDiv χ)) < ⊤ := hdiv_supp.measure_lt_top
      have hdom : MemLp ((tsupport (vecDiv χ)).indicator (fun _ => max C 0)) 2
          (volume.restrict (⋃ l, U l)) :=
        memLp_indicator_const (2 : ℝ≥0∞) isClosed_closure.measurableSet.nullMeasurableSet
          (max C 0) (Or.inr ((Measure.restrict_apply_le _ _).trans_lt hfin).ne)
      refine hdom.mono' hdiv_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport (vecDiv χ)
      · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left C 0)
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact hf_mem.integrable_mul hdiv_mem
  change ∫ x in ⋃ l, U l, ⟪g x, χ x⟫ ∂volume = -∫ x in ⋃ l, U l, f x * vecDiv χ x ∂volume
  rw [integral_iUnion_fintype (fun l => (hU_open l).measurableSet) hU_disj
      (fun l => h_int_lhs.mono_set (Set.subset_iUnion U l)),
    integral_iUnion_fintype (fun l => (hU_open l).measurableSet) hU_disj
      (fun l => h_int_rhs.mono_set (Set.subset_iUnion U l)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∫ x in U l, ⟪g x, χ x⟫ ∂volume = ∫ x in U l, ⟪g x, χ_l l x⟫ ∂volume :=
    setIntegral_congr_fun (hU_open l).measurableSet fun x hx => by
      rw [hχ_l_eq l x, Set.indicator_of_mem hx]
  have h2 : ∫ x in U l, f x * vecDiv χ x ∂volume = ∫ x in U l, f x * vecDiv (χ_l l) x ∂volume :=
    setIntegral_congr_fun (hU_open l).measurableSet fun x hx => by
      rw [hχ_l_div l x hx]
  rw [h1, h2]
  exact (hwg l).2.2 (χ_l l)

/-- One-sided trace `sideTrace U f x` equals `f x` whenever `f` is continuous on `closure U`. -/
private lemma sideTrace_eq_of_continuousOn_closure {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure U))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure U) :
    sideTrace U f x = f x := by
  unfold sideTrace
  apply Filter.Tendsto.limUnder_eq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hne : (Metric.ball x r ∩ U).Nonempty := by
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx r hr.1
    exact ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hyU⟩
  have hvol_pos : 0 < volume (Metric.ball x r ∩ U) :=
    (Metric.isOpen_ball.inter hU_open).measure_pos volume hne
  have hvol_fin : volume (Metric.ball x r ∩ U) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hcomp_cl : IsCompact (Metric.closedBall x r ∩ closure U) :=
    (isCompact_closedBall x r).inter_right isClosed_closure
  have hint : IntegrableOn f (Metric.ball x r ∩ U) volume :=
    ((hf.mono Set.inter_subset_right).integrableOn_compact hcomp_cl).mono_set
      (Set.inter_subset_inter Metric.ball_subset_closedBall subset_closure)
  have hconst : (⨍ _ in Metric.ball x r ∩ U, f x ∂volume) = f x :=
    setAverage_const hvol_pos.ne' hvol_fin (f x)
  rw [Real.dist_eq, ← hconst, ← average_sub hint (integrableOn_const hvol_fin)]
  have habs_le : |⨍ y in Metric.ball x r ∩ U, (f y - f x) ∂volume| ≤
      ⨍ y in Metric.ball x r ∩ U, |f y - f x| ∂volume := by
    simp_rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm (fun y => f y - f x)
  have hbound : (⨍ y in Metric.ball x r ∩ U, |f y - f x| ∂volume) ≤ ε / 2 := by
    have hint_abs : IntegrableOn (fun y => |f y - f x|) (Metric.ball x r ∩ U) volume :=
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
        volume.restrict (Metric.ball x r ∩ U)), y ∈ Metric.ball x r ∩ U :=
      Measure.ae_smul_measure
        (ae_restrict_mem (Metric.isOpen_ball.inter hU_open).measurableSet) _
    filter_upwards [hsmul] with y hy
    rw [← Real.dist_eq]
    exact (hball (subset_closure hy.2) ((Metric.mem_ball.mp hy.1).trans hr.2)).le
  exact (habs_le.trans hbound).trans_lt (half_lt_self hε)

/-- Weak gradient of `w ∘ ∇φ` on `bulkOpen = int Ω \ Σ` for any compactly supported Lipschitz
target function `w : ℝ^d → ℝ`, using bi-Lipschitz pullback `ext_sobolevH1_bilipschitz_comp`. -/
private lemma hasWeakGradientOn_comp_gradient_of_struct {d k : ℕ}
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzWith Lw w) (hw_supp : HasCompactSupport w) :
    HasWeakGradientOn hStruct.bulkOpen (w ∘ gradient φ)
      (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))) := by
  have hbulk_eq : (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ l, componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l := by
    ext x
    simp only [JumpStructureProps.bulkOpen, Opens.coe_mk, tear, Set.mem_sdiff, Set.mem_iUnion,
      not_and, not_not]
    constructor
    · rintro ⟨hx_int, h⟩; exact h hx_int
    · rintro ⟨l, hl⟩; exact ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩
  have hpiece : ∀ l : Fin k,
      HasWeakGradientOn ⟨componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l,
          hStruct.isOpen_componentRegion l⟩
        (w ∘ gradient φ)
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))) := by
    intro l
    let U_l : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l, hStruct.isOpen_componentRegion l⟩
    have hbilip : ∀ x ∈ (U_l : Set _), ∀ y ∈ (U_l : Set _),
        lam * ‖x - y‖ ≤ ‖gradient φ x - gradient φ y‖ ∧
        ‖gradient φ x - gradient φ y‖ ≤ Lam * ‖x - y‖ := by
      intro x hx y hy
      have hxG := hStruct.gradient_on_componentRegion l x hx
      have hyG := hStruct.gradient_on_componentRegion l y hy
      have hlow : lam * ‖x - y‖ ≤ ‖gradient φ x - gradient φ y‖ := by
        have h1 := hStruct.lipschitz_G.dist_le_mul (gradient φ x) (gradient φ y)
        rw [hxG.2, hyG.2, dist_eq_norm, dist_eq_norm] at h1
        have h2 : ‖x - y‖ ≤ lam⁻¹ * ‖gradient φ x - gradient φ y‖ := h1
        have h3 := mul_le_mul_of_nonneg_left h2 hStruct.lam_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hStruct.lam_pos.ne', one_mul] at h3
      have hup : ‖gradient φ x - gradient φ y‖ ≤ Lam * ‖x - y‖ := by
        have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
        have h1 := hStruct.lower_lipschitz_G_on_Y l (gradient φ x) hxG.1 (gradient φ y) hyG.1
        rw [hxG.2, hyG.2, dist_eq_norm, dist_eq_norm] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hLam_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at h2
      exact ⟨hlow, hup⟩
    have hT_cont : ContinuousOn (gradient φ) (U_l : Set _) := by
      intro x hx
      have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
        (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
      have h2 : ContinuousOn (fderiv ℝ φ) (U_l : Set _) :=
        h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
      have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
      exact (hdual.comp_continuousOn h2) x hx
    have hT_inj : Set.InjOn (gradient φ) (U_l : Set _) := by
      intro x hx y hy hxy
      have hlow := (hbilip x hx y hy).1
      rw [hxy, sub_self, norm_zero] at hlow
      have h0 : ‖x - y‖ = 0 := le_antisymm
        (nonpos_of_mul_nonpos_right hlow hStruct.lam_pos) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    let V_l : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨gradient φ '' (U_l : Set _),
        ext_invariance_of_domain (hStruct.isOpen_componentRegion l) hT_cont hT_inj⟩
    have hw_wg : HasWeakGradientOn V_l w (gradient w) :=
      (ext_sobolevH1_lipschitz_approx V_l hw_lip hw_supp).1
    have hpull := (ext_sobolevH1_bilipschitz_comp U_l V_l hStruct.lam_pos hStruct.lam_le_Lam
      rfl hbilip hw_wg).1
    have hae_symm : ∀ᵐ x ∂volume.restrict (U_l : Set _),
        (fderiv ℝ (gradient φ) x).adjoint (gradient w (gradient φ x)) =
          Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x)) := by
      have hsub : (U_l : Set _) ⊆
          interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp := by
        rw [show interior S.Ω \ tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp =
            (hStruct.bulkOpen : Set _) from rfl, hbulk_eq]
        exact Set.subset_iUnion
          (fun l => componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l) l
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hStruct.hessian_bounds_ae] with x hx
      have hsym : (Matrix.toEuclideanLin (hessianMatrix φ x)).IsSymmetric :=
        (Matrix.isSymmetric_toEuclideanLin_iff (A := hessianMatrix φ x)).mpr hx.1
      have hlin : (fderiv ℝ (gradient φ) x).toLinearMap =
          Matrix.toEuclideanLin (hessianMatrix φ x) := by
        unfold hessianMatrix
        exact (Matrix.toEuclideanLin.apply_symm_apply _).symm
      apply ext_inner_left ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪fderiv ℝ (gradient φ) x y, gradient w (gradient φ x)⟫ = _
      have hfy : fderiv ℝ (gradient φ) x y = Matrix.toEuclideanLin (hessianMatrix φ x) y :=
        congrArg (fun L => L y) hlin
      rw [hfy, hsym]
    refine ⟨hpull.1, hpull.2.1.ae_eq hae_symm, fun χ => ?_⟩
    have heq_int : ∫ x in (U_l : Set _),
          ⟪(fderiv ℝ (gradient φ) x).adjoint (gradient w (gradient φ x)), χ x⟫ ∂volume =
        ∫ x in (U_l : Set _),
          ⟪Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x)), χ x⟫ ∂volume :=
      integral_congr_ae (hae_symm.mono fun x hx => by dsimp only; rw [hx])
    exact heq_int.symm.trans (hpull.2.2 χ)
  have hunion := hasWeakGradientOn_iUnion_disjoint hStruct.isOpen_componentRegion
    hStruct.pairwise_disjoint_componentRegion hpiece
  have hopen_eq : (⟨⋃ l, componentRegion (gradient (legendreConj S.Ω φ)) Y_comp l,
      isOpen_iUnion hStruct.isOpen_componentRegion⟩ : Opens (EuclideanSpace ℝ (Fin d))) =
      hStruct.bulkOpen :=
    Opens.ext hbulk_eq.symm
  exact hopen_eq ▸ hunion

/-- Abstract diagonal extraction for recovery sequences: given approximations `u_j → u` in `L²(μ)`
with `E_j → Q(u)`, discrete sequences `v^{(j)}_m` achieving `I_m v^{(j)}_m → u_j` and
`limsup Q_m(v^{(j)}_m) ≤ E_j`, and a matching `liminf` lower bound at `u`, builds `s_m` with
`IsRecoverySeq I A Q u s`. -/
private lemma exists_recoverySeq_of_approx {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : ℕ → Type*}
    [∀ m, NormedAddCommGroup (E m)] [∀ m, InnerProductSpace ℝ (E m)]
    (I : ∀ m, E m →ₗᵢ[ℝ] H)
    (A : ∀ m, E m →ₗ[ℝ] E m)
    (hA_nn : ∀ m (v : E m), 0 ≤ ⟪A m v, v⟫)
    (Q : NonnegQuadraticForm H)
    (u : Q.domain)
    (hLower : ∀ s : ∀ m, E m,
      Tendsto (fun m => I m (s m)) atTop (𝓝 (u : H)) →
      Q.toENNReal (u : H) ≤ liminf (fun m => ENNReal.ofReal ⟪A m (s m), s m⟫) atTop)
    (hApprox : ∀ j : ℕ, ∃ (u_j : H) (E_j : ℝ) (v : ∀ m, E m),
      ‖u_j - (u : H)‖ < 1 / ((j : ℝ) + 1) ∧
      |E_j - Q.form u| < 1 / ((j : ℝ) + 1) ∧
      Tendsto (fun m => I m (v m)) atTop (𝓝 u_j) ∧
      limsup (fun m => ENNReal.ofReal ⟪A m (v m), v m⟫) atTop ≤ ENNReal.ofReal E_j) :
    ∃ s : ∀ m, E m, IsRecoverySeq I A Q u s := by
  choose u_seq E_seq v_seq hu_close hE_close hv_lim hv_limsup using hApprox
  have hex_tail : ∀ j : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      ‖I m (v_seq j m) - u_seq j‖ < 1 / ((j : ℝ) + 1) ∧
      ⟪A m (v_seq j m), v_seq j m⟫ < E_seq j + 1 / ((j : ℝ) + 1) := by
    intro j
    have h1 : ∀ᶠ m in atTop, ‖I m (v_seq j m) - u_seq j‖ < 1 / ((j : ℝ) + 1) := by
      have h := Metric.tendsto_atTop.mp (hv_lim j) (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨M₁, hM₁⟩ := h
      exact Filter.eventually_atTop.mpr ⟨M₁, fun m hm => by
        simpa only [dist_eq_norm] using hM₁ m hm⟩
    have h2 : ∀ᶠ m in atTop, ⟪A m (v_seq j m), v_seq j m⟫ < E_seq j + 1 / ((j : ℝ) + 1) := by
      have hE_pos : 0 < E_seq j + 1 / ((j : ℝ) + 1) := by
        have hQnn : 0 ≤ Q.form u := Q.nonneg u
        have hlt := (abs_lt.mp (hE_close j)).1
        linarith
      have hlt_enn : ENNReal.ofReal (E_seq j) < ENNReal.ofReal (E_seq j + 1 / ((j : ℝ) + 1)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff hE_pos]
        linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt (hv_limsup j) hlt_enn)
      refine hev.mono fun m hm => ?_
      exact (ENNReal.ofReal_lt_ofReal_iff hE_pos).mp hm
    exact Filter.eventually_atTop.mp (h1.and h2)
  choose M_raw hM_raw using hex_tail
  let M : ℕ → ℕ := fun j => Nat.rec (M_raw 0) (fun k prev => max (prev + 1) (M_raw (k + 1))) j
  have hM_ge : ∀ j, M_raw j ≤ M j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_top : Tendsto M atTop atTop := hM_strict.tendsto_atTop
  -- For each `m`, choose the largest `j` with `M j ≤ m` (or `0` if `m < M 0`) via simple recursion.
  let idx : ℕ → ℕ := Nat.rec 0 fun m prev => if M (prev + 1) ≤ m + 1 then prev + 1 else prev
  have hidx_le : ∀ m, M 0 ≤ m → M (idx m) ≤ m := by
    intro m
    induction m with
    | zero => intro h0; exact h0
    | succ m ih =>
      intro hm
      change M (if M (idx m + 1) ≤ m + 1 then idx m + 1 else idx m) ≤ m + 1
      split_ifs with h
      · exact h
      · rcases le_or_gt (M 0) m with hm0 | hm0
        · exact (ih hm0).trans (Nat.le_succ m)
        · have hzero : ∀ n, n < M 0 → idx n = 0 := by
            intro n
            induction n with
            | zero => intro _; rfl
            | succ n ihn =>
              intro hlt
              have h0' : idx n = 0 := ihn (Nat.lt_of_succ_lt hlt)
              change (if M (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) = 0
              rw [h0']
              have hgt : n + 1 < M 1 := hlt.trans (hM_strict Nat.zero_lt_one)
              simp [not_le_of_gt hgt]
          rw [hzero m hm0]
          exact hm
  have hidx_ge : ∀ m j, M j ≤ m → j ≤ idx m := by
    intro m
    induction m with
    | zero =>
      intro j hjm
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero ((hM_strict.id_le j).trans hjm)
      rw [hj0]; exact le_rfl
    | succ m ih =>
      intro j hjm
      rcases le_or_gt (M j) m with hjm' | hjm'
      · have hstep : idx m ≤ idx (m + 1) := by
          change idx m ≤ if M (idx m + 1) ≤ m + 1 then idx m + 1 else idx m
          split_ifs <;> omega
        exact (ih j hjm').trans hstep
      · have heq : M j = m + 1 := le_antisymm hjm (Nat.succ_le_of_lt hjm')
        cases j with
        | zero => exact Nat.zero_le _
        | succ k =>
          have hMk_lt : M k < m + 1 := by
            rw [← heq]
            exact hM_strict (Nat.lt_succ_self k)
          have hk_le : k ≤ idx m := ih k (Nat.lt_succ_iff.mp hMk_lt)
          change k + 1 ≤ if M (idx m + 1) ≤ m + 1 then idx m + 1 else idx m
          split_ifs with h
          · omega
          · rcases lt_or_eq_of_le hk_le with hlt | heqk
            · omega
            · rw [← heqk] at h
              exact absurd hjm h
  let s : ∀ m, E m := fun m => v_seq (idx m) m
  have hs_lim : Tendsto (fun m => I m (s m)) atTop (𝓝 (u : H)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / ε)
    refine ⟨M J, fun m hm => ?_⟩
    have hm0 : M 0 ≤ m := (hM_strict.monotone (Nat.zero_le J)).trans hm
    have hjJ : J ≤ idx m := hidx_ge m J hm
    have hM_idx : M_raw (idx m) ≤ m := (hM_ge (idx m)).trans (hidx_le m hm0)
    have h1 := (hM_raw (idx m) m hM_idx).1
    have h2 := hu_close (idx m)
    have hsmall : ∀ k : ℕ, J ≤ k → 1 / ((k : ℝ) + 1) < ε / 2 := by
      intro k hkJ
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcast : (J : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkJ
      have hgt : 2 / ε < (k : ℝ) + 1 := by linarith
      have hmul := (div_lt_iff₀ hε).mp hgt
      rw [div_lt_div_iff₀ hpos two_pos]
      linarith
    have hsm := hsmall (idx m) hjJ
    rw [dist_eq_norm]
    have htri : ‖I m (s m) - (u : H)‖ ≤
        ‖I m (v_seq (idx m) m) - u_seq (idx m)‖ + ‖u_seq (idx m) - (u : H)‖ := by
      have heq : I m (s m) - (u : H) =
          (I m (v_seq (idx m) m) - u_seq (idx m)) + (u_seq (idx m) - (u : H)) := by
        dsimp only [s]; abel
      rw [heq]; exact norm_add_le _ _
    linarith
  have hs_limsup : limsup (fun m => ENNReal.ofReal ⟪A m (s m), s m⟫) atTop ≤
      ENNReal.ofReal (Q.form u) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 / (ε : ℝ))
    have hev : ∀ᶠ m in atTop,
        ENNReal.ofReal ⟪A m (s m), s m⟫ ≤ ENNReal.ofReal (Q.form u) + (ε : ℝ≥0∞) := by
      refine Filter.eventually_atTop.mpr ⟨M J, fun m hm => ?_⟩
      have hm0 : M 0 ≤ m := (hM_strict.monotone (Nat.zero_le J)).trans hm
      have hjJ : J ≤ idx m := hidx_ge m J hm
      have hM_idx : M_raw (idx m) ≤ m := (hM_ge (idx m)).trans (hidx_le m hm0)
      have h1 := (hM_raw (idx m) m hM_idx).2
      have h2 := (abs_lt.mp (hE_close (idx m))).2
      have hsmall : ∀ k : ℕ, J ≤ k → 1 / ((k : ℝ) + 1) < (ε : ℝ) / 2 := by
        intro k hkJ
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hcast : (J : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkJ
        have hgt : 2 / (ε : ℝ) < (k : ℝ) + 1 := by linarith
        have hmul := (div_lt_iff₀ hε_pos).mp hgt
        rw [div_lt_div_iff₀ hpos two_pos]
        linarith
      have hsm := hsmall (idx m) hjJ
      have hreal : ⟪A m (s m), s m⟫ ≤ Q.form u + (ε : ℝ) := by linarith
      calc
        ENNReal.ofReal ⟪A m (s m), s m⟫
            ≤ ENNReal.ofReal (Q.form u + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Q.form u) + ENNReal.ofReal (ε : ℝ) :=
              ENNReal.ofReal_add (Q.nonneg u) hε_pos.le
        _ = ENNReal.ofReal (Q.form u) + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  have hs_liminf : ENNReal.ofReal (Q.form u) ≤
      liminf (fun m => ENNReal.ofReal ⟪A m (s m), s m⟫) atTop := by
    have hlow := hLower s hs_lim
    have hto : Q.toENNReal (u : H) = ENNReal.ofReal (Q.form u) := by
      simp [NonnegQuadraticForm.toENNReal, u.2]
    rwa [hto] at hlow
  have hs_enn : Tendsto (fun m => ENNReal.ofReal ⟪A m (s m), s m⟫) atTop
      (𝓝 (ENNReal.ofReal (Q.form u))) :=
    tendsto_of_le_liminf_of_limsup_le hs_liminf hs_limsup
  have hs_real : Tendsto (fun m => ⟪A m (s m), s m⟫) atTop (𝓝 (Q.form u)) := by
    have hto := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hs_enn
    rw [ENNReal.toReal_ofReal (Q.nonneg u)] at hto
    refine hto.congr fun m => ?_
    exact ENNReal.toReal_ofReal (hA_nn m (s m))
  exact ⟨s, hs_lim, hs_real⟩

end ElementaryHelpers

/-! ## Section 2: Target Energy Splitting, `L²` Bound, and Null-Set Pushforward -/

section TargetEnergyTools

/-- For a.e. `p ∈ ℝ^d`, the Jacobian `D(∇φ*)(p)` of the conjugate gradient satisfies
`0 ≤ D(∇φ*)(p) ≤ λ⁻¹ I` in Loewner order. -/
private lemma fderivMatrix_legendreGrad_bounds_ae {d : ℕ}
    (S : SourceData d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hφ_cont : ContinuousOn φ S.Ω)
    (hφ_sc : StrongConvexOn S.Ω lam φ) :
    let G := gradient (legendreConj S.Ω φ)
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) ∂volume,
      (fderivMatrix G p).PosSemidef ∧
      fderivMatrix G p ≤ lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro G
  have hconj_conv : ConvexOn ℝ Set.univ (legendreConj S.Ω φ) :=
    convexOn_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont
  have hconj_c1 : ContDiff ℝ 1 (legendreConj S.Ω φ) :=
    contDiff_one_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  have hG_lip : LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ G := by
    have heq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
      funext (gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam)
    rw [heq]
    exact legendreGrad_lipschitzWith S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  -- Apply `ext_lipschitz_grad_distHessian` on `U = ⊤` (`Set.univ`) and Rademacher on `G`.
  have hdist := (ext_lipschitz_grad_distHessian (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    hconj_c1.contDiffOn hG_lip.lipschitzOnWith).1
  rw [Opens.coe_top, Measure.restrict_univ] at hdist
  have hdiff : ∀ᵐ p : EuclideanSpace ℝ (Fin d) ∂volume, DifferentiableAt ℝ G p :=
    hG_lip.ae_differentiableAt
  filter_upwards [hdist, hdiff] with p ⟨hherm, hle⟩ hdp
  have hherm' : (fderivMatrix G p).IsHermitian := hherm
  have hle' : fderivMatrix G p ≤ lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := hle
  have hpsd : (fderivMatrix G p).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm', fun x => ?_⟩
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hderiv_v : HasDerivAt (fun t : ℝ => ⟪v, G (p + t • v) - G p⟫)
        ⟪v, fderiv ℝ G p v⟫ 0 := by
      have hγ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const v
        rw [one_smul] at h1
        exact h1.const_add p
      have hG0 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using hdp.hasFDerivAt
      have hcomp := (hG0.comp_hasDerivAt 0 hγ).sub_const (G p)
      have hlin : HasFDerivAt (innerSL ℝ v) (innerSL ℝ v) (G (p + (0 : ℝ) • v) - G p) :=
        (innerSL ℝ v).hasFDerivAt
      exact hlin.comp_hasDerivAt 0 hcomp
    have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ (⟪v, G (p + t • v) - G p⟫ - 0) / t := by
      intro t ht
      have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
        funext (gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam)
      have h1 := subgradient_of_hasGradientAt hconj_conv (Set.mem_univ p)
        (hG_eq ▸ hasGradientAt_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p)
        (p + t • v) (Set.mem_univ _)
      have h2 := subgradient_of_hasGradientAt hconj_conv (Set.mem_univ (p + t • v))
        (hG_eq ▸ hasGradientAt_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
          (p + t • v)) p (Set.mem_univ _)
      have h3 : 0 ≤ ⟪G (p + t • v) - G p, t • v⟫ := by
        have hsub1 : p + t • v - p = t • v := by abel
        have hsub2 : p - (p + t • v) = -(t • v) := by abel
        rw [hsub1] at h1
        rw [hsub2, inner_neg_right] at h2
        rw [inner_sub_left]
        linarith
      rw [real_inner_smul_right] at h3
      have h4 : 0 ≤ ⟪v, G (p + t • v) - G p⟫ := by
        rw [real_inner_comm]
        exact nonneg_of_mul_nonneg_right h3 ht
      rw [sub_zero]
      exact div_nonneg h4 ht.le
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv_v).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun t ht => ne_of_gt ht)
    have hslope_nn : 0 ≤ ⟪v, fderiv ℝ G p v⟫ := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h0 : ⟪v, G (p + (0 : ℝ) • v) - G p⟫ = 0 := by simp
      simpa [slope, h0, div_eq_inv_mul] using hnonneg t ht
    have heq_dot : x ⬝ᵥ ((fderivMatrix G p) *ᵥ x) = ⟪v, fderiv ℝ G p v⟫ := by
      have hlin : fderiv ℝ G p v = Matrix.toEuclideanLin (fderivMatrix G p) v := by
        unfold fderivMatrix
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) => L v)
          (Matrix.toEuclideanLin.apply_symm_apply _).symm
      rw [hlin]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        toEuclideanLin_apply_ofLp', v]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simpa [star_trivial, heq_dot] using hslope_nn
  exact ⟨hpsd, hle'⟩

/-- Pointwise a.e. nonnegativity and `L²(ℝ^d)` upper bound on `targetEnergy`
(`eq:target-energy`). -/
private lemma targetEnergy_bounds {d : ℕ} [NeZero d]
    (S : SourceData d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hφ_cont : ContinuousOn φ S.Ω) (hφ_sc : StrongConvexOn S.Ω lam φ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : AEStronglyMeasurable a volume) (ha_mem : MemLp a 2 volume) :
    let G := gradient (legendreConj S.Ω φ)
    IntegrableOn
      (fun p => S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
      (G ⁻¹' interior S.Ω) volume ∧
    0 ≤ targetEnergy S φ a ∧
    targetEnergy S φ a ≤ S.rhoMax * lam⁻¹ ^ (d - 1) * ∫ p, ‖a p‖ ^ 2 ∂volume := by
  intro G
  have hae := fderivMatrix_legendreGrad_bounds_ae S hlam hφ_cont hφ_sc
  have hG_cont : Continuous G := by
    have hconj_c1 := contDiff_one_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hconj_c1.continuous_fderiv one_ne_zero)
  have hpre_open : IsOpen (G ⁻¹' interior S.Ω) := isOpen_interior.preimage hG_cont
  have hpt : ∀ᵐ p ∂volume.restrict (G ⁻¹' interior S.Ω),
      0 ≤ S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫ ∧
      S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫ ≤
        S.rhoMax * lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hpre_open.measurableSet] with p hp hp_pre
    have hadj := adjugate_posSemidef_le_of_bounds hp.1 hp.2
    have hquad := inner_posSemidef_le_smul hadj.1 hadj.2 (a p)
    have hρ_nn : 0 ≤ S.ρ (G p) := (S.pos_ρ (G p) (interior_subset hp_pre)).le
    have hρ_le : S.ρ (G p) ≤ S.rhoMax := S.le_rhoMax (interior_subset hp_pre)
    refine ⟨mul_nonneg hρ_nn hquad.1, ?_⟩
    calc
      S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫
          ≤ S.rhoMax * (lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2) :=
            mul_le_mul hρ_le hquad.2 hquad.1 S.rhoMax_pos.le
      _ = S.rhoMax * lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2 := by ring
  have hmeas_int : AEStronglyMeasurable
      (fun p => S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
      (volume.restrict (G ⁻¹' interior S.Ω)) := by
    have hρ_m : AEStronglyMeasurable (fun p => S.ρ (G p))
        (volume.restrict (G ⁻¹' interior S.Ω)) := by
      have hcont_on : ContinuousOn (fun p => S.ρ (G p)) (G ⁻¹' interior S.Ω) :=
        S.continuousOn_ρ.comp hG_cont.continuousOn fun _ hp => interior_subset hp
      exact hcont_on.aestronglyMeasurable hpre_open.measurableSet
    have hlin_m : AEStronglyMeasurable
        (fun p => ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
        (volume.restrict (G ⁻¹' interior S.Ω)) := by
      have ha_r : AEStronglyMeasurable a (volume.restrict (G ⁻¹' interior S.Ω)) := ha_meas.restrict
      have heq : (fun p => ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫) =
          fun p => ∑ i : Fin d, ∑ j : Fin d,
            (a p).ofLp i * (fderivMatrix G p).adjugate i j * (a p).ofLp j := by
        ext p
        rw [← frobInner_outerProd_eq_inner]
        simp only [frobInner, outerProd, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have hi := (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable ha_r
      have hj := (PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable ha_r
      have hij : Measurable (fun p => (fderivMatrix G p).adjugate i j) :=
        measurable_fderivMatrix_adjugate_entry' G i j
      exact (hi.mul hij.aestronglyMeasurable).mul hj
    exact hρ_m.mul hlin_m
  have hdom : IntegrableOn (fun p => S.rhoMax * lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2)
      (G ⁻¹' interior S.Ω) volume :=
    (ha_mem.norm.integrable_sq.const_mul (S.rhoMax * lam⁻¹ ^ (d - 1))).integrableOn
  have hint : IntegrableOn
      (fun p => S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
      (G ⁻¹' interior S.Ω) volume := by
    refine hdom.mono' hmeas_int ?_
    filter_upwards [hpt] with p ⟨h0, hle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  refine ⟨hint, integral_nonneg_of_ae (hpt.mono fun _ h => h.1), ?_⟩
  calc
    targetEnergy S φ a
        ≤ ∫ p in G ⁻¹' interior S.Ω, S.rhoMax * lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2 ∂volume :=
          integral_mono_ae hint hdom (hpt.mono fun _ h => h.2)
    _ ≤ ∫ p, S.rhoMax * lam⁻¹ ^ (d - 1) * ‖a p‖ ^ 2 ∂volume :=
          setIntegral_le_integral (ha_mem.norm.integrable_sq.const_mul _)
            (ae_of_all _ fun p => mul_nonneg (mul_nonneg S.rhoMax_pos.le
              (pow_nonneg (inv_nonneg.mpr hlam.le) _)) (sq_nonneg _))
    _ = S.rhoMax * lam⁻¹ ^ (d - 1) * ∫ p, ‖a p‖ ^ 2 ∂volume := integral_const_mul _ _

/-- Global `H^{d-1}`-integrability of `‖[∇φ]‖` on the tear `Σ` via Alberti--Ambrosio--Cannarsa
(`ext_alberti_ambrosio_cannarsa` with `m = 1`). -/
private lemma lintegral_norm_jumpGradPhi_lt_top {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    let g := hStruct.toTearGeometry
    ∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal ‖g.jumpGradPhi x‖
      ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) < ⊤ := by
  intro g
  have hYne : Y.Nonempty := nonempty_of_isProbabilityMeasure_compl_eq_zero hν
  have hφ_conv : ConvexOn ℝ Set.univ φ := hφ.convexOn hY hν
  obtain ⟨wc, ⟨hwc, _⟩, hφ_eq⟩ := hφ
  obtain ⟨Lφ, hLφ⟩ := brenierFromKantorovich_lipschitzWith hY hYne hwc
  have hφ_lip : LipschitzWith Lφ φ := by
    have heq : φ = brenierFromKantorovich Y wc := funext hφ_eq
    rwa [heq]
  have haac := (ext_alberti_ambrosio_cannarsa 1 le_rfl (by omega) isOpen_interior
    S.convex_Ω.interior (S.isCompact_Ω.isBounded.subset interior_subset) hφ_conv hφ_lip).2
  set S₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    { x ∈ interior S.Ω | 1 ≤ Module.finrank ℝ (vectorSpan ℝ (convexSubdiffOn Set.univ φ x)) }
  have hsub_subdiff : ∀ x ∈ interior S.Ω,
      convexSubdiffOn S.Ω φ x ⊆ convexSubdiffOn Set.univ φ x := by
    intro x hx p ⟨_, hp⟩
    refine ⟨Set.mem_univ x, fun y _ => ?_⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    by_cases hyx : y = x
    · subst hyx; simp
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    let t : ℝ := min 1 ((δ / 2) / ‖y - x‖)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hδ_pos) hnorm_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let z : EuclideanSpace ℝ (Fin d) := x + t • (y - x)
    have hz_mem : z ∈ S.Ω := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show z - x = t • (y - x) by dsimp [z]; abel,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖y - x‖ ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le).trans_eq
          (div_mul_cancel₀ _ hnorm_pos.ne')
      linarith))
    have h1 := hp z hz_mem
    have hz_conv : z = (1 - t) • x + t • y := by dsimp [z]; module
    have h2 := hφ_conv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h2
    rw [← hz_conv] at h2
    have hzx : z - x = t • (y - x) := by dsimp [z]; abel
    rw [hzx, real_inner_smul_right] at h1
    have hmul : t * (φ x + ⟪p, y - x⟫) ≤ t * φ y := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have hreg_bound : ∀ x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
      x ∈ S₁ ∧ ENNReal.ofReal ‖g.jumpGradPhi x‖ ≤
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (convexSubdiffOn Set.univ φ x) := by
    intro x hx
    have h2 := g.two_closures_of_mem_tear x hx.1
    obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have ha₀' : x ∈ closure (componentRegion g.G g.Y a₀) := by simpa [activeClosures] using ha₀
    have hb₀' : x ∈ closure (componentRegion g.G g.Y b₀) := by simpa [activeClosures] using hb₀
    obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ : ∃ i₀ j₀ : Fin k, i₀ < j₀ ∧
        x ∈ closure (componentRegion g.G g.Y i₀) ∧ x ∈ closure (componentRegion g.G g.Y j₀) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a₀, b₀, hlt, ha₀', hb₀'⟩
      · exact ⟨b₀, a₀, hgt, hb₀', ha₀'⟩
    set p_i := g.gradPhiAt i₀ hi₀
    set p_j := g.gradPhiAt j₀ hj₀
    have hpi_sub : p_i ∈ convexSubdiffOn Set.univ φ x := by
      apply hsub_subdiff x hx.1.1
      rw [hStruct.subdiff_eq_convexHull x hx.1.1]
      exact subset_convexHull ℝ _ ⟨i₀, hi₀, g.gradPhiAt_mem_Y i₀ hi₀, g.G_gradPhiAt i₀ hi₀⟩
    have hpj_sub : p_j ∈ convexSubdiffOn Set.univ φ x := by
      apply hsub_subdiff x hx.1.1
      rw [hStruct.subdiff_eq_convexHull x hx.1.1]
      exact subset_convexHull ℝ _ ⟨j₀, hj₀, g.gradPhiAt_mem_Y j₀ hj₀, g.G_gradPhiAt j₀ hj₀⟩
    have hsub_conv : Convex ℝ (convexSubdiffOn Set.univ φ x) := by
      intro p hp q hq a b ha hb hab'
      refine ⟨Set.mem_univ x, fun y _ => ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := hp.2 y (Set.mem_univ y)
      have h2 := hq.2 y (Set.mem_univ y)
      have h1' := mul_le_mul_of_nonneg_left h1 ha
      have h2' := mul_le_mul_of_nonneg_left h2 hb
      have hfx : (a + b) * φ x = φ x := by rw [hab', one_mul]
      have hfy : (a + b) * φ y = φ y := by rw [hab', one_mul]
      linarith
    have hseg_sub : segment ℝ p_i p_j ⊆ convexSubdiffOn Set.univ φ x :=
      hsub_conv.segment_subset hpi_sub hpj_sub
    have hne : p_j - p_i ≠ 0 := by
      rw [← g.jumpGradPhi_eq hx hij₀ hi₀ hj₀]
      exact norm_pos_iff.mp (g.norm_jumpGradPhi_pos hx)
    have hxS₁ : x ∈ S₁ := by
      refine ⟨hx.1.1, ?_⟩
      have hmem_vs : p_j - p_i ∈ vectorSpan ℝ (convexSubdiffOn Set.univ φ x) :=
        vsub_mem_vectorSpan ℝ hpj_sub hpi_sub
      have hnt : Nontrivial (vectorSpan ℝ (convexSubdiffOn Set.univ φ x)) :=
        ⟨⟨p_j - p_i, hmem_vs⟩, 0, fun h => hne (congrArg Subtype.val h)⟩
      exact Module.finrank_pos
    have hmeas_le : ENNReal.ofReal ‖g.jumpGradPhi x‖ ≤
        (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (convexSubdiffOn Set.univ φ x) := by
      rw [g.jumpGradPhi_eq hx hij₀ hi₀ hj₀, ← euclideanHausdorffMeasure_one_segment p_i p_j]
      exact measure_mono hseg_sub
    exact ⟨hxS₁, hmeas_le⟩
  have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
    hStruct.hausdorff_junctions_eq_zero hd
  have hrestrict_eq :
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) =
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)) := by
    refine (Measure.restrict_congr_set ?_).symm
    exact MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hJ0)
  rw [hrestrict_eq]
  have htear_sub : tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y ⊆ S₁ :=
    fun x hx => (hreg_bound x hx).1
  calc
    ∫⁻ x in tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y, ENNReal.ofReal ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫⁻ x in tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y,
            (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (convexSubdiffOn Set.univ φ x)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          refine lintegral_mono_ae ?_
          have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
            isOpen_interior.measurableSet.diff
              (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
          have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
              (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y)),
              x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
            rw [← hrestrict_eq]
            have h1 := ae_restrict_mem (μ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
              htear_meas
            have h2 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
              rw [ae_iff]
              exact measure_mono_null (fun _ hx => not_not.mp hx)
                (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
            filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
          filter_upwards [hreg_ae] with x hx
          exact (hreg_bound x hx).2
    _ ≤ ∫⁻ x in S₁,
          (μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) (convexSubdiffOn Set.univ φ x)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
          lintegral_mono_set htear_sub
    _ < ⊤ := haac

/-- Measurability of `x ↦ ∫_{Icc 0 1} S.ρ x * ‖[∇φ] x‖ * ⟪a (σ(x, t)), n x⟫² dt` on `tear` for
any measurable bounded `a : ℝ^d → ℝ^d`. -/
private lemma aestronglyMeasurable_surfaceIntegrand {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : Measurable a) :
    let g := hStruct.toTearGeometry
    AEStronglyMeasurable
      (fun x => ∫ t in Icc (0 : ℝ) 1,
        S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) := by
  classical
  intro g
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
    hStruct.hausdorff_junctions_eq_zero hd
  have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
    have h1 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y := ae_restrict_mem htear_meas
    have h2 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
      rw [ae_iff]
      exact measure_mono_null (fun _ hx => not_not.mp hx)
        (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
    filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
  let gradExt : Fin k → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun l x =>
    if h : x ∈ closure (componentRegion g.G g.Y l) then g.gradPhiAt l h else 0
  have hgradExt_cont : ∀ l, ContinuousOn (gradExt l) (closure (componentRegion g.G g.Y l)) := by
    intro l
    have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
    have hlip : LipschitzOnWith (Real.toNNReal Lam) (gradExt l)
        (closure (componentRegion g.G g.Y l)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simp only [gradExt, hx, hy, ↓reduceDIte, Real.coe_toNNReal Lam hLam_pos.le]
      have hlow := hStruct.lower_lipschitz_G_on_Y l _ (g.gradPhiAt_mem_Y l hx) _
        (g.gradPhiAt_mem_Y l hy)
      change Lam⁻¹ * dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤
        dist (g.G (g.gradPhiAt l hx)) (g.G (g.gradPhiAt l hy)) at hlow
      rw [g.G_gradPhiAt l hx, g.G_gradPhiAt l hy] at hlow
      have hmul := mul_le_mul_of_nonneg_left hlow hLam_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at hmul
    exact hlip.continuousOn
  have hgradExt_meas : ∀ l, Measurable (gradExt l) := fun l => by
    have heq : gradExt l = (closure (componentRegion g.G g.Y l)).indicator (gradExt l) := by
      ext x; by_cases hx : x ∈ closure (componentRegion g.G g.Y l) <;> simp [gradExt, hx]
    rw [heq]
    exact measurable_indicator_of_continuousOn_isClosed isClosed_closure (hgradExt_cont l)
  let Sij : Fin k → Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun i j =>
    if i < j then
      (tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y) ∩
        closure (componentRegion g.G g.Y i) ∩ closure (componentRegion g.G g.Y j)
    else ∅
  have hSij_meas : ∀ i j, MeasurableSet (Sij i j) := fun i j => by
    dsimp only [Sij]
    split_ifs
    · have hjunc_meas : MeasurableSet (junctions g.Ω g.G g.Y) := by
        have heq : junctions g.Ω g.G g.Y = tear g.Ω g.G g.Y ∩
            ⋃ (a : Fin k) (b : Fin k) (c : Fin k) (_ : a ≠ b) (_ : b ≠ c) (_ : a ≠ c),
              closure (componentRegion g.G g.Y a) ∩ closure (componentRegion g.G g.Y b) ∩
                closure (componentRegion g.G g.Y c) := by
          ext x
          simp only [junctions, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          refine and_congr_right fun _ => ?_
          constructor
          · intro h3
            obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
              Finset.two_lt_card_iff.mp (lt_of_lt_of_le (by decide : 2 < 3) h3)
            simp only [activeClosures, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
            exact ⟨a, b, c, hab, hbc, hac, ⟨ha, hb⟩, hc⟩
          · rintro ⟨a, b, c, hab, hbc, hac, ⟨ha, hb⟩, hc⟩
            have hsub : ({a, b, c} : Finset (Fin k)) ⊆ activeClosures g.G g.Y x := by
              intro l hl
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl <;> simpa [activeClosures]
            have hcard : ({a, b, c} : Finset (Fin k)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
              simp [hab, hac]
            exact hcard ▸ Finset.card_le_card hsub
        rw [heq]
        refine htear_meas.inter (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
          MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
            MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
              (isClosed_closure.measurableSet.inter isClosed_closure.measurableSet).inter
                isClosed_closure.measurableSet)
      exact ((htear_meas.diff hjunc_meas).inter isClosed_closure.measurableSet).inter
        isClosed_closure.measurableSet
    · exact MeasurableSet.empty
  let piece : Fin k → Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun i j x =>
    ∫ t in Icc (0 : ℝ) 1,
      (S.Ω.indicator S.ρ x) * ‖gradExt j x - gradExt i x‖ *
        ⟪a ((1 - t) • gradExt i x + t • gradExt j x),
          ‖gradExt j x - gradExt i x‖⁻¹ • (gradExt j x - gradExt i x)⟫ ^ 2 ∂volume
  have hpiece_meas : ∀ i j, StronglyMeasurable (piece i j) := fun i j => by
    refine StronglyMeasurable.integral_prod_right' (f := fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
      (S.Ω.indicator S.ρ q.1) * ‖gradExt j q.1 - gradExt i q.1‖ *
        ⟪a ((1 - q.2) • gradExt i q.1 + q.2 • gradExt j q.1),
          ‖gradExt j q.1 - gradExt i q.1‖⁻¹ • (gradExt j q.1 - gradExt i q.1)⟫ ^ 2) ?_
    have hρm : Measurable (S.Ω.indicator S.ρ) :=
      measurable_indicator_of_continuousOn_isClosed S.isCompact_Ω.isClosed S.continuousOn_ρ
    have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ => S.Ω.indicator S.ρ q.1) :=
      hρm.comp measurable_fst
    have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        gradExt j q.1 - gradExt i q.1) :=
      ((hgradExt_meas j).sub (hgradExt_meas i)).comp measurable_fst
    have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        a ((1 - q.2) • gradExt i q.1 + q.2 • gradExt j q.1)) :=
      ha_meas.comp
        (((measurable_const.sub measurable_snd).smul ((hgradExt_meas i).comp measurable_fst)).add
          (measurable_snd.smul ((hgradExt_meas j).comp measurable_fst)))
    have hm4 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradExt j q.1 - gradExt i q.1‖⁻¹ • (gradExt j q.1 - gradExt i q.1)) :=
      (hm2.norm.inv).smul hm2
    have hinner_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        ⟪a ((1 - q.2) • gradExt i q.1 + q.2 • gradExt j q.1),
          ‖gradExt j q.1 - gradExt i q.1‖⁻¹ • (gradExt j q.1 - gradExt i q.1)⟫) :=
      continuous_inner.measurable.comp (hm3.prodMk hm4)
    exact ((hm1.mul hm2.norm).mul (hinner_m.pow_const 2)).stronglyMeasurable
  have hsum_meas : StronglyMeasurable
      (fun x => ∑ i : Fin k, ∑ j : Fin k, (Sij i j).indicator (piece i j) x) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (hpiece_meas i j).indicator (hSij_meas i j)
  refine hsum_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hreg_ae] with x hx
  have h2 := g.two_closures_of_mem_tear x hx.1
  obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
  have ha₀' : x ∈ closure (componentRegion g.G g.Y a₀) := by simpa [activeClosures] using ha₀
  have hb₀' : x ∈ closure (componentRegion g.G g.Y b₀) := by simpa [activeClosures] using hb₀
  obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ : ∃ i₀ j₀ : Fin k, i₀ < j₀ ∧
      x ∈ closure (componentRegion g.G g.Y i₀) ∧ x ∈ closure (componentRegion g.G g.Y j₀) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a₀, b₀, hlt, ha₀', hb₀'⟩
    · exact ⟨b₀, a₀, hgt, hb₀', ha₀'⟩
  have hact_eq := g.activeClosures_eq_pair_of_mem_regular_tear hx hij₀ hi₀ hj₀
  have hmem_iff : ∀ i j : Fin k, x ∈ Sij i j ↔ i = i₀ ∧ j = j₀ := fun i j => by
    dsimp only [Sij]
    split_ifs with hij
    · constructor
      · rintro ⟨⟨_, hi⟩, hj⟩
        have hiS : i ∈ ({i₀, j₀} : Finset (Fin k)) := by rw [← hact_eq]; simpa [activeClosures]
        have hjS : j ∈ ({i₀, j₀} : Finset (Fin k)) := by rw [← hact_eq]; simpa [activeClosures]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiS hjS
        rcases hiS with rfl | rfl <;> rcases hjS with rfl | rfl
        · exact absurd hij (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hij₀ hij) (lt_irrefl _)
        · exact absurd hij (lt_irrefl _)
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨hx, hi₀⟩, hj₀⟩
    · constructor
      · exact False.elim
      · rintro ⟨rfl, rfl⟩; exact absurd hij₀ hij
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem ((hmem_iff i₀ j₀).mpr ⟨rfl, rfl⟩)]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      have hρx : S.Ω.indicator S.ρ x = S.ρ x := Set.indicator_of_mem (interior_subset hx.1.1) _
      have hgi : gradExt i₀ x = g.gradPhiAt i₀ hi₀ := by simp [gradExt, hi₀]
      have hgj : gradExt j₀ x = g.gradPhiAt j₀ hj₀ := by simp [gradExt, hj₀]
      have hjg : g.jumpGradPhi x = gradExt j₀ x - gradExt i₀ x := by
        rw [hgi, hgj]; exact g.jumpGradPhi_eq hx hij₀ hi₀ hj₀
      have hseg_eq : g.jumpSegment x t = (1 - t) • gradExt i₀ x + t • gradExt j₀ x := by
        simp only [TearGeometry.jumpSegment, hx, ↓reduceDIte]
        set S_act := activeClosures g.G g.Y x
        have hne : S_act.Nonempty := Finset.card_pos.mp
          (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
        have hmin : S_act.min' hne = i₀ := by
          apply le_antisymm (Finset.min'_le S_act i₀ (by rw [hact_eq]; simp))
          refine Finset.le_min' S_act hne i₀ fun m hm => ?_
          rw [hact_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact le_rfl
          · exact hij₀.le
        have hmax : S_act.max' hne = j₀ := by
          apply le_antisymm _ (Finset.le_max' S_act j₀ (by rw [hact_eq]; simp))
          refine Finset.max'_le S_act hne j₀ fun m hm => ?_
          rw [hact_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hij₀.le
          · exact le_rfl
        have hmin_mem : x ∈ closure (componentRegion g.G g.Y (S_act.min' hne)) := by
          rw [hmin]; exact hi₀
        have hmax_mem : x ∈ closure (componentRegion g.G g.Y (S_act.max' hne)) := by
          rw [hmax]; exact hj₀
        have hp1 : g.gradPhiAt (S_act.min' hne) hmin_mem = gradExt i₀ x := by
          rw [hgi]
          exact g.gradPhiAt_unique i₀ hi₀ (by rw [← hmin]; exact g.gradPhiAt_mem_Y _ hmin_mem)
            (g.G_gradPhiAt _ hmin_mem)
        have hp2 : g.gradPhiAt (S_act.max' hne) hmax_mem = gradExt j₀ x := by
          rw [hgj]
          exact g.gradPhiAt_unique j₀ hj₀ (by rw [← hmax]; exact g.gradPhiAt_mem_Y _ hmax_mem)
            (g.G_gradPhiAt _ hmax_mem)
        rw [hp1, hp2]
      rw [hρx, ← hjg, ← hseg_eq]
      rfl
    · intro j _ hjj
      exact Set.indicator_of_notMem (fun hm => hjj ((hmem_iff i₀ j).mp hm).2) _
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hii
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Set.indicator_of_notMem (fun hm => hii ((hmem_iff i j).mp hm).1) _
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Bulk-plus-surface splitting of `targetEnergy S φ a` for any continuous compactly supported
vector field `a : ℝ^d → ℝ^d`, obtained by DCT exhaustion `ζ_n ↑ 1_{int Ω}` on
`lem_lifted_hessian_phi_a` = `lem_lifted_hessian_phi_b`. -/
private lemma targetEnergy_eq_bulk_add_surface_of_continuous {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (hLiftedPhiA : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      let G := gradient (legendreConj S.Ω φ)
      liftedHessianPairing R ψ =
        ∫ p : EuclideanSpace ℝ (Fin d),
          frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume)
    (hLiftedPhiB : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let g := hStruct.toTearGeometry
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      liftedHessianPairing R ψ =
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x) ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          ∫ t in Icc (0 : ℝ) 1,
            ‖g.jumpGradPhi x‖ *
              frobInner (ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
          ∂volume
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a) :
    let g := hStruct.toTearGeometry
    IntegrableOn
      (fun x => S.ρ x *
        ⟪a (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫)
      (interior S.Ω \ tear g.Ω g.G g.Y) volume ∧
    IntegrableOn
      (fun x => ∫ t in Icc (0 : ℝ) 1,
        S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
      (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ∧
    targetEnergy S φ a =
      (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
        S.ρ x * ⟪a (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫
        ∂volume) +
      (∫ x in tear g.Ω g.G g.Y,
        ∫ t in Icc (0 : ℝ) 1,
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set G := gradient (legendreConj S.Ω φ)
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hJ.distHessian_lower
  obtain ⟨Ca, hCa⟩ := ha_supp.exists_bound_of_continuousOn ha_cont.continuousOn
  have hCa_nn : 0 ≤ max Ca 0 := le_max_right _ _
  have ha_bdd : ∀ p, ‖a p‖ ≤ max Ca 0 := fun p => by
    by_cases hp : p ∈ tsupport a
    · exact (hCa p hp).trans (le_max_left Ca 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact hCa_nn
  have ha_mem : MemLp a 2 volume := by
    have hdom : MemLp ((tsupport a).indicator (fun _ => max Ca 0)) 2 volume :=
      memLp_indicator_const (2 : ℝ≥0∞) isClosed_closure.measurableSet.nullMeasurableSet
        (max Ca 0) (Or.inr (ha_supp.measure_lt_top (μ := volume)).ne)
    refine hdom.mono' ha_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport a
    · rw [Set.indicator_of_mem hp]; exact (hCa p hp).trans (le_max_left Ca 0)
    · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp, norm_zero]
  have hte_bds :=
    targetEnergy_bounds S hJ.lam_pos hφ_cont hφ_sc a ha_cont.aestronglyMeasurable ha_mem
  -- Exhaustion `ζ n ↑ 1_{interior S.Ω}` via `exists_interior_cutoff`.
  have hζ_ex : ∀ n : ℕ, ∃ ζ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ interior S.Ω ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ S.Ω, 1 / ((n : ℝ) + 1) ≤ Metric.infDist x (frontier S.Ω) → ζ x = 1) :=
    fun n => exists_interior_cutoff S (η := 1 / ((n : ℝ) + 1)) (by positivity)
  choose ζ hζ_cont hζ_supp hζ_sub hζ_bd hζ_one using hζ_ex
  have hζ_lim : ∀ x ∈ interior S.Ω, Tendsto (fun n => ζ n x) atTop (𝓝 1) := by
    intro x hx_int
    have hx_not_fr : x ∉ frontier S.Ω := fun h => h.2 hx_int
    have hpos : 0 < Metric.infDist x (frontier S.Ω) :=
      (isClosed_frontier.notMem_iff_infDist_pos (nonempty_frontier_Ω S)).mp hx_not_fr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x (frontier S.Ω))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    refine (hζ_one n x (interior_subset hx_int) ?_).symm
    have h1 : 1 / Metric.infDist x (frontier S.Ω) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h2 := (div_lt_iff₀ hpos).mp h1
    rw [div_le_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    linarith
  have hζ_zero_compl : ∀ n, ∀ x ∉ interior S.Ω, ζ n x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hζ_sub n h))
  -- Build test fields `Ψ n (x, p) = (ζ n x * S.ρ x) • (a p ⊗ a p)`.
  let Ψ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun n q => (ζ n q.1 * S.ρ q.1) • outerProd (a q.2) (a q.2)
  have hΨ_props : ∀ n, Continuous (Ψ n) ∧ HasCompactSupport (Ψ n) ∧
      tsupport (Ψ n) ⊆ interior S.Ω ×ˢ Set.univ := by
    intro n
    have hζρ_cont : Continuous (fun x => ζ n x * S.ρ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport (ζ n)
      · have hx_int : x ∈ interior S.Ω := hζ_sub n hx
        have hρ_at : ContinuousAt S.ρ x := S.continuousOn_ρ.continuousAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset)
        exact (hζ_cont n).continuousAt.mul hρ_at
      · have hev : (fun y => ζ n y * S.ρ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    have houter_cont : Continuous (fun p => outerProd (a p) (a p)) := by
      refine continuous_matrix fun i j => ?_
      exact ((PiLp.continuous_apply 2 _ i).comp ha_cont).mul
        ((PiLp.continuous_apply 2 _ j).comp ha_cont)
    have hcont : Continuous (Ψ n) :=
      (hζρ_cont.comp continuous_fst).smul (houter_cont.comp continuous_snd)
    have htsupp : tsupport (Ψ n) ⊆ tsupport (ζ n) ×ˢ tsupport a := by
      refine closure_minimal (fun q hq => ?_) (isClosed_closure.prod isClosed_closure)
      simp only [Function.mem_support, Ψ] at hq
      constructor
      · by_contra h1
        apply hq
        rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_smul]
      · by_contra h2
        apply hq
        rw [image_eq_zero_of_notMem_tsupport h2]
        ext i j
        simp [outerProd]
    refine ⟨hcont,
      ((hζ_supp n).prod ha_supp).of_isClosed_subset isClosed_closure htsupp,
      htsupp.trans (Set.prod_mono (hζ_sub n) (Set.subset_univ _))⟩
  set fBulk : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    S.ρ x * ⟪a (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫
  set fSurf : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    ∫ t in Icc (0 : ℝ) 1,
      S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hAB : ∀ n,
      (∫ p in G ⁻¹' interior S.Ω,
        ζ n (G p) * (S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
        ∂volume) =
      (∫ x in interior S.Ω \ tear g.Ω g.G g.Y, ζ n x * fBulk x ∂volume) +
      (∫ x in tear g.Ω g.G g.Y, ζ n x * fSurf x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
    intro n
    have hA := hLiftedPhiA (Ψ n) (hΨ_props n).1 (hΨ_props n).2.1 (hΨ_props n).2.2
    have hB := hLiftedPhiB (Ψ n) (hΨ_props n).1 (hΨ_props n).2.1 (hΨ_props n).2.2
    dsimp only at hA hB
    have heq := hA.symm.trans hB
    have hLHS : (∫ p, frobInner (Ψ n (G p, p)) (fderivMatrix G p).adjugate ∂volume) =
        ∫ p in G ⁻¹' interior S.Ω,
          ζ n (G p) * (S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
          ∂volume := by
      have hzero : ∀ p ∉ G ⁻¹' interior S.Ω,
          frobInner (Ψ n (G p, p)) (fderivMatrix G p).adjugate = 0 := fun p hp => by
        simp only [Ψ, frobInner_smul_left, hζ_zero_compl n (G p) hp, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine setIntegral_congr_fun
        (isOpen_interior.preimage hStruct.lipschitz_G.continuous).measurableSet fun p _ => ?_
      simp only [Ψ, frobInner_smul_left, frobInner_outerProd_eq_inner, mul_assoc]
    have hBulk : (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          frobInner (Ψ n (x, gradient φ x)) (hessianMatrix φ x) ∂volume) =
        ∫ x in interior S.Ω \ tear g.Ω g.G g.Y, ζ n x * fBulk x ∂volume := by
      refine setIntegral_congr_fun hStruct.isOpen_bulk.measurableSet fun x _ => ?_
      simp only [Ψ, fBulk, frobInner_smul_left, frobInner_outerProd_eq_inner, mul_assoc]
    have hSurf : (∫ x in tear g.Ω g.G g.Y,
          ∫ t in Icc (0 : ℝ) 1,
            ‖g.jumpGradPhi x‖ *
              frobInner (Ψ n (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
          ∂volume
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
        ∫ x in tear g.Ω g.G g.Y, ζ n x * fSurf x
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine setIntegral_congr_fun htear_meas fun x _ => ?_
      dsimp only [fSurf]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      simp only [Ψ, frobInner_smul_left, frobInner_outerProd_outerProd]
      ring
    rw [← hLHS, ← hBulk, ← hSurf]
    exact heq
  -- LHS limit by DCT
  have hLHS_lim : Tendsto (fun n =>
      ∫ p in G ⁻¹' interior S.Ω,
        ζ n (G p) * (S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
        ∂volume) atTop (𝓝 (targetEnergy S φ a)) := by
    have hpre_open : IsOpen (G ⁻¹' interior S.Ω) :=
      isOpen_interior.preimage hStruct.lipschitz_G.continuous
    refine tendsto_integral_of_dominated_convergence
      (fun p => |S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫|)
      (fun n => ((hζ_cont n).comp hStruct.lipschitz_G.continuous).aestronglyMeasurable.mul
        hte_bds.1.aestronglyMeasurable)
      hte_bds.1.abs (fun n => ae_of_all _ fun p => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ_bd n (G p)).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζ_bd n (G p)).2
    · filter_upwards [ae_restrict_mem hpre_open.measurableSet] with p hp
      simpa only [one_mul] using (hζ_lim (G p) hp).mul_const
        (S.ρ (G p) * ⟪a p, Matrix.toEuclideanLin (fderivMatrix G p).adjugate (a p)⟫)
  -- Bulk integrability & DCT
  have hfBulk_int : IntegrableOn fBulk (interior S.Ω \ tear g.Ω g.G g.Y) volume := by
    have hfin : volume (interior S.Ω \ tear g.Ω g.G g.Y) < ⊤ :=
      (measure_mono (Set.sdiff_subset.trans interior_subset)).trans_lt S.isCompact_Ω.measure_lt_top
    have hmeas_grad : ContinuousOn (gradient φ) (interior S.Ω \ tear g.Ω g.G g.Y) := by
      have hbulk_union : interior S.Ω \ tear g.Ω g.G g.Y = ⋃ l, componentRegion g.G g.Y l := by
        ext x; simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
        exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun ⟨l, hl⟩ => ⟨hStruct.componentRegion_subset_interior l hl,
          fun _ => ⟨l, hl⟩⟩⟩
      intro x hx
      rw [hbulk_union] at hx
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
        (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
      have h2 : ContinuousOn (fderiv ℝ φ) (componentRegion g.G g.Y l) :=
        h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
      have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
      exact ((hdual.comp_continuousOn h2).continuousAt
        ((hStruct.isOpen_componentRegion l).mem_nhds hl)).continuousWithinAt
    have hmeas_fBulk : AEStronglyMeasurable fBulk
        (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) := by
      have hρ_m : AEStronglyMeasurable S.ρ (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
        (S.continuousOn_ρ.mono (Set.sdiff_subset.trans interior_subset)).aestronglyMeasurable
          hStruct.isOpen_bulk.measurableSet
      have haφ_m : AEStronglyMeasurable (fun x => a (gradient φ x))
          (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
        (ha_cont.comp_continuousOn hmeas_grad).aestronglyMeasurable
          hStruct.isOpen_bulk.measurableSet
      have hquad_m : AEStronglyMeasurable
          (fun x => ⟪a (gradient φ x),
            Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫)
          (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) := by
        have heq : (fun x => ⟪a (gradient φ x),
              Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫) =
            fun x => ∑ i : Fin d, ∑ j : Fin d,
              (a (gradient φ x)).ofLp i * hessianMatrix φ x i j * (a (gradient φ x)).ofLp j := by
          ext x
          rw [← frobInner_outerProd_eq_inner]
          simp only [frobInner, outerProd, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hi := (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable haφ_m
        have hj := (PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable haφ_m
        have hij : Measurable (fun x => hessianMatrix φ x i j) :=
          measurable_fderivMatrix_entry' (gradient φ) i j
        exact (hi.mul hij.aestronglyMeasurable).mul hj
      exact hρ_m.mul hquad_m
    refine (integrableOn_const hfin.ne (C := S.rhoMax * Lam * (max Ca 0) ^ 2)).mono' hmeas_fBulk ?_
    filter_upwards [hStruct.hessian_bounds_ae,
      ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
    have hH_psd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      have h2 := h1.add (Matrix.le_iff.mp hx.2.1)
      simpa using h2
    have hquad := inner_posSemidef_le_smul hH_psd hx.2.2 (a (gradient φ x))
    have hnn : 0 ≤ fBulk x := mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le hquad.1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hLam_nn : 0 ≤ Lam := (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le
    calc
      fBulk x
          ≤ S.rhoMax * (Lam * ‖a (gradient φ x)‖ ^ 2) :=
            mul_le_mul (S.le_rhoMax (interior_subset hx_mem.1)) hquad.2 hquad.1 S.rhoMax_pos.le
      _ ≤ S.rhoMax * (Lam * (max Ca 0) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha_bdd _) 2) hLam_nn)
              S.rhoMax_pos.le
      _ = S.rhoMax * Lam * (max Ca 0) ^ 2 := by ring
  have hBulk_lim : Tendsto (fun n =>
      ∫ x in interior S.Ω \ tear g.Ω g.G g.Y, ζ n x * fBulk x ∂volume)
      atTop (𝓝 (∫ x in interior S.Ω \ tear g.Ω g.G g.Y, fBulk x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |fBulk x|)
      (fun n => (hζ_cont n).aestronglyMeasurable.mul hfBulk_int.aestronglyMeasurable)
      hfBulk_int.abs (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ_bd n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζ_bd n x).2
    · filter_upwards [ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx
      simpa only [one_mul] using (hζ_lim x hx.1).mul_const (fBulk x)
  -- Surface integrability (from `lintegral_norm_jumpGradPhi_lt_top`) & DCT
  have hfSurf_meas := aestronglyMeasurable_surfaceIntegrand hd S hStruct a ha_cont.measurable
  have hfSurf_int : IntegrableOn fSurf (tear g.Ω g.G g.Y)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨hfSurf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have hdom_lt := lintegral_norm_jumpGradPhi_lt_top hd S hY hν hφ hStruct
      have hle : ∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal (fSurf x)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (S.rhoMax * (max Ca 0) ^ 2) *
            ∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal ‖g.jumpGradPhi x‖
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem htear_meas] with x hx
        rw [← ENNReal.ofReal_mul (mul_nonneg S.rhoMax_pos.le (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hJ0_n : ‖g.tearNormal x‖ ≤ 1 := by
          by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
          · rw [g.norm_tearNormal hreg]
          · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
        calc
          fSurf x ≤ ∫ _t in Icc (0 : ℝ) 1,
              S.rhoMax * (max Ca 0) ^ 2 * ‖g.jumpGradPhi x‖ ∂volume := by
                refine setIntegral_mono_on ?_ (integrableOn_const isCompact_Icc.measure_lt_top.ne)
                  measurableSet_Icc fun t _ => ?_
                · -- Integrability of continuous `t ↦ ...` on `[0, 1]`
                  have hcont_t : Continuous (fun t : ℝ =>
                      S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) := by
                    have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
                      unfold TearGeometry.jumpSegment
                      split_ifs
                      · exact ((continuous_const.sub continuous_id).smul continuous_const).add
                          (continuous_id.smul continuous_const)
                      · exact continuous_const
                    exact continuous_const.mul
                      (((ha_cont.comp hseg_c).inner continuous_const).pow 2)
                  exact hcont_t.continuousOn.integrableOn_compact isCompact_Icc
                · have hcs : ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤ (max Ca 0) ^ 2 := by
                    rw [← sq_abs]
                    have h1 : |⟪a (g.jumpSegment x t), g.tearNormal x⟫| ≤ max Ca 0 :=
                      (abs_real_inner_le_norm _ _).trans
                        ((mul_le_mul (ha_bdd _) hJ0_n (norm_nonneg _) hCa_nn).trans_eq (mul_one _))
                    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                  have hρle : S.ρ x ≤ S.rhoMax := S.le_rhoMax (interior_subset hx.1)
                  have hρcs : S.ρ x * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤
                      S.rhoMax * (max Ca 0) ^ 2 :=
                    mul_le_mul hρle hcs (sq_nonneg _) S.rhoMax_pos.le
                  nlinarith [norm_nonneg (g.jumpGradPhi x)]
          _ = S.rhoMax * (max Ca 0) ^ 2 * ‖g.jumpGradPhi x‖ := by
                simp
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdom_lt)
    · filter_upwards [ae_restrict_mem htear_meas] with x hx
      exact setIntegral_nonneg measurableSet_Icc fun _ _ =>
        mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _)) (sq_nonneg _)
  have hSurf_lim : Tendsto (fun n =>
      ∫ x in tear g.Ω g.G g.Y, ζ n x * fSurf x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 (∫ x in tear g.Ω g.G g.Y, fSurf x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |fSurf x|)
      (fun n => (hζ_cont n).aestronglyMeasurable.mul hfSurf_int.aestronglyMeasurable)
      hfSurf_int.abs (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hζ_bd n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hζ_bd n x).2
    · filter_upwards [ae_restrict_mem htear_meas] with x hx
      simpa only [one_mul] using (hζ_lim x hx.1).mul_const (fSurf x)
  exact ⟨hfBulk_int, hfSurf_int, tendsto_nhds_unique (hLHS_lim.congr hAB) (hBulk_lim.add hSurf_lim)⟩

/-- Null-set pushforward via outer regularity on `targetEnergy_eq_bulk_add_surface_of_continuous`:
if `E ⊆ ℝ^d` has `volume E = 0`, then:
1. for a.e. `x ∈ int Ω \ Σ`, `∇φ(x) ∉ E`;
2. for `μHE[d-1]`-a.e. `x ∈ Σ \ J`, for a.e. `t ∈ [0, 1]`, `σ(x, t) ∉ E`. -/
private lemma null_pushforward_of_volume_zero {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (hLiftedPhiA : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      let G := gradient (legendreConj S.Ω φ)
      liftedHessianPairing R ψ =
        ∫ p : EuclideanSpace ℝ (Fin d),
          frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume)
    (hLiftedPhiB : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let g := hStruct.toTearGeometry
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω (hφ.continuous hY hν).continuousOn
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      liftedHessianPairing R ψ =
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x) ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          ∫ t in Icc (0 : ℝ) 1,
            ‖g.jumpGradPhi x‖ *
              frobInner (ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
          ∂volume
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_null : volume E = 0) :
    let g := hStruct.toTearGeometry
    (∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y), gradient φ x ∉ E) ∧
    (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)),
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), g.jumpSegment x t ∉ E) := by
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hJ.distHessian_lower
  -- It suffices to prove the result for `E ∩ Metric.ball 0 (R : ℝ)` for every `R : ℕ`, then
  -- take a countable intersection over `R : ℕ`.
  suffices hbdd : ∀ R : ℕ,
      (∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y),
        gradient φ x ∉ E ∩ Metric.ball 0 (R : ℝ)) ∧
      (∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)),
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          g.jumpSegment x t ∉ E ∩ Metric.ball 0 (R : ℝ)) by
    constructor
    · have hall := ae_all_iff.mpr fun R : ℕ => (hbdd R).1
      filter_upwards [hall] with x hx hmem
      obtain ⟨R, hR⟩ := exists_nat_gt ‖gradient φ x‖
      exact hx R ⟨hmem, by simpa [Metric.mem_ball, dist_zero_right] using hR⟩
    · have hall := ae_all_iff.mpr fun R : ℕ => (hbdd R).2
      filter_upwards [hall] with x hx
      have hall_t := ae_all_iff.mpr hx
      filter_upwards [hall_t] with t ht hmem
      obtain ⟨R, hR⟩ := exists_nat_gt ‖g.jumpSegment x t‖
      exact ht R ⟨hmem, by simpa [Metric.mem_ball, dist_zero_right] using hR⟩
  intro R
  set ER : Set (EuclideanSpace ℝ (Fin d)) := E ∩ Metric.ball 0 (R : ℝ)
  have hER_null : volume ER = 0 := measure_mono_null Set.inter_subset_left hE_null
  -- For every `ε > 0`, choose an open set `U ⊇ ER` with `U ⊆ Metric.ball 0 (R + 1)` and
  -- `volume U < ENNReal.ofReal ε`, then exhaust `U` by continuous compactly supported `χ_n ↑ 1_U`!
  have hopen_bound : ∀ ε : ℝ, 0 < ε → ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ ER ⊆ U ∧
      (∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
        U.indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x) ∂volume ≤
          ENNReal.ofReal ((d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε / (S.rhoMin * lam))) ∧
      (∫⁻ x in tear g.Ω g.G g.Y,
        ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
          (∫⁻ t in Icc (0 : ℝ) 1, U.indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal ((d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε)) := by
    intro ε hε
    obtain ⟨U₀, hER_sub, hU₀_open, hU₀_lt⟩ :=
      Set.exists_isOpen_lt_of_lt ER (ENNReal.ofReal ε)
        (by rw [hER_null]; exact ENNReal.ofReal_pos.mpr hε)
    set U : Set (EuclideanSpace ℝ (Fin d)) := U₀ ∩ Metric.ball 0 ((R : ℝ) + 1)
    have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
    have hER_U : ER ⊆ U := Set.subset_inter hER_sub
      (Set.inter_subset_right.trans (Metric.ball_subset_ball (by linarith)))
    have hU_lt : volume U < ENNReal.ofReal ε :=
      (measure_mono Set.inter_subset_left).trans_lt hU₀_lt
    have hUc_ne : Uᶜ.Nonempty := by
      refine ⟨EuclideanSpace.single (0 : Fin d) ((R : ℝ) + 2), fun h => ?_⟩
      have hm := h.2
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
        at hm
      linarith
    -- Continuous compactly supported functions `χ n ↑ 1_U`.
    let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n p =>
      min 1 (((n : ℝ) + 1) * Metric.infDist p Uᶜ)
    have hχ_cont : ∀ n, Continuous (χ n) := fun n =>
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
    have hχ_bd : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1 := fun n p =>
      ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg), min_le_left _ _⟩
    have hχ_zero : ∀ n, ∀ p ∉ U, χ n p = 0 := fun n p hp => by
      simp [χ, Metric.infDist_zero_of_mem (Set.mem_compl hp)]
    have hχ_supp : ∀ n, HasCompactSupport (χ n) := fun n => by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)).of_isClosed_subset
        isClosed_closure ?_
      refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
      by_contra hnot
      have hpnotU : p ∉ U := fun h => hnot (Metric.ball_subset_closedBall h.2)
      exact hp (hχ_zero n p hpnotU)
    have hχ_mono : ∀ p, Monotone (fun n => χ n p) := fun p m n hmn => by
      dsimp only [χ]; gcongr; exact Metric.infDist_nonneg
    have hχ_lim : ∀ p, Tendsto (fun n => χ n p) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) p)) := by
      intro p
      by_cases hp : p ∈ U
      · rw [Set.indicator_of_mem hp]
        have hpos : 0 < Metric.infDist p Uᶜ :=
          (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hp)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist p Uᶜ)
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        dsimp only [χ]
        have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist p Uᶜ := by
          have h1 : 1 / Metric.infDist p Uᶜ < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have h2 := (div_lt_iff₀ hpos).mp h1
          linarith
        exact (min_eq_left hge).symm
      · rw [Set.indicator_of_notMem hp]
        exact tendsto_const_nhds.congr fun n => (hχ_zero n p hp).symm
    -- Apply `targetEnergy_eq_bulk_add_surface_of_continuous` to `a_{n,m}(p) := √(χ n p) • e_m`.
    have hstep_n : ∀ n : ℕ,
        (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
          χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace) ∂volume) +
        (∫ x in tear g.Ω g.G g.Y,
          S.ρ x * ‖g.jumpGradPhi x‖ * (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by
      intro n
      have hcoord : ∀ m : Fin d,
          (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume) +
          (∫ x in tear g.Ω g.G g.Y,
            ∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by
        intro m
        let a_nm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun p => Real.sqrt (χ n p) • EuclideanSpace.single m (1 : ℝ)
        have ha_cont : Continuous a_nm :=
          (Real.continuous_sqrt.comp (hχ_cont n)).smul continuous_const
        have ha_supp : HasCompactSupport a_nm := by
          refine (hχ_supp n).of_isClosed_subset isClosed_closure ?_
          refine closure_minimal (fun p hp => ?_) isClosed_closure
          by_contra hnot
          apply hp
          simp [a_nm, image_eq_zero_of_notMem_tsupport hnot]
        have hsplit := targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
          hLiftedPhiA hLiftedPhiB a_nm ha_cont ha_supp
        have ha_mem : MemLp a_nm 2 volume := by
          have hdom : MemLp ((tsupport a_nm).indicator (fun _ => (1 : ℝ))) 2 volume :=
            memLp_indicator_const (2 : ℝ≥0∞)
              isClosed_closure.measurableSet.nullMeasurableSet (1 : ℝ)
              (Or.inr (ha_supp.measure_lt_top (μ := volume)).ne)
          refine hdom.mono' ha_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
          by_cases hp : p ∈ tsupport a_nm
          · rw [Set.indicator_of_mem hp, norm_smul, PiLp.norm_single, norm_one, mul_one,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_one.mpr (hχ_bd n p).2
          · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp, norm_zero]
        have hte_le := (targetEnergy_bounds S hJ.lam_pos hφ_cont hφ_sc a_nm
          ha_cont.aestronglyMeasurable ha_mem).2.2
        have hnorm_int : ∫ p, ‖a_nm p‖ ^ 2 ∂volume ≤ ε := by
          have hpt_sq : ∀ p, ‖a_nm p‖ ^ 2 = χ n p := fun p => by
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hχ_bd n p).1]
          simp_rw [hpt_sq]
          have hdom_U : Integrable (U.indicator (fun _ => (1 : ℝ))) volume :=
            (integrableOn_const (hU_lt.trans ENNReal.ofReal_lt_top).ne).integrable_indicator
              hU_open.measurableSet
          have hχ_int : Integrable (χ n) volume :=
            (hχ_cont n).integrable_of_hasCompactSupport (hχ_supp n)
          calc
            ∫ p, χ n p ∂volume
                ≤ ∫ p, U.indicator (fun _ => (1 : ℝ)) p ∂volume :=
                  integral_mono hχ_int hdom_U fun p => by
                    by_cases hp : p ∈ U
                    · rw [Set.indicator_of_mem hp]; exact (hχ_bd n p).2
                    · rw [Set.indicator_of_notMem hp, hχ_zero n p hp]
            _ = volume.real U := by
                  rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
                    mul_one]
            _ ≤ ε := by
                  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_lt.le
                  rwa [ENNReal.toReal_ofReal hε.le] at h1
        have hBulk_eq : (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
              S.ρ x * ⟪a_nm (gradient φ x),
                Matrix.toEuclideanLin (hessianMatrix φ x) (a_nm (gradient φ x))⟫ ∂volume) =
            ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
              χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume := by
          refine setIntegral_congr_fun hStruct.isOpen_bulk.measurableSet fun x _ => ?_
          dsimp only [a_nm]
          rw [map_smul, real_inner_smul_left, real_inner_smul_right,
            inner_single_toEuclideanLin_single]
          calc
            S.ρ x * (Real.sqrt (χ n (gradient φ x)) *
                (Real.sqrt (χ n (gradient φ x)) * hessianMatrix φ x m m))
                = (Real.sqrt (χ n (gradient φ x)) * Real.sqrt (χ n (gradient φ x))) *
                    (S.ρ x * hessianMatrix φ x m m) := by ring
            _ = χ n (gradient φ x) * (S.ρ x * hessianMatrix φ x m m) := by
                  rw [Real.mul_self_sqrt (hχ_bd n _).1]
        have hSurf_eq : (∫ x in tear g.Ω g.G g.Y,
              ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a_nm (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
            ∫ x in tear g.Ω g.G g.Y,
              ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
            isOpen_interior.measurableSet.diff
              (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
          refine setIntegral_congr_fun htear_meas fun x _ =>
            setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          dsimp only [a_nm]
          rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (hχ_bd n _).1]
        rw [← hBulk_eq, ← hSurf_eq, ← hsplit.2.2]
        exact hte_le.trans (mul_le_mul_of_nonneg_left hnorm_int
          (mul_nonneg S.rhoMax_pos.le (pow_nonneg (inv_nonneg.mpr hJ.lam_pos.le) _)))
      -- Sum `hcoord` over `m : Fin d`!
      have hsum_le : ∑ m : Fin d,
          ((∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
              χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume) +
            (∫ x in tear g.Ω g.G g.Y,
              ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) ≤
          (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by
        calc
          _ ≤ ∑ _m : Fin d, S.rhoMax * lam⁻¹ ^ (d - 1) * ε := Finset.sum_le_sum fun m _ => hcoord m
          _ = (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by simp [mul_assoc]
      -- Pull finite sums inside the integrals using the already-proved integrability from `hsplit`.
      have hint_b : ∀ m : Fin d, IntegrableOn
          (fun x => χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m))
          (interior S.Ω \ tear g.Ω g.G g.Y) volume := fun m => by
        let a_nm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun p => Real.sqrt (χ n p) • EuclideanSpace.single m (1 : ℝ)
        have ha_cont : Continuous a_nm :=
          (Real.continuous_sqrt.comp (hχ_cont n)).smul continuous_const
        have ha_supp : HasCompactSupport a_nm := by
          refine (hχ_supp n).of_isClosed_subset isClosed_closure ?_
          refine closure_minimal (fun p hp => ?_) isClosed_closure
          by_contra hnot; apply hp; simp [a_nm, image_eq_zero_of_notMem_tsupport hnot]
        have h1 := (targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
          hLiftedPhiA hLiftedPhiB a_nm ha_cont ha_supp).1
        refine h1.congr_fun (fun x _ => ?_) hStruct.isOpen_bulk.measurableSet
        dsimp only [a_nm]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right,
          inner_single_toEuclideanLin_single]
        calc
          S.ρ x * (Real.sqrt (χ n (gradient φ x)) *
              (Real.sqrt (χ n (gradient φ x)) * hessianMatrix φ x m m))
              = (Real.sqrt (χ n (gradient φ x)) * Real.sqrt (χ n (gradient φ x))) *
                  (S.ρ x * hessianMatrix φ x m m) := by ring
          _ = χ n (gradient φ x) * (S.ρ x * hessianMatrix φ x m m) := by
                rw [Real.mul_self_sqrt (hχ_bd n _).1]
      have hint_s : ∀ m : Fin d, IntegrableOn
          (fun x => ∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
              ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume)
          (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := fun m => by
        let a_nm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun p => Real.sqrt (χ n p) • EuclideanSpace.single m (1 : ℝ)
        have ha_cont : Continuous a_nm :=
          (Real.continuous_sqrt.comp (hχ_cont n)).smul continuous_const
        have ha_supp : HasCompactSupport a_nm := by
          refine (hχ_supp n).of_isClosed_subset isClosed_closure ?_
          refine closure_minimal (fun p hp => ?_) isClosed_closure
          by_contra hnot; apply hp; simp [a_nm, image_eq_zero_of_notMem_tsupport hnot]
        have h1 := (targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
          hLiftedPhiA hLiftedPhiB a_nm ha_cont ha_supp).2.1
        have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
          isOpen_interior.measurableSet.diff
            (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
        refine h1.congr_fun (fun x _ => setIntegral_congr_fun measurableSet_Icc fun t _ => ?_)
          htear_meas
        dsimp only [a_nm]
        rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (hχ_bd n _).1]
      have hsum_b : (∑ m : Fin d, ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume) =
          ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            ∑ m : Fin d, χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume :=
        (integral_finsetSum Finset.univ (fun m _ => hint_b m)).symm
      have hsum_s : (∑ m : Fin d, ∫ x in tear g.Ω g.G g.Y,
            ∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
          ∫ x in tear g.Ω g.G g.Y,
            ∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
        (integral_finsetSum Finset.univ (fun m _ => hint_s m)).symm
      rw [Finset.sum_add_distrib, hsum_b, hsum_s] at hsum_le
      have hBulk_tr : (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            ∑ m : Fin d, χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x) m m) ∂volume) =
          ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace) ∂volume := by
        refine setIntegral_congr_fun hStruct.isOpen_bulk.measurableSet fun x _ => ?_
        simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      have hSurf_tr : (∫ x in tear g.Ω g.G g.Y,
            ∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
          ∫ x in tear g.Ω g.G g.Y,
            S.ρ x * ‖g.jumpGradPhi x‖ * (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
        have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
          hStruct.hausdorff_junctions_eq_zero hd
        have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
          isOpen_interior.measurableSet.diff
            (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
        refine integral_congr_ae ?_
        have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
          have h1 := ae_restrict_mem (μ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
            htear_meas
          have h2 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
              (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
            rw [ae_iff]
            exact measure_mono_null (fun _ hx => not_not.mp hx)
              (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
          filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
        filter_upwards [hreg_ae] with x hx
        have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
          unfold TearGeometry.jumpSegment
          simp only [hx, ↓reduceDIte]
          exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hsum_t : (∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume) =
            ∫ t in Icc (0 : ℝ) 1, ∑ m : Fin d,
              S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume :=
          (integral_finsetSum Finset.univ (fun m _ =>
            (continuous_const.mul (((hχ_cont n).comp hseg_c).mul
              continuous_const)).continuousOn.integrableOn_compact isCompact_Icc)).symm
        rw [hsum_t, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have hnorm1 : ∑ m : Fin d, ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2 = 1 := by
          have hsq : ‖g.tearNormal x‖ ^ 2 = 1 := by rw [g.norm_tearNormal hx, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using hsq
        rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm1, mul_one]
      rw [hBulk_tr, hSurf_tr] at hsum_le
      exact hsum_le
    refine ⟨U, hU_open, hER_U, ?_, ?_⟩
    · -- Bulk part via monotone convergence on `χ n (∇φ x) ↑ 1_U (∇φ x)`.
      have hbulk_n : ∀ n : ℕ,
          ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
            ENNReal.ofReal (χ n (gradient φ x)) ∂volume ≤
          ENNReal.ofReal ((d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε / (S.rhoMin * lam)) := by
        intro n
        have hsurf_nn : 0 ≤ ∫ x in tear g.Ω g.G g.Y,
            S.ρ x * ‖g.jumpGradPhi x‖ * (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
            isOpen_interior.measurableSet.diff
              (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
          exact setIntegral_nonneg htear_meas fun x hx =>
            mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
              (setIntegral_nonneg measurableSet_Icc fun t _ => (hχ_bd n _).1)
        have hbulk_le : ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace) ∂volume ≤
            (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by linarith [hstep_n n]
        have htr_ge : ∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y),
            S.rhoMin * lam ≤ S.ρ x * (hessianMatrix φ x).trace := by
          filter_upwards [hStruct.hessian_bounds_ae,
            ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
          have hdiag_ge : ∀ m : Fin d, lam ≤ (hessianMatrix φ x) m m := fun m => by
            have hnn := (Matrix.le_iff.mp hx.2.1).dotProduct_mulVec_nonneg
              (EuclideanSpace.single m (1 : ℝ)).ofLp
            simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
            have h1 : (EuclideanSpace.single m (1 : ℝ)).ofLp ⬝ᵥ
                (EuclideanSpace.single m (1 : ℝ)).ofLp = 1 := by
              simp [dotProduct, PiLp.single_apply]
            have h2 : (EuclideanSpace.single m (1 : ℝ)).ofLp ⬝ᵥ
                ((hessianMatrix φ x) *ᵥ (EuclideanSpace.single m (1 : ℝ)).ofLp) =
                (hessianMatrix φ x) m m := by
              simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
            rw [h1, h2, mul_one] at hnn
            linarith
          have htr : lam ≤ (hessianMatrix φ x).trace := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
            have hsum : (d : ℝ) * lam ≤ (hessianMatrix φ x).trace := by
              calc
                (d : ℝ) * lam = ∑ _m : Fin d, lam := by simp
                _ ≤ ∑ m : Fin d, (hessianMatrix φ x) m m := Finset.sum_le_sum fun m _ => hdiag_ge m
                _ = (hessianMatrix φ x).trace := rfl
            nlinarith [hStruct.lam_pos]
          exact mul_le_mul (S.rhoMin_le (interior_subset hx_mem.1)) htr hStruct.lam_pos.le
            (S.pos_ρ x (interior_subset hx_mem.1)).le
        have hfin_bulk : volume (interior S.Ω \ tear g.Ω g.G g.Y) < ⊤ :=
          (measure_mono (Set.sdiff_subset.trans interior_subset)).trans_lt
            S.isCompact_Ω.measure_lt_top
        have hgrad_cont : ContinuousOn (gradient φ) (interior S.Ω \ tear g.Ω g.G g.Y) := by
          have hbulk_union : interior S.Ω \ tear g.Ω g.G g.Y = ⋃ l, componentRegion g.G g.Y l := by
            ext x; simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
            exact ⟨fun ⟨h1, h2⟩ => h2 h1,
              fun ⟨l, hl⟩ => ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩⟩
          intro x hx; rw [hbulk_union] at hx
          obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
          have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
            (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
          have h2 : ContinuousOn (fderiv ℝ φ) (componentRegion g.G g.Y l) :=
            h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
          have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
          exact ((hdual.comp_continuousOn h2).continuousAt
            ((hStruct.isOpen_componentRegion l).mem_nhds hl)).continuousWithinAt
        have hχφ_int : IntegrableOn (fun x => χ n (gradient φ x))
            (interior S.Ω \ tear g.Ω g.G g.Y) volume :=
          (integrableOn_const hfin_bulk.ne (C := (1 : ℝ))).mono'
            (((hχ_cont n).comp_continuousOn hgrad_cont).aestronglyMeasurable
              hStruct.isOpen_bulk.measurableSet)
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hχ_bd n _).1]; exact (hχ_bd n _).2)
        have htr_int : IntegrableOn
            (fun x => χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace))
            (interior S.Ω \ tear g.Ω g.G g.Y) volume := by
          -- Bound by `1 * S.rhoMax * d * Lam`.
          have hmeas_tr : AEStronglyMeasurable
              (fun x => χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace))
              (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) := by
            have h1 : AEStronglyMeasurable (fun x => χ n (gradient φ x))
                (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
              ((hχ_cont n).comp_continuousOn hgrad_cont).aestronglyMeasurable
                hStruct.isOpen_bulk.measurableSet
            have h2 : AEStronglyMeasurable S.ρ
                (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
              (S.continuousOn_ρ.mono (Set.sdiff_subset.trans interior_subset)).aestronglyMeasurable
                hStruct.isOpen_bulk.measurableSet
            have h3 : Measurable (fun x => (hessianMatrix φ x).trace) := by
              unfold Matrix.trace
              exact Finset.measurable_sum Finset.univ fun m _ =>
                measurable_fderivMatrix_entry' (gradient φ) m m
            exact h1.mul (h2.mul h3.aestronglyMeasurable)
          refine (integrableOn_const hfin_bulk.ne (C := S.rhoMax * (d : ℝ) * Lam)).mono' hmeas_tr ?_
          filter_upwards [hStruct.hessian_bounds_ae,
            ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
          have hdiag_b : ∀ m : Fin d,
              0 ≤ (hessianMatrix φ x) m m ∧ (hessianMatrix φ x) m m ≤ Lam := by
            intro m
            have hH_psd : (hessianMatrix φ x).PosSemidef := by
              have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
                Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
              simpa using h1.add (Matrix.le_iff.mp hx.2.1)
            have hq := inner_posSemidef_le_smul hH_psd hx.2.2 (EuclideanSpace.single m (1 : ℝ))
            rw [inner_single_toEuclideanLin_single, PiLp.norm_single, norm_one, one_pow, mul_one]
              at hq
            exact hq
          have htr_nn : 0 ≤ (hessianMatrix φ x).trace :=
            Finset.sum_nonneg fun m _ => (hdiag_b m).1
          have htr_le : (hessianMatrix φ x).trace ≤ (d : ℝ) * Lam := by
            calc
              (hessianMatrix φ x).trace = ∑ m : Fin d, (hessianMatrix φ x) m m := rfl
              _ ≤ ∑ _m : Fin d, Lam := Finset.sum_le_sum fun m _ => (hdiag_b m).2
              _ = (d : ℝ) * Lam := by simp
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_bd n _).1
            (mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le htr_nn))]
          calc
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace)
                ≤ 1 * (S.rhoMax * ((d : ℝ) * Lam)) :=
                  mul_le_mul (hχ_bd n _).2
                    (mul_le_mul (S.le_rhoMax (interior_subset hx_mem.1)) htr_le htr_nn
                      S.rhoMax_pos.le)
                    (mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le htr_nn) zero_le_one
            _ = S.rhoMax * (d : ℝ) * Lam := by ring
        have hint_le : (S.rhoMin * lam) * ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) ∂volume ≤ (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by
          rw [← integral_const_mul]
          refine (integral_mono_ae (hχφ_int.const_mul _) htr_int ?_).trans hbulk_le
          filter_upwards [htr_ge] with x hx
          rw [mul_comm (S.rhoMin * lam)]
          exact mul_le_mul_of_nonneg_left hx (hχ_bd n _).1
        have hreal_le : ∫ x in interior S.Ω \ tear g.Ω g.G g.Y, χ n (gradient φ x) ∂volume ≤
            (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε / (S.rhoMin * lam) := by
          rw [le_div_iff₀ (mul_pos S.rhoMin_pos hStruct.lam_pos)]
          linarith
        rw [← ofReal_integral_eq_lintegral_ofReal hχφ_int (ae_of_all _ fun _ => (hχ_bd n _).1)]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have hsup_eq : (fun x => U.indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x)) =
          fun x => ⨆ n : ℕ, ENNReal.ofReal (χ n (gradient φ x)) := by
        ext x
        have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (gradient φ x))
        have hmono : Monotone (fun n => ENNReal.ofReal (χ n (gradient φ x))) :=
          fun m n hmn => ENNReal.ofReal_le_ofReal (hχ_mono (gradient φ x) hmn)
        have heq := tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim
        by_cases hmem : gradient φ x ∈ U
        · rw [Set.indicator_of_mem hmem, ENNReal.ofReal_one] at heq
          rw [Set.indicator_of_mem hmem]
          exact heq.symm
        · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero] at heq
          rw [Set.indicator_of_notMem hmem]
          exact heq.symm
      rw [hsup_eq, lintegral_iSup']
      · exact iSup_le hbulk_n
      · intro n
        have hgrad_cont : ContinuousOn (gradient φ) (interior S.Ω \ tear g.Ω g.G g.Y) := by
          have hbulk_union : interior S.Ω \ tear g.Ω g.G g.Y = ⋃ l, componentRegion g.G g.Y l := by
            ext x; simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
            exact ⟨fun ⟨h1, h2⟩ => h2 h1,
              fun ⟨l, hl⟩ => ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩⟩
          intro x hx; rw [hbulk_union] at hx
          obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
          have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
            (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
          have h2 : ContinuousOn (fderiv ℝ φ) (componentRegion g.G g.Y l) :=
            h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
          have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
          exact ((hdual.comp_continuousOn h2).continuousAt
            ((hStruct.isOpen_componentRegion l).mem_nhds hl)).continuousWithinAt
        exact (((hχ_cont n).comp_continuousOn hgrad_cont).aestronglyMeasurable
          hStruct.isOpen_bulk.measurableSet).aemeasurable.ennreal_ofReal
      · exact ae_of_all _ fun x m n hmn => ENNReal.ofReal_le_ofReal (hχ_mono _ hmn)
    · -- Surface part via monotone convergence on `χ n (σ(x, t)) ↑ 1_U (σ(x, t))`.
      have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
        isOpen_interior.measurableSet.diff
          (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
      have hsurf_n : ∀ n : ℕ,
          ∫⁻ x in tear g.Ω g.G g.Y,
            ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
              (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (χ n (g.jumpSegment x t)) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal ((d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε) := by
        intro n
        have hbulk_nn : 0 ≤ ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
            χ n (gradient φ x) * (S.ρ x * (hessianMatrix φ x).trace) ∂volume := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [hStruct.hessian_bounds_ae,
            ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
          have htr_nn : 0 ≤ (hessianMatrix φ x).trace := by
            refine Finset.sum_nonneg fun m _ => ?_
            have hH_psd : (hessianMatrix φ x).PosSemidef := by
              have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
                Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
              simpa using h1.add (Matrix.le_iff.mp hx.2.1)
            have hq := (inner_posSemidef_le_smul hH_psd hx.2.2 (EuclideanSpace.single m (1 : ℝ))).1
            rwa [inner_single_toEuclideanLin_single] at hq
          exact mul_nonneg (hχ_bd n _).1
            (mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le htr_nn)
        have hsurf_le : ∫ x in tear g.Ω g.G g.Y,
            S.ρ x * ‖g.jumpGradPhi x‖ * (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
            (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * ε := by linarith [hstep_n n]
        have hsurf_int : IntegrableOn
            (fun x => S.ρ x * ‖g.jumpGradPhi x‖ *
              (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume))
            (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          -- Already proved integrable as finite sum over `m : Fin d`.
          have hint_m : ∀ m : Fin d, IntegrableOn
              (fun x => ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume)
              (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := fun m => by
            let a_nm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
              fun p => Real.sqrt (χ n p) • EuclideanSpace.single m (1 : ℝ)
            have ha_cont : Continuous a_nm :=
              (Real.continuous_sqrt.comp (hχ_cont n)).smul continuous_const
            have ha_supp : HasCompactSupport a_nm := by
              refine (hχ_supp n).of_isClosed_subset isClosed_closure ?_
              refine closure_minimal (fun p hp => ?_) isClosed_closure
              by_contra hnot; apply hp; simp [a_nm, image_eq_zero_of_notMem_tsupport hnot]
            have h1 := (targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
              hLiftedPhiA hLiftedPhiB a_nm ha_cont ha_supp).2.1
            refine h1.congr_fun (fun x _ => setIntegral_congr_fun measurableSet_Icc fun t _ => ?_)
              htear_meas
            dsimp only [a_nm]
            rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (hχ_bd n _).1]
          have hsum_int : IntegrableOn
              (fun x => ∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume)
              (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
            have hgen : ∀ s : Finset (Fin d), IntegrableOn
                (fun x => ∑ m ∈ s, ∫ t in Icc (0 : ℝ) 1,
                  S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                    ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume)
                (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
              intro s
              induction s using Finset.induction_on with
              | empty =>
                simp only [Finset.sum_empty]
                exact integrableOn_zero
              | @insert a t ha ih =>
                simp_rw [Finset.sum_insert ha]
                exact (hint_m a).add ih
            exact hgen Finset.univ
          refine hsum_int.congr ?_
          have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (junctions g.Ω g.G g.Y) = 0 :=
            hStruct.hausdorff_junctions_eq_zero hd
          have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
              (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
            have h1 := ae_restrict_mem (μ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
              htear_meas
            have h2 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
              rw [ae_iff]
              exact measure_mono_null (fun _ hx => not_not.mp hx)
                (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
            filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
          filter_upwards [hreg_ae] with x hx
          have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
            unfold TearGeometry.jumpSegment
            simp only [hx, ↓reduceDIte]
            exact ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hsum_t : (∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume) =
              ∫ t in Icc (0 : ℝ) 1, ∑ m : Fin d,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume :=
            (integral_finsetSum Finset.univ (fun m _ =>
              (continuous_const.mul (((hχ_cont n).comp hseg_c).mul
                continuous_const)).continuousOn.integrableOn_compact isCompact_Icc)).symm
          rw [hsum_t, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          have hnorm1 : ∑ m : Fin d, ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2 = 1 := by
            have hsq : ‖g.tearNormal x‖ ^ 2 = 1 := by rw [g.norm_tearNormal hx, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using hsq
          rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm1, mul_one]
        have hlin_eq : ∫⁻ x in tear g.Ω g.G g.Y,
            ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
              (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (χ n (g.jumpSegment x t)) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
            ∫⁻ x in tear g.Ω g.G g.Y,
              ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖ *
                (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume))
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem htear_meas] with x hx
          have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
            unfold TearGeometry.jumpSegment
            split_ifs
            · exact ((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const)
            · exact continuous_const
          have hint_t : IntegrableOn (fun t => χ n (g.jumpSegment x t)) (Icc (0 : ℝ) 1) volume :=
            ((hχ_cont n).comp hseg_c).continuousOn.integrableOn_compact isCompact_Icc
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (hχ_bd n _).1),
            ← ENNReal.ofReal_mul (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))]
        rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hsurf_int]
        · exact ENNReal.ofReal_le_ofReal hsurf_le
        · filter_upwards [ae_restrict_mem htear_meas] with x hx
          exact mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
            (setIntegral_nonneg measurableSet_Icc fun _ _ => (hχ_bd n _).1)
      -- Pass `n → ∞` inside the inner AND outer `lintegral` via `lintegral_iSup'`!
      have hinner_sup : ∀ x,
          (∫⁻ t in Icc (0 : ℝ) 1, U.indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume) =
          ⨆ n : ℕ, ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (χ n (g.jumpSegment x t)) ∂volume := by
        intro x
        have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
          unfold TearGeometry.jumpSegment
          split_ifs
          · exact ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          · exact continuous_const
        have hpt : (fun t => U.indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t)) =
            fun t => ⨆ n : ℕ, ENNReal.ofReal (χ n (g.jumpSegment x t)) := by
          ext t
          have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (g.jumpSegment x t))
          have hmono : Monotone (fun n => ENNReal.ofReal (χ n (g.jumpSegment x t))) :=
            fun m n hmn => ENNReal.ofReal_le_ofReal (hχ_mono _ hmn)
          have heq := tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim
          by_cases hmem : g.jumpSegment x t ∈ U
          · rw [Set.indicator_of_mem hmem, ENNReal.ofReal_one] at heq
            rw [Set.indicator_of_mem hmem]
            exact heq.symm
          · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero] at heq
            rw [Set.indicator_of_notMem hmem]
            exact heq.symm
        rw [hpt, lintegral_iSup]
        · intro n
          exact ENNReal.measurable_ofReal.comp ((hχ_cont n).measurable.comp hseg_c.measurable)
        · intro m n hmn t; exact ENNReal.ofReal_le_ofReal (hχ_mono _ hmn)
      have houter_sup : (fun x => ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
            ∫⁻ t in Icc (0 : ℝ) 1, U.indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume) =
          fun x => ⨆ n : ℕ, ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
            ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (χ n (g.jumpSegment x t)) ∂volume := by
        ext x
        rw [hinner_sup x, ENNReal.mul_iSup]
      rw [houter_sup, lintegral_iSup']
      · exact iSup_le hsurf_n
      · intro n
        -- `aemeasurable` because equal a.e. to `ENNReal.ofReal` of the integrable surface function!
        have h1 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
            (tear g.Ω g.G g.Y)),
            ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
              (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (χ n (g.jumpSegment x t)) ∂volume) =
            ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖ *
              (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume)) := by
          filter_upwards [ae_restrict_mem htear_meas] with x hx
          have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
            unfold TearGeometry.jumpSegment
            split_ifs
            · exact ((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const)
            · exact continuous_const
          have hint_t : IntegrableOn (fun t => χ n (g.jumpSegment x t)) (Icc (0 : ℝ) 1) volume :=
            ((hχ_cont n).comp hseg_c).continuousOn.integrableOn_compact isCompact_Icc
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (hχ_bd n _).1),
            ← ENNReal.ofReal_mul (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))]
        -- Reuse the `m`-sum measurability!
        have hmeas_sum : AEStronglyMeasurable
            (fun x => S.ρ x * ‖g.jumpGradPhi x‖ *
              (∫ t in Icc (0 : ℝ) 1, χ n (g.jumpSegment x t) ∂volume))
            ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) := by
          have hm : ∀ m : Fin d, AEStronglyMeasurable
              (fun x => ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume)
              ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) :=
            fun m => by
              let a_nm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
                fun p => Real.sqrt (χ n p) • EuclideanSpace.single m (1 : ℝ)
              have ha_cont : Continuous a_nm :=
                (Real.continuous_sqrt.comp (hχ_cont n)).smul continuous_const
              have ha_supp : HasCompactSupport a_nm := by
                refine (hχ_supp n).of_isClosed_subset isClosed_closure ?_
                refine closure_minimal (fun p hp => ?_) isClosed_closure
                by_contra hnot; apply hp; simp [a_nm, image_eq_zero_of_notMem_tsupport hnot]
              have h2 := (targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
                hLiftedPhiA hLiftedPhiB a_nm ha_cont ha_supp).2.1.aestronglyMeasurable
              refine h2.congr ?_
              filter_upwards [ae_restrict_mem htear_meas] with x _
              refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
              dsimp only [a_nm]; rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (hχ_bd n _).1]
          have hsum_m := Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ => hm m
          refine hsum_m.congr ?_
          have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
              (junctions g.Ω g.G g.Y) = 0 :=
            hStruct.hausdorff_junctions_eq_zero hd
          have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
              (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
            have h1' := ae_restrict_mem (μ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))
              htear_meas
            have h2' : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
                (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
              rw [ae_iff]
              exact measure_mono_null (fun _ hx => not_not.mp hx)
                (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
            filter_upwards [h1', h2'] with x h1' h2'; exact ⟨h1', h2'⟩
          filter_upwards [hreg_ae] with x hx
          have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
            unfold TearGeometry.jumpSegment
            simp only [hx, ↓reduceDIte]
            exact ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hsum_t : (∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume) =
              ∫ t in Icc (0 : ℝ) 1, ∑ m : Fin d,
                S.ρ x * ‖g.jumpGradPhi x‖ * (χ n (g.jumpSegment x t) *
                  ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2) ∂volume :=
            (integral_finsetSum Finset.univ (fun m _ =>
              (continuous_const.mul (((hχ_cont n).comp hseg_c).mul
                continuous_const)).continuousOn.integrableOn_compact isCompact_Icc)).symm
          rw [hsum_t, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          have hnorm1 : ∑ m : Fin d, ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2 = 1 := by
            have hsq : ‖g.tearNormal x‖ ^ 2 = 1 := by rw [g.norm_tearNormal hx, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using hsq
          rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm1, mul_one]
        exact (hmeas_sum.aemeasurable.ennreal_ofReal).congr (h1.mono fun _ hx => hx.symm)
      · exact ae_of_all _ fun x m n hmn =>
          mul_le_mul_of_nonneg_left
            (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hχ_mono _ hmn)) zero_le
  -- Intersect `U_j` for `ε = 1 / (j + 1)` to get `0` measure on `ER`!
  choose U hU_open hER_U hU_bulk hU_surf using fun j : ℕ =>
    hopen_bound (1 / ((j : ℝ) + 1)) (by positivity)
  constructor
  · have hzero : ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
        (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x) ∂volume = 0 := by
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      rw [zero_add]
      set C : ℝ := (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) / (S.rhoMin * lam)
      obtain ⟨j, hj⟩ := exists_nat_gt (C / (δ : ℝ))
      have hle_j : ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
            (⋂ i : ℕ, U i).indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x) ∂volume ≤
          ENNReal.ofReal (C * (1 / ((j : ℝ) + 1))) := by
        have h1 : ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
              (⋂ i : ℕ, U i).indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x) ∂volume ≤
            ∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y,
              (U j).indicator (fun _ => (1 : ℝ≥0∞)) (gradient φ x) ∂volume :=
          lintegral_mono fun x => Set.indicator_le_indicator_of_subset (Set.iInter_subset U j)
            (fun _ => zero_le) _
        have h2 := hU_bulk j
        have heq : (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1) * (1 / ((j : ℝ) + 1)) / (S.rhoMin * lam) =
            C * (1 / ((j : ℝ) + 1)) := by dsimp [C]; ring
        rw [heq] at h2
        exact h1.trans h2
      refine hle_j.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδp : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : C / (δ : ℝ) < (j : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hδp).mp h1
      rw [mul_one_div, div_le_iff₀ hjp]
      linarith
    have hae := (lintegral_eq_zero_iff' ?_).mp hzero
    · filter_upwards [hae] with x hx hmem
      have hmemI : gradient φ x ∈ ⋂ j : ℕ, U j := Set.mem_iInter.mpr fun j => hER_U j hmem
      rw [Set.indicator_of_mem hmemI] at hx
      exact one_ne_zero hx
    · have hgrad_cont : ContinuousOn (gradient φ) (interior S.Ω \ tear g.Ω g.G g.Y) := by
        have hbulk_union : interior S.Ω \ tear g.Ω g.G g.Y = ⋃ l, componentRegion g.G g.Y l := by
          ext x; simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
          exact ⟨fun ⟨h1, h2⟩ => h2 h1,
            fun ⟨l, hl⟩ => ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩⟩
        intro x hx; rw [hbulk_union] at hx
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
        have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
          (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
        have h2 : ContinuousOn (fderiv ℝ φ) (componentRegion g.G g.Y l) :=
          h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
        have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
        exact ((hdual.comp_continuousOn h2).continuousAt
          ((hStruct.isOpen_componentRegion l).mem_nhds hl)).continuousWithinAt
      have hI_meas : MeasurableSet (⋂ j : ℕ, U j) :=
        MeasurableSet.iInter fun j => (hU_open j).measurableSet
      exact ((measurable_const.indicator hI_meas).comp_aemeasurable
        (hgrad_cont.aestronglyMeasurable hStruct.isOpen_bulk.measurableSet).aemeasurable)
  · have hzero : ∫⁻ x in tear g.Ω g.G g.Y,
        ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
          (∫⁻ t in Icc (0 : ℝ) 1,
            (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      rw [zero_add]
      set C : ℝ := (d : ℝ) * S.rhoMax * lam⁻¹ ^ (d - 1)
      obtain ⟨j, hj⟩ := exists_nat_gt (C / (δ : ℝ))
      have hle_j : ∫⁻ x in tear g.Ω g.G g.Y,
            ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
              (∫⁻ t in Icc (0 : ℝ) 1,
                (⋂ i : ℕ, U i).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (C * (1 / ((j : ℝ) + 1))) := by
        have h1 : ∫⁻ x in tear g.Ω g.G g.Y,
              ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
                (∫⁻ t in Icc (0 : ℝ) 1,
                  (⋂ i : ℕ, U i).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
            ∫⁻ x in tear g.Ω g.G g.Y,
              ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
                (∫⁻ t in Icc (0 : ℝ) 1,
                  (U j).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
          lintegral_mono fun x => mul_le_mul_of_nonneg_left
            (lintegral_mono fun t => Set.indicator_le_indicator_of_subset (Set.iInter_subset U j)
              (fun _ => zero_le) _) zero_le
        exact h1.trans (hU_surf j)
      refine hle_j.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδp : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have hjp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : C / (δ : ℝ) < (j : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hδp).mp h1
      rw [mul_one_div, div_le_iff₀ hjp]
      linarith
    have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
      isOpen_interior.measurableSet.diff
        (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
    have hJ0 : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (junctions g.Ω g.G g.Y) = 0 :=
      hStruct.hausdorff_junctions_eq_zero hd
    have hreg_ae : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
      have h1 := ae_restrict_mem (μ := (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) htear_meas
      have h2 : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
          (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y := by
        rw [ae_iff]
        exact measure_mono_null (fun _ hx => not_not.mp hx)
          (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hJ0.le))
      filter_upwards [h1, h2] with x h1 h2; exact ⟨h1, h2⟩
    -- Prove `AEMeasurable` of the outer integrand via the same `Sij` decomposition on `tear \ J`
    -- (or simply use `lintegral_eq_zero_iff'` with `aemeasurable_of_ae_eq`!).
    have hae_outer_meas : AEMeasurable
        (fun x => ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) *
          ∫⁻ t in Icc (0 : ℝ) 1,
            (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume)
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) := by
      -- Apply `aestronglyMeasurable_surfaceIntegrand` to `(⋂ j, U j).indicator (fun _ => e_m)`.
      have hI_meas : MeasurableSet (⋂ j : ℕ, U j) :=
        MeasurableSet.iInter fun j => (hU_open j).measurableSet
      have hm : ∀ m : Fin d, AEStronglyMeasurable
          (fun x => ∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ *
              ⟪(⋂ j : ℕ, U j).indicator (fun _ => EuclideanSpace.single m (1 : ℝ))
                (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
          ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) :=
        fun m => aestronglyMeasurable_surfaceIntegrand hd S hStruct _
          (measurable_const.indicator hI_meas)
      have hsum_m := Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ => hm m
      refine (hsum_m.aemeasurable.ennreal_ofReal).congr ?_
      filter_upwards [hreg_ae] with x hx
      have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
        unfold TearGeometry.jumpSegment
        simp only [hx, ↓reduceDIte]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hint_m : ∀ m : Fin d, IntegrableOn
          (fun t => S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪(⋂ j : ℕ, U j).indicator (fun _ => EuclideanSpace.single m (1 : ℝ))
              (g.jumpSegment x t), g.tearNormal x⟫ ^ 2)
          (Icc (0 : ℝ) 1) volume := fun m => by
        have hmeas_t : Measurable (fun t => S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪(⋂ j : ℕ, U j).indicator (fun _ => EuclideanSpace.single m (1 : ℝ))
              (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) :=
          measurable_const.mul
            ((continuous_inner.measurable.comp
              (((measurable_const.indicator hI_meas).comp hseg_c.measurable).prodMk
                measurable_const)).pow_const 2)
        refine (integrableOn_const isCompact_Icc.measure_lt_top.ne
          (C := S.ρ x * ‖g.jumpGradPhi x‖)).mono' hmeas_t.aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have hnn : 0 ≤ S.ρ x * ‖g.jumpGradPhi x‖ :=
          mul_nonneg (S.pos_ρ x (interior_subset hx.1.1)).le (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
        refine mul_le_of_le_one_right hnn ?_
        by_cases hmem : g.jumpSegment x t ∈ ⋂ j : ℕ, U j
        · rw [Set.indicator_of_mem hmem, ← sq_abs]
          have h1 : |⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫| ≤ 1 := by
            calc
              |⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫|
                  ≤ ‖EuclideanSpace.single m (1 : ℝ)‖ * ‖g.tearNormal x‖ :=
                    abs_real_inner_le_norm _ _
              _ = 1 := by rw [PiLp.norm_single, norm_one, g.norm_tearNormal hx, mul_one]
          nlinarith [abs_nonneg ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫]
        · simp [Set.indicator_of_notMem hmem]
      have hsum_eq : (∑ m : Fin d, ∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ *
              ⟪(⋂ j : ℕ, U j).indicator (fun _ => EuclideanSpace.single m (1 : ℝ))
                (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume) =
          S.ρ x * ‖g.jumpGradPhi x‖ *
            ∫ t in Icc (0 : ℝ) 1, (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ)) (g.jumpSegment x t)
              ∂volume := by
        rw [← integral_finsetSum Finset.univ fun m _ => hint_m m, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        by_cases hmem : g.jumpSegment x t ∈ ⋂ j : ℕ, U j
        · simp only [Set.indicator_of_mem hmem, mul_one]
          have hnorm1 : ∑ m : Fin d, ⟪EuclideanSpace.single m (1 : ℝ), g.tearNormal x⟫ ^ 2 = 1 := by
            have hsq : ‖g.tearNormal x‖ ^ 2 = 1 := by rw [g.norm_tearNormal hx, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using hsq
          rw [← Finset.mul_sum, hnorm1, mul_one]
        · simp [Set.indicator_of_notMem hmem]
      rw [hsum_eq]
      have hint_ind : IntegrableOn
          (fun t => (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ)) (g.jumpSegment x t))
          (Icc (0 : ℝ) 1) volume :=
        (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := (1 : ℝ))).mono'
          ((measurable_const.indicator hI_meas).comp hseg_c.measurable).aestronglyMeasurable
          (ae_of_all _ fun t => by by_cases h : g.jumpSegment x t ∈ ⋂ j, U j <;> simp [h])
      rw [ENNReal.ofReal_mul (mul_nonneg (S.pos_ρ x (interior_subset hx.1.1)).le (norm_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal hint_ind
          (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
      congr 1
      refine lintegral_congr fun t => ?_
      by_cases h : g.jumpSegment x t ∈ ⋂ j, U j <;> simp [h]
    have hae := (lintegral_eq_zero_iff' hae_outer_meas).mp hzero
    filter_upwards [hreg_ae, hae] with x hx hx0
    have hpos_x : ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (S.pos_ρ x (interior_subset hx.1.1)) (g.norm_jumpGradPhi_pos hx)
    have hinner0 : ∫⁻ t in Icc (0 : ℝ) 1,
        (⋂ j : ℕ, U j).indicator (fun _ => (1 : ℝ≥0∞)) (g.jumpSegment x t) ∂volume = 0 :=
      (mul_eq_zero.mp hx0).resolve_left hpos_x
    have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
      unfold TearGeometry.jumpSegment
      simp only [hx, ↓reduceDIte]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hI_meas : MeasurableSet (⋂ j : ℕ, U j) :=
      MeasurableSet.iInter fun j => (hU_open j).measurableSet
    have hae_t := (lintegral_eq_zero_iff
      ((measurable_const.indicator hI_meas).comp hseg_c.measurable)).mp hinner0
    filter_upwards [hae_t] with t ht hmem
    have hmemI : g.jumpSegment x t ∈ ⋂ j : ℕ, U j := Set.mem_iInter.mpr fun j => hER_U j hmem
    simp only [Function.comp_apply, Pi.zero_apply] at ht
    rw [Set.indicator_of_mem hmemI] at ht
    exact one_ne_zero ht

/-- Continuity of `∇φ` on the open bulk `interior S.Ω \ tear`. -/
private lemma continuousOn_gradient_bulk {d k : ℕ}
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    let g := hStruct.toTearGeometry
    ContinuousOn (gradient φ) (interior S.Ω \ tear g.Ω g.G g.Y) := by
  intro g
  have hbulk_union : interior S.Ω \ tear g.Ω g.G g.Y = ⋃ l, componentRegion g.G g.Y l := by
    ext x
    simp only [tear, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun ⟨l, hl⟩ => ⟨hStruct.componentRegion_subset_interior l hl,
      fun _ => ⟨l, hl⟩⟩⟩
  intro x hx
  rw [hbulk_union] at hx
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
  have h1 := (hStruct.contDiffOn_componentRegion l).continuousOn_fderivWithin
    (hStruct.isOpen_componentRegion l).uniqueDiffOn le_rfl
  have h2 : ContinuousOn (fderiv ℝ φ) (componentRegion g.G g.Y l) :=
    h1.congr fun y hy => (fderivWithin_of_isOpen (hStruct.isOpen_componentRegion l) hy).symm
  have hdual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous
  exact ((hdual.comp_continuousOn h2).continuousAt
    ((hStruct.isOpen_componentRegion l).mem_nhds hl)).continuousWithinAt

/-- Bulk integrability for any measurable bounded target vector field `a : ℝ^d → ℝ^d`. -/
private lemma integrableOn_bulk_of_bounded {d k : ℕ}
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_meas : Measurable a) {C : ℝ} (ha_bdd : ∀ p, ‖a p‖ ≤ C) :
    let g := hStruct.toTearGeometry
    IntegrableOn
      (fun x => S.ρ x *
        ⟪a (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫)
      (interior S.Ω \ tear g.Ω g.G g.Y) volume := by
  intro g
  have hfin : volume (interior S.Ω \ tear g.Ω g.G g.Y) < ⊤ :=
    (measure_mono (Set.sdiff_subset.trans interior_subset)).trans_lt S.isCompact_Ω.measure_lt_top
  have hgrad_m : AEMeasurable (gradient φ) (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
    ((continuousOn_gradient_bulk S hStruct).aestronglyMeasurable
      hStruct.isOpen_bulk.measurableSet).aemeasurable
  have haφ_m : AEStronglyMeasurable (fun x => a (gradient φ x))
      (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
    (ha_meas.comp_aemeasurable hgrad_m).aestronglyMeasurable
  have hρ_m : AEStronglyMeasurable S.ρ (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
    (S.continuousOn_ρ.mono (Set.sdiff_subset.trans interior_subset)).aestronglyMeasurable
      hStruct.isOpen_bulk.measurableSet
  have hquad_m : AEStronglyMeasurable
      (fun x => ⟪a (gradient φ x),
        Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫)
      (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) := by
    have heq : (fun x => ⟪a (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫) =
        fun x => ∑ i : Fin d, ∑ j : Fin d,
          (a (gradient φ x)).ofLp i * hessianMatrix φ x i j * (a (gradient φ x)).ofLp j := by
      ext x
      rw [← frobInner_outerProd_eq_inner]
      simp only [frobInner, outerProd, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    have hi := (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable haφ_m
    have hj := (PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable haφ_m
    have hij := measurable_fderivMatrix_entry' (gradient φ) i j
    exact (hi.mul hij.aestronglyMeasurable).mul hj
  have hLam_nn : 0 ≤ Lam := (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le
  refine (integrableOn_const hfin.ne (C := S.rhoMax * Lam * C ^ 2)).mono' (hρ_m.mul hquad_m) ?_
  filter_upwards [hStruct.hessian_bounds_ae,
    ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
  have hH_psd : (hessianMatrix φ x).PosSemidef := by
    have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
    simpa using h1.add (Matrix.le_iff.mp hx.2.1)
  have hquad := inner_posSemidef_le_smul hH_psd hx.2.2 (a (gradient φ x))
  have hnn : 0 ≤ S.ρ x * ⟪a (gradient φ x),
      Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫ :=
    mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le hquad.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc
    S.ρ x * ⟪a (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (a (gradient φ x))⟫
        ≤ S.rhoMax * (Lam * ‖a (gradient φ x)‖ ^ 2) :=
          mul_le_mul (S.le_rhoMax (interior_subset hx_mem.1)) hquad.2 hquad.1 S.rhoMax_pos.le
    _ ≤ S.rhoMax * (Lam * C ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha_bdd _) 2) hLam_nn)
            S.rhoMax_pos.le
    _ = S.rhoMax * Lam * C ^ 2 := by ring

/-- Surface integrability for any measurable bounded target vector field `a : ℝ^d → ℝ^d`. -/
private lemma integrableOn_surface_of_bounded {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_meas : Measurable a) {C : ℝ} (hC : 0 ≤ C) (ha_bdd : ∀ p, ‖a p‖ ≤ C) :
    let g := hStruct.toTearGeometry
    IntegrableOn
      (fun x => ∫ t in Icc (0 : ℝ) 1,
        S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
      (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  intro g
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  refine ⟨aestronglyMeasurable_surfaceIntegrand hd S hStruct a ha_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have hdom_lt := lintegral_norm_jumpGradPhi_lt_top hd S hY hν hφ hStruct
    have hle : ∫⁻ x in tear g.Ω g.G g.Y,
          ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (S.rhoMax * C ^ 2) *
          ∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal ‖g.jumpGradPhi x‖
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem htear_meas] with x hx
      rw [← ENNReal.ofReal_mul (mul_nonneg S.rhoMax_pos.le (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hJ0_n : ‖g.tearNormal x‖ ≤ 1 := by
        by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
        · rw [g.norm_tearNormal hreg]
        · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
      have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
        unfold TearGeometry.jumpSegment
        split_ifs
        · exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        · exact continuous_const
      have hmeas_t : Measurable (fun t : ℝ =>
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) :=
        measurable_const.mul
          ((continuous_inner.measurable.comp
            ((ha_meas.comp hseg_c.measurable).prodMk measurable_const)).pow_const 2)
      have hint_t : IntegrableOn (fun t : ℝ =>
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2)
          (Icc (0 : ℝ) 1) volume := by
        refine (integrableOn_const isCompact_Icc.measure_lt_top.ne
          (C := S.rhoMax * C ^ 2 * ‖g.jumpGradPhi x‖)).mono' hmeas_t.aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have hcs : ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]
          have h1 : |⟪a (g.jumpSegment x t), g.tearNormal x⟫| ≤ C :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul (ha_bdd _) hJ0_n (norm_nonneg _) hC).trans_eq (mul_one _))
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hnn : 0 ≤ S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 :=
          mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
            (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hρcs : S.ρ x * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤ S.rhoMax * C ^ 2 :=
          mul_le_mul (S.le_rhoMax (interior_subset hx.1)) hcs (sq_nonneg _) S.rhoMax_pos.le
        nlinarith [norm_nonneg (g.jumpGradPhi x)]
      calc
        ∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume
            ≤ ∫ _t in Icc (0 : ℝ) 1, S.rhoMax * C ^ 2 * ‖g.jumpGradPhi x‖ ∂volume := by
              refine setIntegral_mono_on hint_t (integrableOn_const isCompact_Icc.measure_lt_top.ne)
                measurableSet_Icc fun t _ => ?_
              have hcs : ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤ C ^ 2 := by
                rw [← sq_abs]
                have h1 : |⟪a (g.jumpSegment x t), g.tearNormal x⟫| ≤ C :=
                  (abs_real_inner_le_norm _ _).trans
                    ((mul_le_mul (ha_bdd _) hJ0_n (norm_nonneg _) hC).trans_eq (mul_one _))
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have hρcs : S.ρ x * ⟪a (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ≤ S.rhoMax * C ^ 2 :=
                mul_le_mul (S.le_rhoMax (interior_subset hx.1)) hcs (sq_nonneg _) S.rhoMax_pos.le
              nlinarith [norm_nonneg (g.jumpGradPhi x)]
        _ = S.rhoMax * C ^ 2 * ‖g.jumpGradPhi x‖ := by simp
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdom_lt)
  · filter_upwards [ae_restrict_mem htear_meas] with x hx
    exact setIntegral_nonneg measurableSet_Icc fun _ _ =>
      mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
        (sq_nonneg _)

/-- A sequence converging at geometric rate `(1/2)^n` in `L²(μ)` converges pointwise `μ`-a.e. -/
private lemma ae_tendsto_of_L2_fast {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f_n : ℕ → α → E} {f : α → E} (hf_n : ∀ n, Measurable (f_n n)) (hf : Measurable f)
    (hmem_n : ∀ n, MemLp (f_n n) 2 μ) (hmem : MemLp f 2 μ)
    (hfast : ∀ n, ∫ p, ‖f_n n p - f p‖ ^ 2 ∂μ < (1 / 2 : ℝ) ^ n) :
    ∀ᵐ p ∂μ, Tendsto (fun n => f_n n p) atTop (𝓝 (f p)) := by
  let g : ℕ → α → ℝ≥0∞ := fun n p => ENNReal.ofReal (‖f_n n p - f p‖ ^ 2)
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp ((((hf_n n).sub hf).norm).pow_const 2)
  have htsum_lt : ∫⁻ p, ∑' n : ℕ, g n p ∂μ < ⊤ := by
    rw [lintegral_tsum fun n => (hg_meas n).aemeasurable]
    have hterm : ∀ n : ℕ, ∫⁻ p, g n p ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
      have hint_diff : Integrable (fun p => ‖f_n n p - f p‖ ^ 2) μ :=
        ((hmem_n n).sub hmem).norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hfast n).le
    calc
      ∑' n : ℕ, ∫⁻ p, g n p ∂μ
          ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hterm
      _ = ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
            congr 1; ext n
            rw [ENNReal.ofReal_pow (by norm_num)]
            congr 1
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      _ = (1 - (1 / 2 : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric (1 / 2 : ℝ≥0∞)
      _ < ⊤ := ENNReal.inv_lt_top.mpr (by norm_num)
  have hmeas_sum : Measurable (fun p => ∑' n : ℕ, g n p) := by
    have heq : (fun p => ∑' n : ℕ, g n p) = fun p => ⨆ N : ℕ, ∑ n ∈ Finset.range N, g n p :=
      funext fun p => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hg_meas n
  filter_upwards [ae_lt_top' hmeas_sum.aemeasurable htsum_lt.ne] with p hp
  have h0 : Tendsto (fun n => g n p) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne
  have h0_real : Tendsto (fun n => ‖f_n n p - f p‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    rw [ENNReal.toReal_zero] at h1
    exact h1.congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
  have hnorm : Tendsto (fun n => ‖f_n n p - f p‖) atTop (𝓝 0) := by
    have h1 := h0_real.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun n => Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Convergence of real sequences from two-sided Young inequalities with error `d j → 0`. -/
private lemma tendsto_of_young_quadratic {u : ℕ → ℝ} {L : ℝ} {d : ℕ → ℝ}
    (hL : 0 ≤ L) (hd_nn : ∀ j, 0 ≤ d j) (hd_zero : Tendsto d atTop (𝓝 0))
    (hup : ∀ δ > 0, ∀ j, u j ≤ (1 + δ) * L + (1 + δ⁻¹) * d j)
    (hlow : ∀ δ > 0, ∀ j, L ≤ (1 + δ) * u j + (1 + δ⁻¹) * d j) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_mul : δ * L ≤ ε / 2 := by
    have h1 : δ * (L + 1) ≤ ε / 2 := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * (L + 1))))
        (show 0 ≤ L + 1 by linarith)
      have hne : L + 1 ≠ 0 := by linarith
      refine h2.trans_eq ?_
      field_simp [hne]
    nlinarith
  have hrem_lim : Tendsto (fun j => (1 + δ⁻¹) * d j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1 + δ⁻¹)).mul hd_zero
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hrem_lim (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj => ?_⟩
  have hrem : (1 + δ⁻¹) * d j < ε / 2 := by
    have h1 := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hd_nn j))] at h1
    exact h1
  have hu := hup δ hδ_pos j
  have hl := hlow δ hδ_pos j
  have hlow' : L - u j ≤ δ * L + (1 + δ⁻¹) * d j := by
    have h1 : (1 + δ) * (L - u j) ≤ δ * L + (1 + δ⁻¹) * d j := by linarith
    have hnn : 0 ≤ δ * L + (1 + δ⁻¹) * d j :=
      add_nonneg (mul_nonneg hδ_pos.le hL) (mul_nonneg (by positivity) (hd_nn j))
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Pointwise Young inequality for a positive semidefinite quadratic form `⟪u, M u⟫`. -/
private lemma young_posSemidef_inner {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ⟪u, Matrix.toEuclideanLin M u⟫ ≤
      (1 + δ) * ⟪v, Matrix.toEuclideanLin M v⟫ +
      (1 + δ⁻¹) * ⟪u - v, Matrix.toEuclideanLin M (u - v)⟫ := by
  set w := u - v
  have hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM.isHermitian
  have hnn : 0 ≤ ⟪Real.sqrt δ • v - (Real.sqrt δ)⁻¹ • w,
      Matrix.toEuclideanLin M (Real.sqrt δ • v - (Real.sqrt δ)⁻¹ • w)⟫ := by
    rw [← frobInner_outerProd_eq_inner]
    exact frobInner_outerProd_nonneg_of_posSemidef hM _
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  have hinv : (Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹ = δ⁻¹ := by rw [← mul_inv, hsq]
  have hcan : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
  have hcomm : ⟪w, Matrix.toEuclideanLin M v⟫ = ⟪v, Matrix.toEuclideanLin M w⟫ := by
    rw [real_inner_comm, ← hsym]
  have hexp1 : ⟪Real.sqrt δ • v - (Real.sqrt δ)⁻¹ • w,
      Matrix.toEuclideanLin M (Real.sqrt δ • v - (Real.sqrt δ)⁻¹ • w)⟫ =
      δ * ⟪v, Matrix.toEuclideanLin M v⟫ -
      2 * ⟪v, Matrix.toEuclideanLin M w⟫ +
      δ⁻¹ * ⟪w, Matrix.toEuclideanLin M w⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hcomm]
    calc
      Real.sqrt δ * (Real.sqrt δ * ⟪v, Matrix.toEuclideanLin M v⟫) -
          Real.sqrt δ * ((Real.sqrt δ)⁻¹ * ⟪v, Matrix.toEuclideanLin M w⟫) -
          ((Real.sqrt δ)⁻¹ * (Real.sqrt δ * ⟪v, Matrix.toEuclideanLin M w⟫) -
            (Real.sqrt δ)⁻¹ * ((Real.sqrt δ)⁻¹ * ⟪w, Matrix.toEuclideanLin M w⟫))
          = (Real.sqrt δ * Real.sqrt δ) * ⟪v, Matrix.toEuclideanLin M v⟫ -
            2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ⟪v, Matrix.toEuclideanLin M w⟫ +
            ((Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹) *
              ⟪w, Matrix.toEuclideanLin M w⟫ := by ring
      _ = _ := by rw [hsq, hcan, hinv]; ring
  have hexp2 : ⟪u, Matrix.toEuclideanLin M u⟫ =
      ⟪v, Matrix.toEuclideanLin M v⟫ + 2 * ⟪v, Matrix.toEuclideanLin M w⟫ +
      ⟪w, Matrix.toEuclideanLin M w⟫ := by
    have hu : u = v + w := (add_sub_cancel v u).symm
    conv_lhs => rw [hu]
    simp only [map_add, inner_add_left, inner_add_right, hcomm]
    ring
  linarith

/-- Pointwise Young inequality for real squares: `u^2 ≤ (1 + δ) v^2 + (1 + δ⁻¹) (u - v)^2`. -/
private lemma young_sq {u v δ : ℝ} (hδ : 0 < δ) :
    u ^ 2 ≤ (1 + δ) * v ^ 2 + (1 + δ⁻¹) * (u - v) ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt δ * v - (Real.sqrt δ)⁻¹ * (u - v)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  have h2 : (Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹ = δ⁻¹ := by rw [← mul_inv, h1]
  have h3 : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
  have hexp : (Real.sqrt δ * v - (Real.sqrt δ)⁻¹ * (u - v)) ^ 2 =
      δ * v ^ 2 - 2 * v * (u - v) + δ⁻¹ * (u - v) ^ 2 := by
    calc
      (Real.sqrt δ * v - (Real.sqrt δ)⁻¹ * (u - v)) ^ 2
          = (Real.sqrt δ * Real.sqrt δ) * v ^ 2 -
            2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * v * (u - v) +
            ((Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹) * (u - v) ^ 2 := by ring
      _ = _ := by rw [h1, h2, h3]; ring
  nlinarith

private noncomputable def bulkEnergy {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let g := hStruct.toTearGeometry
  ∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
    S.ρ x * ⟪b (gradient φ x), Matrix.toEuclideanLin (hessianMatrix φ x) (b (gradient φ x))⟫
    ∂volume

private noncomputable def surfEnergy {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let g := hStruct.toTearGeometry
  ∫ x in tear g.Ω g.G g.Y,
    ∫ t in Icc (0 : ℝ) 1,
      S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume
    ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))

private lemma bulkEnergy_nonneg {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ bulkEnergy S hStruct b := by
  unfold bulkEnergy
  refine integral_nonneg_of_ae ?_
  filter_upwards [hStruct.hessian_bounds_ae,
    ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
  have hH_psd : (hessianMatrix φ x).PosSemidef := by
    have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
    simpa using h1.add (Matrix.le_iff.mp hx.2.1)
  exact mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le
    (frobInner_outerProd_eq_inner _ _ ▸ frobInner_outerProd_nonneg_of_posSemidef hH_psd _)

private lemma surfEnergy_nonneg {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ surfEnergy S hStruct b := by
  unfold surfEnergy
  have htear_meas : MeasurableSet (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
      hStruct.toTearGeometry.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  exact setIntegral_nonneg htear_meas fun x hx =>
    setIntegral_nonneg measurableSet_Icc fun _ _ =>
      mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _)) (sq_nonneg _)

private lemma bulkEnergy_young {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {C₁ C₂ : ℝ}
    (hm₁ : Measurable b₁) (hm₂ : Measurable b₂)
    (hb₁ : ∀ p, ‖b₁ p‖ ≤ C₁) (hb₂ : ∀ p, ‖b₂ p‖ ≤ C₂) {δ : ℝ} (hδ : 0 < δ) :
    bulkEnergy S hStruct b₁ ≤
      (1 + δ) * bulkEnergy S hStruct b₂ +
      (1 + δ⁻¹) * bulkEnergy S hStruct (fun p => b₁ p - b₂ p) := by
  have hi₁ := integrableOn_bulk_of_bounded S hStruct hm₁ hb₁
  have hi₂ := integrableOn_bulk_of_bounded S hStruct hm₂ hb₂
  have hid := integrableOn_bulk_of_bounded S hStruct (a := fun p => b₁ p - b₂ p) (hm₁.sub hm₂)
    (fun p => (norm_sub_le _ _).trans (add_le_add (hb₁ p) (hb₂ p)))
  unfold bulkEnergy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi₂.const_mul _) (hid.const_mul _)]
  refine integral_mono_ae hi₁ ((hi₂.const_mul _).add (hid.const_mul _)) ?_
  filter_upwards [hStruct.hessian_bounds_ae,
    ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
  have hH_psd : (hessianMatrix φ x).PosSemidef := by
    have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
    simpa using h1.add (Matrix.le_iff.mp hx.2.1)
  have hmul := mul_le_mul_of_nonneg_left
    (young_posSemidef_inner hH_psd (b₁ (gradient φ x)) (b₂ (gradient φ x)) hδ)
    (S.pos_ρ x (interior_subset hx_mem.1)).le
  linarith

private lemma surfEnergy_young {d k : ℕ} (hd : 2 ≤ d) (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {C₁ C₂ : ℝ}
    (hm₁ : Measurable b₁) (hm₂ : Measurable b₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb₁ : ∀ p, ‖b₁ p‖ ≤ C₁) (hb₂ : ∀ p, ‖b₂ p‖ ≤ C₂) {δ : ℝ} (hδ : 0 < δ) :
    surfEnergy S hStruct b₁ ≤
      (1 + δ) * surfEnergy S hStruct b₂ +
      (1 + δ⁻¹) * surfEnergy S hStruct (fun p => b₁ p - b₂ p) := by
  set g := hStruct.toTearGeometry
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hi₁ := integrableOn_surface_of_bounded hd S hY hν hφ hStruct hm₁ hC₁ hb₁
  have hi₂ := integrableOn_surface_of_bounded hd S hY hν hφ hStruct hm₂ hC₂ hb₂
  have hid := integrableOn_surface_of_bounded hd S hY hν hφ hStruct (a := fun p => b₁ p - b₂ p)
    (hm₁.sub hm₂) (add_nonneg hC₁ hC₂)
    (fun p => (norm_sub_le _ _).trans (add_le_add (hb₁ p) (hb₂ p)))
  unfold surfEnergy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi₂.const_mul _) (hid.const_mul _)]
  refine integral_mono_ae hi₁ ((hi₂.const_mul _).add (hid.const_mul _)) ?_
  filter_upwards [ae_restrict_mem htear_meas] with x hx
  have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
    unfold TearGeometry.jumpSegment
    split_ifs
    · exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    · exact continuous_const
  have hJ0_n : ‖g.tearNormal x‖ ≤ 1 := by
    by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
    · rw [g.norm_tearNormal hreg]
    · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
  have hint_t : ∀ {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Cb : ℝ},
      Measurable b → 0 ≤ Cb → (∀ p, ‖b p‖ ≤ Cb) →
      IntegrableOn (fun t : ℝ => S.ρ x * ‖g.jumpGradPhi x‖ *
        ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) (Icc (0 : ℝ) 1) volume := by
    intro b Cb hbm hCb hbb
    have hm : Measurable (fun t : ℝ => S.ρ x * ‖g.jumpGradPhi x‖ *
        ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) :=
      measurable_const.mul ((continuous_inner.measurable.comp
        ((hbm.comp hseg_c.measurable).prodMk measurable_const)).pow_const 2)
    refine (integrableOn_const isCompact_Icc.measure_lt_top.ne
      (C := S.ρ x * ‖g.jumpGradPhi x‖ * Cb ^ 2)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have hnn : 0 ≤ S.ρ x * ‖g.jumpGradPhi x‖ :=
      mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hbb _) hJ0_n (norm_nonneg _) hCb).trans_eq (mul_one _))) 2
  have ht₁ := hint_t hm₁ hC₁ hb₁
  have ht₂ := hint_t hm₂ hC₂ hb₂
  have htd := hint_t (b := fun p => b₁ p - b₂ p) (hm₁.sub hm₂) (add_nonneg hC₁ hC₂)
    (fun p => (norm_sub_le _ _).trans (add_le_add (hb₁ p) (hb₂ p)))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (ht₂.const_mul _) (htd.const_mul _)]
  refine setIntegral_mono_on ht₁ ((ht₂.const_mul _).add (htd.const_mul _))
    measurableSet_Icc fun t _ => ?_
  have hy := young_sq (u := ⟪b₁ (g.jumpSegment x t), g.tearNormal x⟫)
    (v := ⟪b₂ (g.jumpSegment x t), g.tearNormal x⟫) hδ
  have hsub : ⟪b₁ (g.jumpSegment x t), g.tearNormal x⟫ - ⟪b₂ (g.jumpSegment x t), g.tearNormal x⟫ =
      ⟪b₁ (g.jumpSegment x t) - b₂ (g.jumpSegment x t), g.tearNormal x⟫ :=
    (inner_sub_left (𝕜 := ℝ) (b₁ (g.jumpSegment x t)) (b₂ (g.jumpSegment x t))
      (g.tearNormal x)).symm
  rw [hsub] at hy
  have hmul := mul_le_mul_of_nonneg_left hy
    (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg (g.jumpGradPhi x)))
  linarith

private lemma bulkEnergy_diff_fatou {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {b_m : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hbm_meas : ∀ m, Measurable (b_m m)) (hbm_bdd : ∀ m, ∃ C ≥ 0, ∀ p, ‖b_m m p‖ ≤ C)
    (hb_meas : Measurable b) {Cb : ℝ} (hb_bdd : ∀ p, ‖b p‖ ≤ Cb)
    (hpush : ∀ᵐ x ∂volume.restrict
      (interior S.Ω \ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
        hStruct.toTearGeometry.Y),
      Tendsto (fun m => b_m m (gradient φ x)) atTop (𝓝 (b (gradient φ x))))
    {M : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hM_lim : Tendsto M atTop (𝓝 L))
    (hM_le : ∀ m, bulkEnergy S hStruct (b_m m) ≤ M m) :
    bulkEnergy S hStruct b ≤ L := by
  set g := hStruct.toTearGeometry
  have hnn_pt : ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y),
      0 ≤ S.ρ x * ⟪f (gradient φ x),
        Matrix.toEuclideanLin (hessianMatrix φ x) (f (gradient φ x))⟫ := fun f => by
    filter_upwards [hStruct.hessian_bounds_ae,
      ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
    have hH_psd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      simpa using h1.add (Matrix.le_iff.mp hx.2.1)
    exact mul_nonneg (S.pos_ρ x (interior_subset hx_mem.1)).le
      (frobInner_outerProd_eq_inner _ _ ▸ frobInner_outerProd_nonneg_of_posSemidef hH_psd _)
  have hfatou : ENNReal.ofReal (bulkEnergy S hStruct b) ≤ ENNReal.ofReal L := by
    unfold bulkEnergy
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_bulk_of_bounded S hStruct hb_meas hb_bdd) (hnn_pt b)]
    have hae_lim : ∀ᵐ x ∂volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y),
        ENNReal.ofReal (S.ρ x * ⟪b (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (b (gradient φ x))⟫) =
        liminf (fun m => ENNReal.ofReal (S.ρ x * ⟪b_m m (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (b_m m (gradient φ x))⟫)) atTop := by
      filter_upwards [hpush] with x hx
      have hlin : Continuous (Matrix.toEuclideanLin (hessianMatrix φ x)) :=
        LinearMap.continuous_of_finiteDimensional _
      have hq : Tendsto (fun m => S.ρ x * ⟪b_m m (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (b_m m (gradient φ x))⟫) atTop
          (𝓝 (S.ρ x * ⟪b (gradient φ x),
            Matrix.toEuclideanLin (hessianMatrix φ x) (b (gradient φ x))⟫)) :=
        (tendsto_const_nhds (x := S.ρ x)).mul
          (Filter.Tendsto.inner (𝕜 := ℝ) hx ((hlin.tendsto _).comp hx))
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hq).liminf_eq.symm
    rw [lintegral_congr_ae hae_lim]
    have hmeas_m : ∀ m : ℕ, AEMeasurable (fun x => ENNReal.ofReal (S.ρ x *
        ⟪b_m m (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (b_m m (gradient φ x))⟫))
        (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) := fun m => by
      obtain ⟨_, _, hbd⟩ := hbm_bdd m
      exact (integrableOn_bulk_of_bounded S hStruct (hbm_meas m)
        hbd).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    refine (lintegral_liminf_le' hmeas_m).trans ?_
    have hle_m : ∀ m : ℕ,
        (∫⁻ x in interior S.Ω \ tear g.Ω g.G g.Y, ENNReal.ofReal (S.ρ x *
          ⟪b_m m (gradient φ x),
            Matrix.toEuclideanLin (hessianMatrix φ x) (b_m m (gradient φ x))⟫) ∂volume) ≤
        ENNReal.ofReal (M m) := fun m => by
      obtain ⟨_, _, hbd⟩ := hbm_bdd m
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_bulk_of_bounded S hStruct (hbm_meas m) hbd) (hnn_pt (b_m m))]
      exact ENNReal.ofReal_le_ofReal (hM_le m)
    calc
      _ ≤ liminf (fun m => ENNReal.ofReal (M m)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hle_m)
              (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal L := ((ENNReal.continuous_ofReal.tendsto _).comp hM_lim).liminf_eq
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [ENNReal.toReal_ofReal (bulkEnergy_nonneg S hStruct b), ENNReal.toReal_ofReal hL] at htr

private lemma surfEnergy_diff_fatou {d k : ℕ} (hd : 2 ≤ d) (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {b_m : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hbm_meas : ∀ m, Measurable (b_m m)) (hbm_bdd : ∀ m, ∃ C ≥ 0, ∀ p, ‖b_m m p‖ ≤ C)
    (hb_meas : Measurable b) {Cb : ℝ} (hCb : 0 ≤ Cb) (hb_bdd : ∀ p, ‖b p‖ ≤ Cb)
    (hpush : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y)),
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        Tendsto (fun m => b_m m (hStruct.toTearGeometry.jumpSegment x t)) atTop
          (𝓝 (b (hStruct.toTearGeometry.jumpSegment x t))))
    {M : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hM_lim : Tendsto M atTop (𝓝 L))
    (hM_le : ∀ m, surfEnergy S hStruct (b_m m) ≤ M m) :
    surfEnergy S hStruct b ≤ L := by
  set g := hStruct.toTearGeometry
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hnn_pt : ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)),
      0 ≤ ∫ t in Icc (0 : ℝ) 1,
        S.ρ x * ‖g.jumpGradPhi x‖ * ⟪f (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume :=
    fun _ => (ae_restrict_mem htear_meas).mono fun x hx =>
      setIntegral_nonneg measurableSet_Icc fun _ _ =>
        mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _)) (sq_nonneg _)
  have hfatou : ENNReal.ofReal (surfEnergy S hStruct b) ≤ ENNReal.ofReal L := by
    unfold surfEnergy
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_surface_of_bounded hd S hY hν hφ hStruct hb_meas hCb hb_bdd) (hnn_pt b)]
    have hinner : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y)),
        ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume) ≤
        liminf (fun m => ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume))
          atTop := by
      filter_upwards [ae_restrict_mem htear_meas, hpush] with x hx hxt
      have hseg_c : Continuous (fun t : ℝ => g.jumpSegment x t) := by
        unfold TearGeometry.jumpSegment
        split_ifs
        · exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        · exact continuous_const
      have hJ0_n : ‖g.tearNormal x‖ ≤ 1 := by
        by_cases hreg : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y
        · rw [g.norm_tearNormal hreg]
        · simp [TearGeometry.tearNormal, TearGeometry.jumpGradPhi, hreg]
      have hint_t : ∀ {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Cf : ℝ},
          Measurable f → 0 ≤ Cf → (∀ p, ‖f p‖ ≤ Cf) →
          IntegrableOn (fun t : ℝ => S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪f (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) (Icc (0 : ℝ) 1) volume := by
        intro f Cf hfm hCf hfb
        have hm : Measurable (fun t : ℝ => S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪f (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) :=
          measurable_const.mul ((continuous_inner.measurable.comp
            ((hfm.comp hseg_c.measurable).prodMk measurable_const)).pow_const 2)
        refine (integrableOn_const isCompact_Icc.measure_lt_top.ne
          (C := S.ρ x * ‖g.jumpGradPhi x‖ * Cf ^ 2)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have hnn : 0 ≤ S.ρ x * ‖g.jumpGradPhi x‖ :=
          mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hfb _) hJ0_n (norm_nonneg _) hCf).trans_eq (mul_one _))) 2
      rw [ofReal_integral_eq_lintegral_ofReal (hint_t hb_meas hCb hb_bdd) (ae_of_all _ fun _ =>
        mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
          (sq_nonneg _))]
      have hae_t : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) =
          liminf (fun m => ENNReal.ofReal (S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2)) atTop := by
        filter_upwards [hxt] with t ht
        have hq : Tendsto (fun m => S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2) atTop
            (𝓝 (S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b (g.jumpSegment x t), g.tearNormal x⟫ ^ 2)) :=
          (tendsto_const_nhds (x := S.ρ x * ‖g.jumpGradPhi x‖)).mul
            ((Filter.Tendsto.inner (𝕜 := ℝ) ht (tendsto_const_nhds (x := g.tearNormal x))).pow 2)
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hq).liminf_eq.symm
      rw [lintegral_congr_ae hae_t]
      refine (lintegral_liminf_le' fun m => (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((continuous_inner.measurable.comp
          (((hbm_meas m).comp hseg_c.measurable).prodMk measurable_const)).pow_const
          2))).aemeasurable).trans ?_
      refine le_of_eq (Filter.liminf_congr (Eventually.of_forall fun m => ?_))
      obtain ⟨Cm, hCm, hbd⟩ := hbm_bdd m
      rw [ofReal_integral_eq_lintegral_ofReal (hint_t (hbm_meas m) hCm hbd) (ae_of_all _ fun _ =>
        mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
          (sq_nonneg _))]
      rfl
    have hmeas_outer : ∀ m : ℕ, AEMeasurable (fun x => ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
        S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume))
        ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y)) :=
      fun m => (aestronglyMeasurable_surfaceIntegrand hd S hStruct _
        (hbm_meas m)).aemeasurable.ennreal_ofReal
    have hle_m : ∀ m : ℕ,
        (∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
          S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
          ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (M m) := fun m => by
      obtain ⟨Cm, hCm, hbd⟩ := hbm_bdd m
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_surface_of_bounded hd S hY hν hφ hStruct (hbm_meas m) hCm hbd)
        (hnn_pt (b_m m))]
      exact ENNReal.ofReal_le_ofReal (hM_le m)
    calc
      _ ≤ ∫⁻ x in tear g.Ω g.G g.Y,
            liminf (fun m => ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
              S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2
              ∂volume)) atTop
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := lintegral_mono_ae hinner
      _ ≤ liminf (fun m => ∫⁻ x in tear g.Ω g.G g.Y, ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ * ⟪b_m m (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
            ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) atTop :=
            lintegral_liminf_le' hmeas_outer
      _ ≤ liminf (fun m => ENNReal.ofReal (M m)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hle_m)
              (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal L := ((ENNReal.continuous_ofReal.tendsto _).comp hM_lim).liminf_eq
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rwa [ENNReal.toReal_ofReal (surfEnergy_nonneg S hStruct b), ENNReal.toReal_ofReal hL] at htr

/-- `L²(ℝ^d)` continuity of the bulk + surface energy functional along a subsequence: if continuous
compactly supported fields `a_n` converge in `L²(ℝ^d)` to a bounded measurable field `a` with
`MemLp a 2 volume`, then along a strictly increasing subsequence `idx_k`,
`bulkEnergy(a_{idx_k}) + surfEnergy(a_{idx_k}) → bulkEnergy(a) + surfEnergy(a)`. -/
private lemma tendsto_bulk_add_surface_of_L2_tendsto {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {a_n : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (han_cont : ∀ n, Continuous (a_n n)) (han_supp : ∀ n, HasCompactSupport (a_n n))
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_meas : Measurable a) {Ca : ℝ} (hCa : 0 ≤ Ca) (ha_bdd : ∀ p, ‖a p‖ ≤ Ca)
    (ha_mem : MemLp a 2 volume)
    (hL2 : Tendsto (fun n => ∫ p, ‖a_n n p - a p‖ ^ 2 ∂volume) atTop (𝓝 0)) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧
      Tendsto (fun j => bulkEnergy S hStruct (a_n (idx j)) + surfEnergy S hStruct (a_n (idx j)))
        atTop (𝓝 (bulkEnergy S hStruct a + surfEnergy S hStruct a)) := by
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hJ.distHessian_lower
  have hLiftedPhiA : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      let G := gradient (legendreConj S.Ω φ)
      liftedHessianPairing R ψ =
        ∫ p : EuclideanSpace ℝ (Fin d),
          frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume :=
    fun ψ h1 h2 h3 => lem_lifted_hessian_phi_a S hJ.lam_pos hφ_sc hφ_cont ψ h1 h2 h3
  have hLiftedPhiB := fun ψ h1 h2 h3 =>
    lem_lifted_hessian_phi_b_of_struct hd S hY hν hφ hJ hStruct ψ h1 h2 h3
  -- Step 1: Fast subsequence `idx` with `∫ ‖a_n (idx j) - a‖² < (1/2)^j`.
  have hex_fast : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∫ p, ‖a_n n p - a p‖ ^ 2 ∂volume < (1 / 2 : ℝ) ^ j := fun j => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL2 ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  choose N_fast hN_fast using hex_fast
  let idx : ℕ → ℕ := Nat.rec (N_fast 0) fun j prev => max (prev + 1) (N_fast (j + 1))
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx j)) (le_max_left _ _)
  have hidx_lt : ∀ j, ∫ p, ‖a_n (idx j) p - a p‖ ^ 2 ∂volume < (1 / 2 : ℝ) ^ j := fun j => by
    cases j with
    | zero => exact hN_fast 0 (N_fast 0) le_rfl
    | succ k => exact hN_fast (k + 1) _ (le_max_right _ _)
  have han_bdd : ∀ n, ∃ C ≥ 0, ∀ p, ‖a_n n p‖ ≤ C := fun n => by
    obtain ⟨C, hC⟩ := (han_supp n).exists_bound_of_continuousOn (han_cont n).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    by_cases hp : p ∈ tsupport (a_n n)
    · exact (hC p hp).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact le_max_right _ _
  have han_mem : ∀ n, MemLp (a_n n) 2 volume := fun n => by
    obtain ⟨C, hC⟩ := (han_supp n).exists_bound_of_continuousOn (han_cont n).continuousOn
    have hdom : MemLp ((tsupport (a_n n)).indicator (fun _ => max C 0)) 2 volume :=
      memLp_indicator_const (2 : ℝ≥0∞) isClosed_closure.measurableSet.nullMeasurableSet
        (max C 0) (Or.inr ((han_supp n).measure_lt_top (μ := volume)).ne)
    refine hdom.mono' (han_cont n).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport (a_n n)
    · rw [Set.indicator_of_mem hp]; exact (hC p hp).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp, norm_zero]
  -- Step 2: Pointwise a.e. convergence and null-set pushforward.
  have hae_conv := ae_tendsto_of_L2_fast (fun j => (han_cont (idx j)).measurable) ha_meas
    (fun j => han_mem (idx j)) ha_mem hidx_lt
  set E : Set (EuclideanSpace ℝ (Fin d)) :=
    { p | ¬ Tendsto (fun j => a_n (idx j) p) atTop (𝓝 (a p)) }
  have hE_null : volume E = 0 := ae_iff.mp hae_conv
  obtain ⟨hpush_bulk, hpush_surf⟩ :=
    null_pushforward_of_volume_zero hd S hY hν hφ hJ hStruct hLiftedPhiA hLiftedPhiB hE_null
  -- Step 3: Cauchy difference bound and Fatou.
  set C_te : ℝ := S.rhoMax * lam⁻¹ ^ (d - 1)
  have hC_te_nn : 0 ≤ C_te :=
    mul_nonneg S.rhoMax_pos.le (pow_nonneg (inv_nonneg.mpr hJ.lam_pos.le) _)
  have hdiff_split : ∀ j m : ℕ,
      bulkEnergy S hStruct (fun p => a_n (idx j) p - a_n (idx m) p) +
        surfEnergy S hStruct (fun p => a_n (idx j) p - a_n (idx m) p) ≤
      C_te * (2 * ((1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ m)) := fun j m => by
    let d_jm := fun p => a_n (idx j) p - a_n (idx m) p
    have hd_cont : Continuous d_jm := (han_cont (idx j)).sub (han_cont (idx m))
    have hd_supp : HasCompactSupport d_jm := (han_supp (idx j)).sub (han_supp (idx m))
    have hd_mem : MemLp d_jm 2 volume := (han_mem (idx j)).sub (han_mem (idx m))
    have hsp := targetEnergy_eq_bulk_add_surface_of_continuous hd S hY hν hφ hJ hStruct
      hLiftedPhiA hLiftedPhiB d_jm hd_cont hd_supp
    have hte := (targetEnergy_bounds S hJ.lam_pos hφ_cont hφ_sc d_jm
      hd_cont.aestronglyMeasurable hd_mem).2.2
    have hL2_jm : ∫ p, ‖d_jm p‖ ^ 2 ∂volume ≤ 2 * ((1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ m) := by
      have hint_j : Integrable (fun p => ‖a_n (idx j) p - a p‖ ^ 2) volume :=
        ((han_mem (idx j)).sub ha_mem).norm.integrable_sq
      have hint_m : Integrable (fun p => ‖a_n (idx m) p - a p‖ ^ 2) volume :=
        ((han_mem (idx m)).sub ha_mem).norm.integrable_sq
      have hpt : ∀ p, ‖d_jm p‖ ^ 2 ≤
          2 * (‖a_n (idx j) p - a p‖ ^ 2 + ‖a_n (idx m) p - a p‖ ^ 2) := fun p => by
        have htri : ‖d_jm p‖ ≤ ‖a_n (idx j) p - a p‖ + ‖a_n (idx m) p - a p‖ := by
          have heq : d_jm p = (a_n (idx j) p - a p) - (a_n (idx m) p - a p) := by
            dsimp [d_jm]; abel
          rw [heq]; exact norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖a_n (idx j) p - a p‖ - ‖a_n (idx m) p - a p‖)]
      calc
        ∫ p, ‖d_jm p‖ ^ 2 ∂volume
            ≤ ∫ p, 2 * (‖a_n (idx j) p - a p‖ ^ 2 + ‖a_n (idx m) p - a p‖ ^ 2) ∂volume :=
              integral_mono hd_mem.norm.integrable_sq ((hint_j.add hint_m).const_mul 2) hpt
        _ = 2 * ((∫ p, ‖a_n (idx j) p - a p‖ ^ 2 ∂volume) +
              (∫ p, ‖a_n (idx m) p - a p‖ ^ 2 ∂volume)) := by
              rw [integral_const_mul, integral_add hint_j hint_m]
        _ ≤ 2 * ((1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ m) := by
              linarith [(hidx_lt j).le, (hidx_lt m).le]
    change bulkEnergy S hStruct d_jm + surfEnergy S hStruct d_jm ≤ _
    rw [show bulkEnergy S hStruct d_jm + surfEnergy S hStruct d_jm =
      targetEnergy S φ d_jm from hsp.2.2.symm]
    exact hte.trans (mul_le_mul_of_nonneg_left hL2_jm hC_te_nn)
  have hM_lim : ∀ j : ℕ, Tendsto
      (fun m : ℕ => C_te * (2 * ((1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ m)))
      atTop (𝓝 (C_te * (2 * (1 / 2 : ℝ) ^ j))) := fun j => by
    have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [add_zero] using (tendsto_const_nhds (x := C_te)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 / 2 : ℝ) ^ j)).add h0))
  have hBulk_diff_le : ∀ j, bulkEnergy S hStruct (fun p => a_n (idx j) p - a p) ≤
      C_te * (2 * (1 / 2 : ℝ) ^ j) := fun j => by
    obtain ⟨Cj, hCj, hbj⟩ := han_bdd (idx j)
    refine bulkEnergy_diff_fatou S hStruct
      (b_m := fun m p => a_n (idx j) p - a_n (idx m) p)
      (b := fun p => a_n (idx j) p - a p)
      (fun m => (han_cont (idx j)).measurable.sub (han_cont (idx m)).measurable)
      (fun m => by
        obtain ⟨Cm, hCm, hbm⟩ := han_bdd (idx m)
        exact ⟨Cj + Cm, add_nonneg hCj hCm,
          fun p => (norm_sub_le _ _).trans (add_le_add (hbj p) (hbm p))⟩)
      ((han_cont (idx j)).measurable.sub ha_meas)
      (fun p => (norm_sub_le _ _).trans (add_le_add (hbj p) (ha_bdd p)))
      (hpush_bulk.mono fun x hx => tendsto_const_nhds.sub (by simpa [E] using hx))
      (mul_nonneg hC_te_nn (by positivity)) (hM_lim j) fun m => by
        linarith [hdiff_split j m,
          surfEnergy_nonneg S hStruct (fun p => a_n (idx j) p - a_n (idx m) p)]
  have hSurf_diff_le : ∀ j, surfEnergy S hStruct (fun p => a_n (idx j) p - a p) ≤
      C_te * (2 * (1 / 2 : ℝ) ^ j) := fun j => by
    obtain ⟨Cj, hCj, hbj⟩ := han_bdd (idx j)
    refine surfEnergy_diff_fatou hd S hY hν hφ hStruct
      (b_m := fun m p => a_n (idx j) p - a_n (idx m) p)
      (b := fun p => a_n (idx j) p - a p)
      (fun m => (han_cont (idx j)).measurable.sub (han_cont (idx m)).measurable)
      (fun m => by
        obtain ⟨Cm, hCm, hbm⟩ := han_bdd (idx m)
        exact ⟨Cj + Cm, add_nonneg hCj hCm,
          fun p => (norm_sub_le _ _).trans (add_le_add (hbj p) (hbm p))⟩)
      ((han_cont (idx j)).measurable.sub ha_meas) (add_nonneg hCj hCa)
      (fun p => (norm_sub_le _ _).trans (add_le_add (hbj p) (ha_bdd p)))
      (hpush_surf.mono fun x hxt => hxt.mono fun t ht =>
        tendsto_const_nhds.sub (by simpa [E] using ht))
      (mul_nonneg hC_te_nn (by positivity)) (hM_lim j) fun m => by
        linarith [hdiff_split j m,
          bulkEnergy_nonneg S hStruct (fun p => a_n (idx j) p - a_n (idx m) p)]
  -- Step 4: Apply `tendsto_of_young_quadratic` to `bulkEnergy` and `surfEnergy`.
  refine ⟨idx, hidx_strict, ?_⟩
  have hgeom0 : Tendsto (fun j : ℕ => C_te * (2 * (1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := C_te)).mul ((tendsto_const_nhds (x := (2 : ℝ))).mul h0)
  have hBulk_diff0 : Tendsto (fun j => bulkEnergy S hStruct (fun p => a_n (idx j) p - a p))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => bulkEnergy_nonneg S hStruct _) hBulk_diff_le hgeom0
  have hSurf_diff0 : Tendsto (fun j => surfEnergy S hStruct (fun p => a_n (idx j) p - a p))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => surfEnergy_nonneg S hStruct _) hSurf_diff_le hgeom0
  have hBulk_lim : Tendsto (fun j => bulkEnergy S hStruct (a_n (idx j)))
      atTop (𝓝 (bulkEnergy S hStruct a)) := by
    refine tendsto_of_young_quadratic (bulkEnergy_nonneg S hStruct a)
      (fun _ => bulkEnergy_nonneg S hStruct _) hBulk_diff0 (fun δ hδ j => ?_) (fun δ hδ j => ?_)
    · obtain ⟨_, _, hbj⟩ := han_bdd (idx j)
      exact bulkEnergy_young S hStruct (han_cont (idx j)).measurable ha_meas hbj ha_bdd hδ
    · obtain ⟨_, _, hbj⟩ := han_bdd (idx j)
      have h1 := bulkEnergy_young S hStruct ha_meas (han_cont (idx j)).measurable ha_bdd hbj hδ
      have hneg : bulkEnergy S hStruct (fun p => a p - a_n (idx j) p) =
          bulkEnergy S hStruct (fun p => a_n (idx j) p - a p) := by
        unfold bulkEnergy
        refine setIntegral_congr_fun hStruct.isOpen_bulk.measurableSet fun x _ => ?_
        dsimp only
        have heq : a (gradient φ x) - a_n (idx j) (gradient φ x) =
            -(a_n (idx j) (gradient φ x) - a (gradient φ x)) := by abel
        rw [heq, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rwa [hneg] at h1
  have hSurf_lim : Tendsto (fun j => surfEnergy S hStruct (a_n (idx j)))
      atTop (𝓝 (surfEnergy S hStruct a)) := by
    refine tendsto_of_young_quadratic (surfEnergy_nonneg S hStruct a)
      (fun _ => surfEnergy_nonneg S hStruct _) hSurf_diff0 (fun δ hδ j => ?_) (fun δ hδ j => ?_)
    · obtain ⟨Cj, hCj, hbj⟩ := han_bdd (idx j)
      exact surfEnergy_young hd S hY hν hφ hStruct (han_cont (idx j)).measurable ha_meas
        hCj hCa hbj ha_bdd hδ
    · obtain ⟨Cj, hCj, hbj⟩ := han_bdd (idx j)
      have h1 := surfEnergy_young hd S hY hν hφ hStruct ha_meas (han_cont (idx j)).measurable
        hCa hCj ha_bdd hbj hδ
      have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
        isOpen_interior.measurableSet.diff
          (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
      have hneg : surfEnergy S hStruct (fun p => a p - a_n (idx j) p) =
          surfEnergy S hStruct (fun p => a_n (idx j) p - a p) := by
        unfold surfEnergy
        refine setIntegral_congr_fun htear_meas fun x _ =>
          setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        dsimp only
        have heq : a (g.jumpSegment x t) - a_n (idx j) (g.jumpSegment x t) =
            -(a_n (idx j) (g.jumpSegment x t) - a (g.jumpSegment x t)) := by abel
        rw [heq, inner_neg_left, neg_sq]
      rwa [hneg] at h1
  exact hBulk_lim.add hSurf_lim

end TargetEnergyTools

/-! ## Section 3: Target-Space Sampling Upper Bound (`lem_jump_recovery_a_of_struct`) -/

section JumpRecoveryA

/-- 1D FTC + Cauchy--Schwarz along `[a, b]`: `(ψ b - ψ a)^2 / ‖b - a‖` is bounded by the
1D Euclidean Hausdorff integral of `(∇ψ · n)^2` on `segment ℝ a b`. -/
private lemma sq_sub_div_norm_le_segment_integral {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b) :
    (ψ b - ψ a) ^ 2 / ‖b - a‖ ≤
      ∫ p in segment ℝ a b,
        ⟪gradient ψ p, ‖b - a‖⁻¹ • (b - a)⟫ ^ 2
        ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  set L : ℝ := ‖b - a‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  set n : EuclideanSpace ℝ (Fin d) := L⁻¹ • (b - a)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => a + t • n
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ n t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • n) ((1 : ℝ) • n) t := (hasDerivAt_id t).smul_const n
    rw [one_smul] at h1
    exact h1.const_add a
  have hgrad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_diff.continuous_fderiv (by simp))
  let f : ℝ → ℝ := fun t => ⟪gradient ψ (γ t), n⟫
  have hf_cont : Continuous f :=
    (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (ψ ∘ γ) (f t) t := fun t => by
    have hψ_at : HasGradientAt ψ (gradient ψ (γ t)) (γ t) :=
      (hψ_diff.differentiable (by simp) (γ t)).hasGradientAt
    exact hψ_at.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hftc : ∫ t in (0 : ℝ)..L, f t = ψ b - ψ a := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hcomp_deriv t) (hf_cont.intervalIntegrable 0 L)
    have hγ0 : γ 0 = a := by simp [γ]
    have hγL : γ L = b := by
      dsimp only [γ, n]
      rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul, add_sub_cancel]
    simpa only [Function.comp_apply, hγ0, hγL] using h
  -- Cauchy--Schwarz on `[0, L]`: `(∫_0^L f)^2 ≤ L * ∫_0^L f^2`.
  set I : ℝ := ∫ t in (0 : ℝ)..L, f t
  set c : ℝ := I / L
  have hcs_nn : 0 ≤ ∫ t in (0 : ℝ)..L, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hL_pos.le fun _ _ => sq_nonneg _
  have h1 : IntervalIntegrable (fun t => (f t) ^ 2) volume 0 L :=
    (hf_cont.pow 2).intervalIntegrable 0 L
  have h2 : IntervalIntegrable (fun t => 2 * c * f t) volume 0 L :=
    (continuous_const.mul hf_cont).intervalIntegrable 0 L
  have h3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have hexp : ∫ t in (0 : ℝ)..L, (f t - c) ^ 2 =
      (∫ t in (0 : ℝ)..L, (f t) ^ 2) - 2 * c * I + c ^ 2 * L := by
    have hsub : (fun t => (f t - c) ^ 2) = fun t => ((f t) ^ 2 - 2 * c * f t) + c ^ 2 := by
      ext t; ring
    rw [hsub, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hcs : I ^ 2 / L ≤ ∫ t in (0 : ℝ)..L, (f t) ^ 2 := by
    have hc_eq : 2 * c * I - c ^ 2 * L = I ^ 2 / L := by
      dsimp only [c]
      field_simp [hL_pos.ne']
      ring
    linarith
  rw [hftc] at hcs
  have heq_seg : ∫ t in (0 : ℝ)..L, (f t) ^ 2 =
      ∫ p in segment ℝ a b, ⟪gradient ψ p, n⟫ ^ 2
        ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [intervalIntegral.integral_of_le hL_pos.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      setIntegral_segment_euclideanHausdorffMeasure_one_continuous hab
        (g := fun p => ⟪gradient ψ p, n⟫ ^ 2) ((hgrad_cont.inner continuous_const).pow 2)]
  exact hcs.trans_eq heq_seg

/-- Integral of a nonnegative bounded measurable function against `S.μ` equals the Lebesgue integral
against `S.ρ` on `interior S.Ω \ tear`. -/
private lemma integral_μ_eq_setIntegral_bulk_mul_ρ {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict S.Ω))
    (hf_nn : 0 ≤ᵐ[volume.restrict S.Ω] f)
    {C : ℝ} (hf_bdd : ∀ᵐ x ∂volume.restrict S.Ω, f x ≤ C) :
    ∫ x, f x ∂S.μ =
      ∫ x in interior S.Ω \ tear hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G
        hStruct.toTearGeometry.Y, S.ρ x * f x ∂volume := by
  have hf_int_μ : Integrable f S.μ := by
    have hf_meas_μ : AEStronglyMeasurable f S.μ :=
      (S.memLp_μ_of_memLp_volume (p := 2) (MemLp.of_bound hf_meas (max C 0)
        ((hf_nn.and hf_bdd).mono fun _ h => by
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2.trans (le_max_left _ _)))).aestronglyMeasurable
    refine Integrable.mono' (integrable_const (max C 0)) hf_meas_μ ?_
    filter_upwards [S.ae_μ_iff_ae_volume_Ω.mpr (hf_nn.and hf_bdd)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans (le_max_left _ _)
  have hρf_int : Integrable (fun x => S.ρ x * f x) (volume.restrict S.Ω) := by
    have hρ_meas : AEStronglyMeasurable S.ρ (volume.restrict S.Ω) :=
      S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω
    refine Integrable.mono' (integrable_const (S.rhoMax * max C 0)) (hρ_meas.mul hf_meas) ?_
    filter_upwards [ae_restrict_mem S.measurableSet_Ω, hf_nn, hf_bdd] with x hxΩ hnn hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (S.pos_ρ x hxΩ).le hnn)]
    exact mul_le_mul (S.le_rhoMax hxΩ) (hbd.trans (le_max_left _ _)) hnn S.rhoMax_pos.le
  have hnn_μ : 0 ≤ᵐ[S.μ] f := S.ae_μ_iff_ae_volume_Ω.mpr hf_nn
  have hnn_ρf : 0 ≤ᵐ[volume.restrict S.Ω] fun x => S.ρ x * f x := by
    filter_upwards [ae_restrict_mem S.measurableSet_Ω, hf_nn] with x hxΩ hnn
    exact mul_nonneg (S.pos_ρ x hxΩ).le hnn
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂S.μ =
      ∫⁻ x in S.Ω, ENNReal.ofReal (S.ρ x * f x) ∂volume := by
    unfold SourceData.μ
    rw [lintegral_withDensity_eq_lintegral_mul₀
      ((S.continuousOn_ρ.aestronglyMeasurable S.measurableSet_Ω).aemeasurable.ennreal_ofReal)
      hf_meas.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hxΩ
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (S.pos_ρ x hxΩ).le]
  have heq_Ω : ∫ x, f x ∂S.μ = ∫ x in S.Ω, S.ρ x * f x ∂volume := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_μ hnn_μ,
      ← ofReal_integral_eq_lintegral_ofReal hρf_int hnn_ρf] at hlint
    have htr := congrArg ENNReal.toReal hlint
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_μ),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ρf)] at htr
  rw [heq_Ω, ← hStruct.volume_restrict_bulkOpen_eq]
  rfl

/-- Pullback of any compactly supported Lipschitz function `w : ℝ^d → ℝ` by `∇φ` on `bulkOpen`:
any function `u_fun` agreeing with `w ∘ ∇φ` on `bulkOpen` lies in `H¹(bulkOpen)`, has weak gradient
`H(∇φ) (∇w ∘ ∇φ)`, and satisfies `∫ ⟪∇u, H⁻¹ ∇u⟫ dμ = bulkEnergy(∇w)`. -/
private lemma pullback_memLp_h1_and_bulkEnergy_eq {d k : ℕ} (S : SourceData d)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzWith Lw w) (hw_supp : HasCompactSupport w)
    {u_fun : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_eq_bulk : ∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
      u_fun x = w (gradient φ x)) :
    ∃ (hu_mem : MemLp u_fun 2 S.μ)
      (hu_h1 : hu_mem.toLp ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq),
      weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq ⟨hu_mem.toLp, hu_h1⟩
          =ᵐ[volume.restrict S.Ω]
        (fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))) ∧
      (∫ x, ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨hu_mem.toLp, hu_h1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
            ⟨hu_mem.toLp, hu_h1⟩ x)⟫ ∂S.μ) =
        bulkEnergy S hStruct (gradient w) := by
  have hwg := hasWeakGradientOn_comp_gradient_of_struct S hStruct hw_lip hw_supp
  set g_vec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))
  have hae_u : u_fun =ᵐ[volume.restrict (hStruct.bulkOpen : Set _)] (w ∘ gradient φ) := by
    filter_upwards [ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx
    exact hu_eq_bulk x hx
  have hu_mem_vol : MemLp u_fun 2 (volume.restrict S.Ω) := by
    rw [← hStruct.volume_restrict_bulkOpen_eq]
    exact hwg.1.ae_eq hae_u.symm
  have hu_mem : MemLp u_fun 2 S.μ := S.memLp_μ_of_memLp_volume hu_mem_vol
  have hg_mem_vol : MemLp g_vec 2 (volume.restrict S.Ω) := by
    rw [← hStruct.volume_restrict_bulkOpen_eq]
    exact hwg.2.1
  have hwg_lp : HasWeakGradientOn hStruct.bulkOpen
      (hu_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ)
      (hg_mem_vol.toLp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    have hae_lp : (hu_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d)))]
        (w ∘ gradient φ) := by
      have h1 : (hu_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict S.Ω] u_fun :=
        S.ae_μ_iff_ae_volume_Ω.mp hu_mem.coeFn_toLp
      rw [← hStruct.volume_restrict_bulkOpen_eq] at h1
      exact h1.trans hae_u
    have hae_g : (hg_mem_vol.toLp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d)))] g_vec := by
      rw [hStruct.volume_restrict_bulkOpen_eq]
      exact hg_mem_vol.coeFn_toLp
    refine ⟨hwg.1.ae_eq hae_lp.symm, hwg.2.1.ae_eq hae_g.symm, fun χ => ?_⟩
    have hl : ∫ x in (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
        ⟪(hg_mem_vol.toLp) x, χ x⟫ ∂volume =
        ∫ x in (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
          ⟪g_vec x, χ x⟫ ∂volume :=
      integral_congr_ae (hae_g.mono fun x hx => by dsimp only; rw [hx])
    have hr : ∫ x in (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
        (hu_mem.toLp) x * vecDiv χ x ∂volume =
        ∫ x in (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
          (w ∘ gradient φ) x * vecDiv χ x ∂volume :=
      integral_congr_ae (hae_lp.mono fun x hx => by dsimp only; rw [hx])
    rw [hl, hr]
    exact hwg.2.2 χ
  have hu_h1 : hu_mem.toLp ∈
      sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq :=
    ⟨hg_mem_vol.toLp, hwg_lp⟩
  have hwg_eq : weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
      ⟨hu_mem.toLp, hu_h1⟩ =ᵐ[volume.restrict S.Ω] g_vec := by
    have huniq := weakGradOn_unique S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
      ⟨hu_mem.toLp, hu_h1⟩ hwg_lp
    rw [huniq]
    exact hg_mem_vol.coeFn_toLp
  refine ⟨hu_mem, hu_h1, hwg_eq, ?_⟩
  -- Compare `⟪∇u, H⁻¹ ∇u⟫` with `⟪∇w ∘ ∇φ, H (∇w ∘ ∇φ)⟫` a.e. on `S.Ω`.
  have hae_quad : (fun x => ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
        ⟨hu_mem.toLp, hu_h1⟩ x,
      Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
        (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨hu_mem.toLp, hu_h1⟩ x)⟫) =ᵐ[volume.restrict S.Ω]
      (fun x => ⟪gradient w (gradient φ x),
        Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))⟫) := by
    have hhb : ∀ᵐ x ∂volume.restrict S.Ω,
        (hessianMatrix φ x).IsHermitian ∧
        lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
        hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← hStruct.volume_restrict_bulkOpen_eq]
      exact hStruct.hessian_bounds_ae
    filter_upwards [hwg_eq, hhb] with x hwx hH
    rw [hwx]
    dsimp only [g_vec]
    have hH_pd : (hessianMatrix φ x).PosDef := by
      have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        Matrix.PosDef.one.smul hStruct.lam_pos
      have h2 : (hessianMatrix φ x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.le_iff.mp hH.2.1
      simpa using h1.add_posSemidef h2
    have hH_unit : IsUnit (hessianMatrix φ x).det := hH_pd.det_pos.ne'.isUnit
    have hinv_mul : Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
        (Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))) =
        gradient w (gradient φ x) := by
      ext i
      simp only [toEuclideanLin_apply_ofLp', Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hH_unit, Matrix.one_mulVec]
    rw [hinv_mul, real_inner_comm]
  rw [integral_congr_ae (S.ae_μ_iff_ae_volume_Ω.mpr hae_quad)]
  have hgrad_w_meas : Measurable (gradient w) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ w)
  have hgrad_w_bdd : ∀ p, ‖gradient w p‖ ≤ (Lw : ℝ) := fun p => by
    have h1 : ‖fderiv ℝ w p‖ ≤ (Lw : ℝ) := by
      by_cases hd_w : DifferentiableAt ℝ w p
      · refine ContinuousLinearMap.opNorm_le_bound _ Lw.coe_nonneg fun v => ?_
        have hderiv : HasDerivAt (fun t : ℝ => w (p + t • v)) (fderiv ℝ w p v) 0 := by
          have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
          have hfd0 : HasFDerivAt w (fderiv ℝ w p) (p + (0 : ℝ) • v) := by
            simpa using hd_w.hasFDerivAt
          exact hfd0.comp_hasDerivAt 0 hline
        have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (w (p + t • v) - w p)‖) (𝓝[>] 0)
            (𝓝 ‖fderiv ℝ w p v‖) := by
          have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
            nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne'
          have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left hmono
          simpa only [zero_add, zero_smul, add_zero] using hslope.norm
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), Real.norm_eq_abs,
          ← Real.dist_eq]
        have hlip := hw_lip.dist_le_mul (p + t • v) p
        have hdist : dist (p + t • v) p = t * ‖v‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        rw [hdist] at hlip
        have hmul := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht_pos.le)
        refine hmul.trans_eq ?_
        field_simp [ht_pos.ne']
      · rw [fderiv_zero_of_not_differentiableAt hd_w, norm_zero]; exact Lw.coe_nonneg
    simpa [gradient] using h1
  have hmeas_q : AEStronglyMeasurable (fun x => ⟪gradient w (gradient φ x),
      Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))⟫)
      (volume.restrict S.Ω) := by
    rw [← hStruct.volume_restrict_bulkOpen_eq]
    have h1 := integrableOn_bulk_of_bounded S hStruct hgrad_w_meas hgrad_w_bdd
    have hρ_inv : AEStronglyMeasurable (fun x => (S.ρ x)⁻¹)
        (volume.restrict (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [hStruct.volume_restrict_bulkOpen_eq]
      exact (S.continuousOn_ρ.aestronglyMeasurable
        S.measurableSet_Ω).aemeasurable.inv.aestronglyMeasurable
    refine (hρ_inv.mul h1.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx
    rw [Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀ (S.pos_ρ x (interior_subset hx.1)).ne', one_mul]
  have hhb : ∀ᵐ x ∂volume.restrict S.Ω,
      (hessianMatrix φ x).IsHermitian ∧
      lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
      hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← hStruct.volume_restrict_bulkOpen_eq]
    exact hStruct.hessian_bounds_ae
  have hLam_nn : 0 ≤ Lam := (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le
  have hnn_q : 0 ≤ᵐ[volume.restrict S.Ω] fun x => ⟪gradient w (gradient φ x),
      Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))⟫ := by
    filter_upwards [hhb] with x hx
    have hH_psd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      simpa using h1.add (Matrix.le_iff.mp hx.2.1)
    exact frobInner_outerProd_eq_inner _ _ ▸ frobInner_outerProd_nonneg_of_posSemidef hH_psd _
  have hbdd_q : ∀ᵐ x ∂volume.restrict S.Ω, ⟪gradient w (gradient φ x),
      Matrix.toEuclideanLin (hessianMatrix φ x) (gradient w (gradient φ x))⟫ ≤
      Lam * (Lw : ℝ) ^ 2 := by
    filter_upwards [hhb] with x hx
    have hH_psd : (hessianMatrix φ x).PosSemidef := by
      have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
      simpa using h1.add (Matrix.le_iff.mp hx.2.1)
    have h1 := (inner_posSemidef_le_smul hH_psd hx.2.2 (gradient w (gradient φ x))).2
    have h2 : ‖gradient w (gradient φ x)‖ ^ 2 ≤ (Lw : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgrad_w_bdd _) 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hLam_nn)
  exact integral_μ_eq_setIntegral_bulk_mul_ρ S hStruct hmeas_q hnn_q hbdd_q

/-- Helper A2: `I_m (v_disc m) → hu_mem.toLp` strongly in `L²(μ)` via `lem_sample_geometry`
and dominated convergence on `bulkOpen`. -/
private lemma tendsto_cellReconstruction_targetPullback {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))}
    (T : ℕ → DiscreteTarget d Y) (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ)
    {r : ℕ → ℝ}
    (hr_bd : ∀ m (i : Fin (T m).n), ∀ x ∈ laguerreCell S.Ω (T m) (w m) i,
      ‖x - pulledBackSeed S.Ω φ ((T m).z i)‖ ≤ r m)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hu_mem : MemLp (hStruct.toTearGeometry.targetPullback ψ) 2 S.μ) :
    let g := hStruct.toTearGeometry
    let u_fun := g.targetPullback ψ
    let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
      ⟨fun i => by
        classical
        exact if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
          ψ ((T m).z i)
        else
          u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
    Tendsto (fun m => cellReconstruction S (T m) (w m) (hw m) (v_disc m))
      atTop (𝓝 hu_mem.toLp) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set u_fun := g.targetPullback ψ
  let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
    ⟨fun i =>
      if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
        ψ ((T m).z i)
      else
        u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
  -- Global supremum and Lipschitz constant for `ψ ∈ C_c^∞(ℝ^d)`.
  obtain ⟨Cψ, hCψ⟩ := hψ_supp.exists_bound_of_continuousOn hψ_diff.continuous.continuousOn
  set Mψ : ℝ := max Cψ 0
  have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_bdd : ∀ p, |ψ p| ≤ Mψ := fun p => by
    by_cases hp : p ∈ tsupport ψ
    · have h1 : |ψ p| ≤ Cψ := by simpa only [Real.norm_eq_abs] using hCψ p hp
      exact h1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact hMψ_nn
  have hu_bdd : ∀ x, |u_fun x| ≤ Mψ := fun x => by
    change |g.targetPullback ψ x| ≤ Mψ
    unfold TearGeometry.targetPullback
    split_ifs
    · exact hψ_bdd _
    · rw [abs_zero]; exact hMψ_nn
  have hv_bdd : ∀ m i, |(v_disc m).toFun i| ≤ Mψ := fun m i => by
    change |if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
      ψ ((T m).z i) else u_fun (pulledBackSeed S.Ω φ ((T m).z i))| ≤ Mψ
    split_ifs
    · exact hψ_bdd _
    · exact hu_bdd _
  obtain ⟨Lψ, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_supp hψ_diff (by simp)
  -- For each `m`, evaluate `cellReconstruction` a.e. on every cell `L_m^i`.
  have hI_ae : ∀ m, ∀ᵐ x ∂S.μ,
      ∃ i : Fin (T m).n, x ∈ laguerreCell S.Ω (T m) (w m) i ∧
        (cellReconstruction S (T m) (w m) (hw m) (v_disc m)) x = (v_disc m).toFun i := fun m => by
    have hsum_fn : (cellReconstruction S (T m) (w m) (hw m) (v_disc m) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
        fun x => ∑ j : Fin (T m).n,
          (indicatorConstLp 2
            (isClosed_laguerreCell S.isCompact_Ω.isClosed (T m) (w m) j).measurableSet
            (measure_ne_top S.μ _) ((v_disc m).toFun j)) x := by
      have hfin : ∀ (t : Finset (Fin (T m).n)) (f : Fin (T m).n → Lp ℝ 2 S.μ),
          ((∑ j ∈ t, f j : Lp ℝ 2 S.μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
            fun x => ∑ j ∈ t, (f j) x := by
        intro t f
        classical
        induction t using Finset.induction_on with
        | empty => filter_upwards [Lp.coeFn_zero ℝ 2 S.μ] with x _; simp
        | @insert a t' ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ t', f j), ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
      exact hfin Finset.univ _
    have hind : ∀ j : Fin (T m).n,
        (indicatorConstLp 2
          (isClosed_laguerreCell S.isCompact_Ω.isClosed (T m) (w m) j).measurableSet
          (measure_ne_top S.μ _) ((v_disc m).toFun j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[S.μ]
        (laguerreCell S.Ω (T m) (w m) j).indicator (fun _ => (v_disc m).toFun j) :=
      fun _ => indicatorConstLp_coeFn
    have hfacet_null : ∀ i j : Fin (T m).n, i ≠ j →
        ∀ᵐ x ∂S.μ, ¬ (x ∈ laguerreCell S.Ω (T m) (w m) i ∧ x ∈ laguerreCell S.Ω (T m) (w m) j) :=
      fun i j hij => by
        rw [ae_iff]
        have h0 := μ_laguerreFacet_eq_zero S (T m) (w m) hij
        refine measure_mono_null (fun x hx => ?_) h0
        push Not at hx
        exact hx
    have hcov : ∀ᵐ x ∂S.μ, ∃ i : Fin (T m).n, x ∈ laguerreCell S.Ω (T m) (w m) i := by
      filter_upwards [ae_iff.mpr S.μ_compl_Ω] with x hxΩ
      rw [← iUnion_laguerreCell S.Ω (T m) (w m)] at hxΩ
      exact Set.mem_iUnion.mp hxΩ
    filter_upwards [hsum_fn, ae_all_iff.mpr hind,
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        (by by_cases hij : i = j
            · exact ae_of_all _ fun _ h => absurd hij h
            · exact (hfacet_null i j hij).mono fun _ h _ => h :
              ∀ᵐ x ∂S.μ, i ≠ j → ¬ (x ∈ laguerreCell S.Ω (T m) (w m) i ∧
                x ∈ laguerreCell S.Ω (T m) (w m) j)),
      hcov] with x hxsum hxind hno ⟨i, hxi⟩
    refine ⟨i, hxi, ?_⟩
    rw [hxsum, Finset.sum_eq_single i]
    · rw [hxind i, Set.indicator_of_mem hxi]
    · intro j _ hji
      have hnot : x ∉ laguerreCell S.Ω (T m) (w m) j := fun hxj => hno i j (Ne.symm hji) ⟨hxi, hxj⟩
      rw [hxind j, Set.indicator_of_notMem hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Show `‖I_m v_disc m - hu_mem.toLp‖ ^ 2 → 0` via DCT on `S.μ`.
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x =>
    ((cellReconstruction S (T m) (w m) (hw m) (v_disc m) - hu_mem.toLp) x) ^ 2
  have hnorm_sq : ∀ m, ‖cellReconstruction S (T m) (w m) (hw m) (v_disc m) - hu_mem.toLp‖ ^ 2 =
      ∫ x, F m x ∂S.μ := fun m => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) S.μ := fun m =>
    ((Lp.aestronglyMeasurable _).pow 2)
  have hF_bound : ∀ m, ∀ᵐ x ∂S.μ, ‖F m x‖ ≤ (2 * Mψ) ^ 2 := fun m => by
    filter_upwards [Lp.coeFn_sub (cellReconstruction S (T m) (w m) (hw m) (v_disc m)) hu_mem.toLp,
      hu_mem.coeFn_toLp, hI_ae m] with x hsub hu ⟨i, _, hIi⟩
    dsimp only [F]
    rw [hsub, Pi.sub_apply, hIi, hu, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |(v_disc m).toFun i - u_fun x| ≤ 2 * Mψ := by
      have h1 := abs_sub ((v_disc m).toFun i) (u_fun x)
      linarith [hv_bdd m i, hu_bdd x]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hae_bulk : ∀ᵐ x ∂S.μ, x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) := by
    refine S.ae_μ_iff_ae_volume_Ω.mpr ?_
    rw [← hStruct.volume_restrict_bulkOpen_eq]
    exact ae_restrict_mem hStruct.isOpen_bulk.measurableSet
  have hF_tend : ∀ᵐ x ∂S.μ, Tendsto (fun m => F m x) atTop (𝓝 0) := by
    filter_upwards [hae_bulk,
      ae_all_iff.mpr fun m =>
        Lp.coeFn_sub (cellReconstruction S (T m) (w m) (hw m) (v_disc m)) hu_mem.toLp,
      hu_mem.coeFn_toLp, ae_all_iff.mpr hI_ae] with x hx_bulk hsub hu hI
    have hx_union : ∃ l : Fin k, x ∈ componentRegion g.G g.Y l := by
      rcases hx_bulk with ⟨hx_int, hx_ntear⟩
      by_contra hnot
      push Not at hnot
      exact hx_ntear ⟨hx_int, fun h => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
        exact hnot l hl⟩
    obtain ⟨l, hx_l⟩ := hx_union
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (hStruct.isOpen_componentRegion l) x hx_l
    have hgrad_l := hStruct.gradient_on_componentRegion l x hx_l
    have hu_eq : u_fun x = ψ (gradient φ x) := by
      change g.targetPullback ψ x = ψ (gradient φ x)
      rw [g.targetPullback_eq_of_mem_componentRegion ψ hx_l (subset_closure hx_l)]
      congr 1
      exact (g.gradPhiAt_unique l (subset_closure hx_l) hgrad_l.1 hgrad_l.2).symm
    have hLam_nn : 0 ≤ Lam := (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le
    have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
    have hev : ∀ᶠ m in atTop, ‖F m x‖ ≤ ((Lψ : ℝ) * Lam * r m) ^ 2 := by
      have hr_ev : ∀ᶠ m in atTop, r m < ρ := by
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hr_tend ρ hρ_pos
        exact eventually_atTop.mpr ⟨M, fun m hm => by
          have hlt := hM m hm
          rw [Real.dist_eq, sub_zero] at hlt
          exact (le_abs_self _).trans_lt hlt⟩
      refine hr_ev.mono fun m hrm => ?_
      obtain ⟨i, hxi, hIi⟩ := hI m
      have hdist_x : dist (pulledBackSeed S.Ω φ ((T m).z i)) x ≤ r m := by
        rw [dist_eq_norm, norm_sub_rev]
        exact hr_bd m i x hxi
      have hseed_l : pulledBackSeed S.Ω φ ((T m).z i) ∈ componentRegion g.G g.Y l :=
        hball (Metric.mem_ball.mpr (hdist_x.trans_lt hrm))
      have hseed_int : pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω :=
        hStruct.componentRegion_subset_interior l hseed_l
      have hv_eq : (v_disc m).toFun i = ψ ((T m).z i) := by
        change (if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
          ψ ((T m).z i) else u_fun (pulledBackSeed S.Ω φ ((T m).z i))) = _
        simp [hseed_int]
      have hz_mem : (T m).z i ∈ Y_comp l :=
        hStruct.preimage_componentRegion_subset l ((T m).z i) hseed_l
      have hdist_z : dist ((T m).z i) (gradient φ x) ≤ Lam * r m := by
        have hlow := hStruct.lower_lipschitz_G_on_Y l ((T m).z i) hz_mem (gradient φ x) hgrad_l.1
        rw [hgrad_l.2] at hlow
        have hmul := mul_le_mul_of_nonneg_left (hlow.trans hdist_x) hLam_nn
        rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at hmul
      have hdiff_ψ : |ψ ((T m).z i) - ψ (gradient φ x)| ≤ (Lψ : ℝ) * Lam * r m := by
        have hlip := hψ_lip.dist_le_mul ((T m).z i) (gradient φ x)
        rw [Real.dist_eq] at hlip
        calc
          |ψ ((T m).z i) - ψ (gradient φ x)| ≤ (Lψ : ℝ) * dist ((T m).z i) (gradient φ x) := hlip
          _ ≤ (Lψ : ℝ) * (Lam * r m) := mul_le_mul_of_nonneg_left hdist_z Lψ.coe_nonneg
          _ = (Lψ : ℝ) * Lam * r m := by ring
      dsimp only [F]
      rw [hsub m, Pi.sub_apply, hIi, hv_eq, hu, hu_eq, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_ψ 2
    refine squeeze_zero_norm' hev ?_
    have h1 := ((hr_tend.const_mul ((Lψ : ℝ) * Lam)).pow 2)
    simpa [mul_assoc] using h1
  have h_int_tend : Tendsto (fun m => ∫ x, F m x ∂S.μ) atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d),
      (0 : ℝ) ∂S.μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (2 * Mψ) ^ 2) hF_meas (integrable_const _)
      hF_bound hF_tend
  rw [integral_zero] at h_int_tend
  have hnorm_tend : Tendsto
      (fun m => ‖cellReconstruction S (T m) (w m) (hw m) (v_disc m) - hu_mem.toLp‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (∫ x, F m x ∂S.μ)) atTop (𝓝 (Real.sqrt 0)) :=
      h_int_tend.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun m => by rw [← hnorm_sq m, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

/-- Helper A3: interior-facet energy `limsup` upper bound for any fixed `η > 0`. -/
private lemma limsup_interiorEnergy_le {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y) (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ)
    {r : ℕ → ℝ}
    (hr_bd : ∀ m (i : Fin (T m).n), ∀ x ∈ laguerreCell S.Ω (T m) (w m) i,
      ‖x - pulledBackSeed S.Ω φ ((T m).z i)‖ ≤ r m)
    (hr_tend : Tendsto r atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    letI : NeZero d := ⟨by omega⟩
    let g := hStruct.toTearGeometry
    let u_fun := g.targetPullback ψ
    let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
      ⟨fun i => by
        classical
        exact if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
          ψ ((T m).z i)
        else
          u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
    limsup (fun m => ENNReal.ofReal
      (graphEnergy S (T m) (w m) (v_disc m) -
        boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop ≤
      ENNReal.ofReal (bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set u_fun := g.targetPullback ψ
  let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
    ⟨fun i =>
      if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
        ψ ((T m).z i)
      else
        u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
  -- Construct interior cutoff `ζ` and matrix test `Ψ (x, p) = (ζ x * ρ x) (∇ψ(p) ⊗ ∇ψ(p))`.
  obtain ⟨ζ, hζ_cont, hζ_supp, hζ_sub, hζ_rng, hζ_one⟩ := exists_interior_cutoff S hη
  have hgradψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ_diff.continuous_fderiv (by simp))
  have hgradψ_supp : HasCompactSupport (gradient ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun x hx => by
      by_contra hnot
      have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [gradient, hev.fderiv_eq])
  have hζρ_cont : Continuous (fun x => ζ x * S.ρ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ interior S.Ω
    · have hρ_at : ContinuousAt S.ρ x :=
        (S.continuousOn_ρ.continuousWithinAt (interior_subset hx)).continuousAt
          (mem_nhds_iff.mpr ⟨interior S.Ω, interior_subset, isOpen_interior, hx⟩)
      exact hζ_cont.continuousAt.mul hρ_at
    · have hnot : x ∉ tsupport ζ := fun hm => hx (hζ_sub hm)
      have hev : (fun y => ζ y * S.ρ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hev.symm
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun xp => (ζ xp.1 * S.ρ xp.1) • outerProd (gradient ψ xp.2) (gradient ψ xp.2)
  have houter_cont : Continuous (fun p => outerProd (gradient ψ p) (gradient ψ p)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((PiLp.continuous_apply 2 _ i).comp hgradψ_cont).mul
      ((PiLp.continuous_apply 2 _ j).comp hgradψ_cont)
  have hΨ_cont : Continuous Ψ :=
    (hζρ_cont.comp continuous_fst).smul (houter_cont.comp continuous_snd)
  have hΨ_sub_prod : tsupport Ψ ⊆ tsupport ζ ×ˢ tsupport (gradient ψ) := by
    refine closure_minimal (fun xp hxp => ?_) (isClosed_closure.prod isClosed_closure)
    constructor
    · by_contra hnot
      exact hxp (by simp [Ψ, image_eq_zero_of_notMem_tsupport hnot])
    · by_contra hnot
      exact hxp (by
        simp only [Ψ, outerProd, image_eq_zero_of_notMem_tsupport hnot]
        ext a b; simp)
  have hΨ_supp : HasCompactSupport Ψ :=
    (hζ_supp.prod hgradψ_supp).of_isClosed_subset isClosed_closure hΨ_sub_prod
  have hΨ_sub : tsupport Ψ ⊆ interior S.Ω ×ˢ Set.univ :=
    hΨ_sub_prod.trans (Set.prod_mono hζ_sub (Set.subset_univ _))
  -- Moreau prox maps for `φ_m` and `φ`.
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_conv : ConvexOn ℝ S.Ω φ := (hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω
  let RN : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun m =>
    moreauProx S.Ω (discreteBrenierPotential (T m) (w m)) S.isCompact_Ω S.nonempty_Ω
      (discreteBrenierPotential_continuous (T m) (w m)).continuousOn
      (discreteBrenierPotential_convexOn (T m) (w m) S.Ω S.convex_Ω)
  let R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv
  -- Step 1: Eventually (`r m < η`), `interiorEnergy ≤ liftedHessianPairing (RN m) Ψ`.
  have hr_ev : ∀ᶠ m in atTop, r m < η := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hr_tend η hη
    exact eventually_atTop.mpr ⟨M, fun m hm => by
      have hlt := hM m hm
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt⟩
  have hdom_ev : ∀ᶠ m in atTop,
      ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m) -
        boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η) ≤
      ENNReal.ofReal (liftedHessianPairing (RN m) Ψ) := by
    refine hr_ev.mono fun m hrm => ENNReal.ofReal_le_ofReal ?_
    have hlh := (lem_lifted_hessian_a S (T m) (w m) (hw m)).1 Ψ hΨ_cont hΨ_supp hΨ_sub
    rw [hlh, graphEnergy_eq_half_sum, boundaryLayerEnergy, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hfac_meas : ∀ i j, MeasurableSet (laguerreFacet S.Ω (T m) (w m) i j) := fun i j =>
      ((isClosed_laguerreCell S.isCompact_Ω.isClosed (T m) (w m) i).inter
        (isClosed_laguerreCell S.isCompact_Ω.isClosed (T m) (w m) j)).measurableSet
    have hseg_meas : ∀ a b : EuclideanSpace ℝ (Fin d), MeasurableSet (segment ℝ a b) :=
      fun a b => by
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet
    by_cases hbd : ∃ x ∈ laguerreFacet S.Ω (T m) (w m) i j, Metric.infDist x (frontier S.Ω) < η
    · simp only [hbd, ↓reduceIte, sub_self]
      refine setIntegral_nonneg (hfac_meas i j) fun x hx => ?_
      refine setIntegral_nonneg (hseg_meas _ _) fun p _ => ?_
      dsimp only [Ψ]
      rw [frobInner_smul_left, frobInner_outerProd_outerProd]
      exact mul_nonneg (mul_nonneg (hζ_rng x).1 (S.pos_ρ x hx.1.1).le) (sq_nonneg _)
    · simp only [hbd, ↓reduceIte, sub_zero]
      by_cases hij : i = j
      · subst hij
        rw [transmissibility_self, zero_mul]
        refine setIntegral_nonneg (hfac_meas i i) fun x hx =>
          setIntegral_nonneg (hseg_meas _ _) fun p _ => ?_
        dsimp only [Ψ]
        rw [frobInner_smul_left, frobInner_outerProd_outerProd]
        exact mul_nonneg (mul_nonneg (hζ_rng x).1 (S.pos_ρ x hx.1.1).le) (sq_nonneg _)
      · by_cases hfac : (laguerreFacet S.Ω (T m) (w m) i j).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hfac
          have hx₀_ge : η ≤ Metric.infDist x₀ (frontier S.Ω) :=
            not_lt.mp fun hlt => hbd ⟨x₀, hx₀, hlt⟩
          have hseed_int : ∀ l ∈ ({i, j} : Finset (Fin (T m).n)),
              pulledBackSeed S.Ω φ ((T m).z l) ∈ interior S.Ω := fun l hl => by
            have hx₀_l : x₀ ∈ laguerreCell S.Ω (T m) (w m) l := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl
              · exact hx₀.1
              · exact hx₀.2
            have hmem_Ω : pulledBackSeed S.Ω φ ((T m).z l) ∈ S.Ω := hStruct.mapsTo_G _
            have hnot_fr : pulledBackSeed S.Ω φ ((T m).z l) ∉ frontier S.Ω := fun hfr => by
              have h1 := Metric.infDist_le_dist_of_mem hfr (x := x₀)
              have h2 : dist x₀ (pulledBackSeed S.Ω φ ((T m).z l)) ≤ r m := by
                rw [dist_eq_norm]; exact hr_bd m l x₀ hx₀_l
              linarith
            by_contra hnot_int
            exact hnot_fr ⟨subset_closure hmem_Ω, hnot_int⟩
          have hvi : (v_disc m).toFun i = ψ ((T m).z i) := by
            change (if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
              ψ ((T m).z i) else _) = _
            simp [hseed_int i (by simp)]
          have hvj : (v_disc m).toFun j = ψ ((T m).z j) := by
            change (if pulledBackSeed S.Ω φ ((T m).z j) ∈ interior S.Ω then
              ψ ((T m).z j) else _) = _
            simp [hseed_int j (by simp)]
          rw [hvi, hvj]
          have hzne : (T m).z i ≠ (T m).z j := fun h => hij ((T m).z_inj h)
          have hseg_bd := sq_sub_div_norm_le_segment_integral hψ_diff hzne
          have htr : transmissibility S (T m) (w m) i j =
              facetMass S (T m) (w m) i j / ‖(T m).z j - (T m).z i‖ := by
            simp [transmissibility, hij]
          have hfm_nn : 0 ≤ facetMass S (T m) (w m) i j := facetMass_nonneg S (T m) (w m) i j
          calc
            transmissibility S (T m) (w m) i j * (ψ ((T m).z j) - ψ ((T m).z i)) ^ 2
                = facetMass S (T m) (w m) i j *
                    ((ψ ((T m).z j) - ψ ((T m).z i)) ^ 2 / ‖(T m).z j - (T m).z i‖) := by
                  rw [htr]; ring
            _ ≤ facetMass S (T m) (w m) i j *
                  ∫ p in segment ℝ ((T m).z i) ((T m).z j),
                    ⟪gradient ψ p, facetNormal (T m) i j⟫ ^ 2
                    ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hfm_nn
                  simpa only [facetNormal] using hseg_bd
            _ = ∫ x in laguerreFacet S.Ω (T m) (w m) i j,
                  S.ρ x * (∫ p in segment ℝ ((T m).z i) ((T m).z j),
                    ⟪gradient ψ p, facetNormal (T m) i j⟫ ^ 2
                    ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                  unfold facetMass
                  rw [integral_mul_const]
            _ = ∫ x in laguerreFacet S.Ω (T m) (w m) i j,
                  (∫ p in segment ℝ ((T m).z i) ((T m).z j),
                    frobInner (Ψ (x, p))
                      (outerProd (facetNormal (T m) i j) (facetNormal (T m) i j))
                    ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
                  ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
                  refine setIntegral_congr_fun (hfac_meas i j) fun x hx => ?_
                  have hge : η ≤ Metric.infDist x (frontier S.Ω) :=
                    not_lt.mp fun hlt => hbd ⟨x, hx, hlt⟩
                  have hζ1 : ζ x = 1 := hζ_one x hx.1.1 hge
                  rw [← integral_const_mul]
                  refine setIntegral_congr_fun (hseg_meas _ _) fun p _ => ?_
                  dsimp only [Ψ]
                  rw [frobInner_smul_left, frobInner_outerProd_outerProd, hζ1, one_mul]
        · have hemp : laguerreFacet S.Ω (T m) (w m) i j = ∅ := Set.not_nonempty_iff_eq_empty.mp hfac
          simp [transmissibility, facetMass, hemp]
  -- Step 2: `liftedHessianPairing (RN m) Ψ → liftedHessianPairing R Ψ` via `lem_lifted_hessian_b`.
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x - φ x₀
  let w' : ∀ m, Fin (T m).n → ℝ := fun m j => w m j - discreteBrenierPotential (T m) (w m) x₀
  have hw'_pot : ∀ m, IsDiscreteKantorovichPotential S (T m) (w' m) := fun m i => by
    dsimp only [w']; rw [laguerreCell_sub_const]; exact hw m i
  have hφ'_pot : IsBrenierPotential S Y ν φ' := isBrenierPotential_sub_const' S hY hν hφ (φ x₀)
  have hφ'_norm : φ' x₀ = 0 := sub_self _
  have hw'_norm : ∀ m, discreteBrenierPotential (T m) (w' m) x₀ = 0 := fun m => by
    dsimp only [w']; rw [discreteBrenierPotential_sub_const, sub_self]
  have hunif : TendstoUniformlyOn (fun m => discreteBrenierPotential (T m) (w' m)) φ' atTop S.Ω :=
    tendstoUniformlyOn_discreteBrenierPotential S hY T w' hw'_pot hν hH2 hφ'_pot hx₀ hφ'_norm
      hw'_norm
  have hpair_lim : Tendsto (fun m => liftedHessianPairing (RN m) Ψ) atTop
      (𝓝 (liftedHessianPairing R Ψ)) := by
    have hlim := lem_lifted_hessian_b S (fun m => discreteBrenierPotential (T m) (w' m))
      (fun m => discreteBrenierPotential_convexOn (T m) (w' m) S.Ω S.convex_Ω)
      (fun m => (discreteBrenierPotential_continuous (T m) (w' m)).continuousOn)
      φ' (hφ_conv.sub (concaveOn_const (φ x₀) hφ_conv.1)) (hφ_cont.sub continuousOn_const)
      hunif Ψ hΨ_cont hΨ_supp hΨ_sub
    have hR_eq : moreauProx S.Ω φ' S.isCompact_Ω S.nonempty_Ω (hφ_cont.sub continuousOn_const)
        (hφ_conv.sub (concaveOn_const (φ x₀) hφ_conv.1)) = R :=
      moreauProx_sub_const S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv (φ x₀)
    have hRN_eq : ∀ m, moreauProx S.Ω (discreteBrenierPotential (T m) (w' m)) S.isCompact_Ω
        S.nonempty_Ω (discreteBrenierPotential_continuous (T m) (w' m)).continuousOn
        (discreteBrenierPotential_convexOn (T m) (w' m) S.Ω S.convex_Ω) = RN m := fun m => by
      funext z
      refine moreauProx_unique S.isCompact_Ω S.nonempty_Ω
        (discreteBrenierPotential_continuous (T m) (w m)).continuousOn
        (discreteBrenierPotential_convexOn (T m) (w m) S.Ω S.convex_Ω)
        (moreauProx_mem _ _ _ _ z) fun y hy => ?_
      have hmin := moreauProx_isMinOn S.isCompact_Ω S.nonempty_Ω
        (discreteBrenierPotential_continuous (T m) (w' m)).continuousOn
        (discreteBrenierPotential_convexOn (T m) (w' m) S.Ω S.convex_Ω) z hy
      change discreteBrenierPotential (T m) (w' m) _ + _ ≤
        discreteBrenierPotential (T m) (w' m) y + _ at hmin
      change discreteBrenierPotential (T m) (w m) _ + _ ≤
        discreteBrenierPotential (T m) (w m) y + _
      dsimp only [w'] at hmin
      simp only [discreteBrenierPotential_sub_const] at hmin
      linarith
    rw [hR_eq] at hlim
    exact hlim.congr fun m => by rw [hRN_eq m]
  -- Step 3: `liftedHessianPairing R Ψ ≤ bulkEnergy(∇ψ) + surfEnergy(∇ψ)`.
  have hR_le : liftedHessianPairing R Ψ ≤
      bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ) := by
    have hsplit := lem_lifted_hessian_phi_b_of_struct hd S hY hν hφ hJ hStruct Ψ
      hΨ_cont hΨ_supp hΨ_sub
    dsimp only at hsplit
    rw [show R = moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_conv from rfl, hsplit]
    obtain ⟨C, hC⟩ := hgradψ_supp.exists_bound_of_continuousOn hgradψ_cont.continuousOn
    have hgrad_bdd : ∀ p, ‖gradient ψ p‖ ≤ max C 0 := fun p => by
      by_cases hp : p ∈ tsupport (gradient ψ)
      · exact (hC p hp).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact le_max_right _ _
    have hBulk_int := integrableOn_bulk_of_bounded S hStruct hgradψ_cont.measurable hgrad_bdd
    have hSurf_int := integrableOn_surface_of_bounded hd S hY hν hφ hStruct
      hgradψ_cont.measurable (le_max_right C 0) hgrad_bdd
    have h1 : (∫ x in interior S.Ω \ tear g.Ω g.G g.Y,
        frobInner (Ψ (x, gradient φ x)) (hessianMatrix φ x) ∂volume) ≤
        bulkEnergy S hStruct (gradient ψ) := by
      unfold bulkEnergy
      have hint_lhs : IntegrableOn (fun x => frobInner (Ψ (x, gradient φ x)) (hessianMatrix φ x))
          (interior S.Ω \ tear g.Ω g.G g.Y) volume := by
        have hmeas : AEStronglyMeasurable (fun x => ζ x * (S.ρ x *
            ⟪gradient ψ (gradient φ x),
              Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (gradient φ x))⟫))
            (volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)) :=
          hζ_cont.aestronglyMeasurable.mul hBulk_int.aestronglyMeasurable
        have hae_eq : (fun x => frobInner (Ψ (x, gradient φ x)) (hessianMatrix φ x))
            =ᵐ[volume.restrict (interior S.Ω \ tear g.Ω g.G g.Y)]
            (fun x => ζ x * (S.ρ x * ⟪gradient ψ (gradient φ x),
              Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (gradient φ x))⟫)) :=
          ae_of_all _ fun x => by
            dsimp only [Ψ]
            rw [frobInner_smul_left, frobInner_outerProd_eq_inner, mul_assoc]
        refine hBulk_int.mono' (hmeas.congr hae_eq.symm) ?_
        filter_upwards [hStruct.hessian_bounds_ae,
          ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
        have hH_psd : (hessianMatrix φ x).PosSemidef := by
          have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
            Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
          simpa using h1.add (Matrix.le_iff.mp hx.2.1)
        have hq_nn : 0 ≤ ⟪gradient ψ (gradient φ x),
            Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (gradient φ x))⟫ :=
          frobInner_outerProd_eq_inner _ _ ▸ frobInner_outerProd_nonneg_of_posSemidef hH_psd _
        have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_mem.1)).le
        dsimp only [Ψ]
        rw [frobInner_smul_left, frobInner_outerProd_eq_inner, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (hζ_rng x).1 hρ_nn) hq_nn)]
        have hle := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hζ_rng x).2 hρ_nn) hq_nn
        rw [one_mul] at hle
        exact hle
      refine integral_mono_ae hint_lhs hBulk_int ?_
      filter_upwards [hStruct.hessian_bounds_ae,
        ae_restrict_mem hStruct.isOpen_bulk.measurableSet] with x hx hx_mem
      have hH_psd : (hessianMatrix φ x).PosSemidef := by
        have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          Matrix.PosSemidef.smul Matrix.PosSemidef.one hStruct.lam_pos.le
        simpa using h1.add (Matrix.le_iff.mp hx.2.1)
      have hq_nn : 0 ≤ ⟪gradient ψ (gradient φ x),
          Matrix.toEuclideanLin (hessianMatrix φ x) (gradient ψ (gradient φ x))⟫ :=
        frobInner_outerProd_eq_inner _ _ ▸ frobInner_outerProd_nonneg_of_posSemidef hH_psd _
      have hρ_nn : 0 ≤ S.ρ x := (S.pos_ρ x (interior_subset hx_mem.1)).le
      dsimp only [Ψ]
      rw [frobInner_smul_left, frobInner_outerProd_eq_inner]
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hζ_rng x).2 hρ_nn) hq_nn
      simpa only [one_mul] using hle
    have h2 : (∫ x in tear g.Ω g.G g.Y, ∫ t in Icc (0 : ℝ) 1,
        ‖g.jumpGradPhi x‖ *
          frobInner (Ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
        ∂volume ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        surfEnergy S hStruct (gradient ψ) := by
      unfold surfEnergy
      have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
        isOpen_interior.measurableSet.diff
          (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
      have hinner_eq : ∀ x, (∫ t in Icc (0 : ℝ) 1,
          ‖g.jumpGradPhi x‖ *
            frobInner (Ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
          ∂volume) =
          ζ x * ∫ t in Icc (0 : ℝ) 1,
            S.ρ x * ‖g.jumpGradPhi x‖ *
              ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume := fun x => by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        dsimp only [Ψ]
        rw [frobInner_smul_left, frobInner_outerProd_outerProd]
        ring
      simp_rw [hinner_eq]
      have hint_lhs : IntegrableOn (fun x => ζ x * ∫ t in Icc (0 : ℝ) 1,
          S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume)
          (tear g.Ω g.G g.Y) (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
        refine hSurf_int.mono' (hζ_cont.aestronglyMeasurable.mul hSurf_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem htear_meas] with x hx
        have hnn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, S.ρ x * ‖g.jumpGradPhi x‖ *
            ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume :=
          setIntegral_nonneg measurableSet_Icc fun _ _ =>
            mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
              (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hζ_rng x).1 hnn)]
        exact (mul_le_mul_of_nonneg_right (hζ_rng x).2 hnn).trans_eq (one_mul _)
      refine integral_mono_ae hint_lhs hSurf_int ?_
      filter_upwards [ae_restrict_mem htear_meas] with x hx
      have hnn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, S.ρ x * ‖g.jumpGradPhi x‖ *
          ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 ∂volume :=
        setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (mul_nonneg (S.pos_ρ x (interior_subset hx.1)).le (norm_nonneg _))
            (sq_nonneg _)
      nlinarith [(hζ_rng x).2]
    linarith
  calc
    limsup (fun m => ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m) -
        boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop
        ≤ limsup (fun m => ENNReal.ofReal (liftedHessianPairing (RN m) Ψ)) atTop :=
          Filter.limsup_le_limsup hdom_ev (by isBoundedDefault) (by isBoundedDefault)
    _ = ENNReal.ofReal (liftedHessianPairing R Ψ) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp hpair_lim).limsup_eq
    _ ≤ ENNReal.ofReal (bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ)) :=
          ENNReal.ofReal_le_ofReal hR_le

/-- Helper A4: on a thin boundary strip `boundaryStrip S.Ω δ`, `u_fun = g.targetPullback ψ` is
`Lψ * Lam`-Lipschitz along segments and matches `v_disc` at every pulled-back seed `x_m^i`. -/
private lemma targetPullback_boundaryStrip_lip_and_match {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O)
    (hO_sub : tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ O)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Lψ : ℝ≥0} (hψ_lip : LipschitzWith Lψ ψ)
    (hψ_zero : ∀ p, gradient (legendreConj S.Ω φ) p ∈ O → ψ p = 0) :
    let g := hStruct.toTearGeometry
    let u_fun := g.targetPullback ψ
    ∃ δ > 0,
      (∀ x y, segment ℝ x y ⊆ boundaryStrip S.Ω δ →
        |u_fun x - u_fun y| ≤ ((Lψ : ℝ) * Lam) * ‖x - y‖) ∧
      (∀ p, pulledBackSeed S.Ω φ p ∈ boundaryStrip S.Ω δ →
        (by
          classical
          exact if pulledBackSeed S.Ω φ p ∈ interior S.Ω then
            ψ p else u_fun (pulledBackSeed S.Ω φ p)) =
          u_fun (pulledBackSeed S.Ω φ p)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set u_fun := g.targetPullback ψ
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  have hLam_nn : 0 ≤ Lam := hLam_pos.le
  -- `u_fun` vanishes on `O`.
  have hu_zero_O : ∀ x ∈ O, u_fun x = 0 := fun x hxO => by
    change g.targetPullback ψ x = 0
    unfold TearGeometry.targetPullback
    split_ifs with hne
    · refine hψ_zero _ ?_
      change g.G (g.gradPhiAt _ _) ∈ O
      rw [g.G_gradPhiAt]; exact hxO
    · rfl
  -- Local ball property at every `z ∈ frontier S.Ω`.
  have hloc_fr : ∀ z ∈ frontier S.Ω, ∃ r > 0,
      (∀ x ∈ Metric.ball z r ∩ S.Ω, ∀ y ∈ Metric.ball z r ∩ S.Ω,
        |u_fun x - u_fun y| ≤ ((Lψ : ℝ) * Lam) * ‖x - y‖) ∧
      (∀ p, pulledBackSeed S.Ω φ p ∈ Metric.ball z r →
        (if pulledBackSeed S.Ω φ p ∈ interior S.Ω then ψ p else u_fun (pulledBackSeed S.Ω φ p)) =
          u_fun (pulledBackSeed S.Ω φ p)) := by
    intro z hz_fr
    by_cases hzO : z ∈ O
    · -- Case 1: `z ∈ O`, take a ball inside `O`.
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open z hzO
      refine ⟨r, hr_pos, fun x hx y hy => ?_, fun p hp => ?_⟩
      · rw [hu_zero_O x (hball hx.1), hu_zero_O y (hball hy.1), sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg Lψ.coe_nonneg hLam_nn) (norm_nonneg _)
      · have hpO : g.G p ∈ O := hball hp
        change (if g.G p ∈ interior S.Ω then ψ p else u_fun (g.G p)) = u_fun (g.G p)
        rw [hu_zero_O _ hpO, hψ_zero p hpO, ite_self]
    · -- Case 2: `z ∈ frontier S.Ω \ O`, belongs to a unique `closure Ω_l`.
      have hzΩ : z ∈ S.Ω := by
        have h := frontier_subset_closure hz_fr
        rwa [S.isCompact_Ω.isClosed.closure_eq] at h
      obtain ⟨l, hzl⟩ := Set.mem_iUnion.mp (hStruct.cover_Ω hzΩ)
      have huniq : ∀ j : Fin k, j ≠ l → z ∉ closure (componentRegion g.G g.Y j) := fun j hjl hzj =>
        hzO (hO_sub ⟨hStruct.inter_closure_subset_closure_tear j l hjl ⟨hzj, hzl⟩, hz_fr⟩)
      let F_other : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ j ∈ (Finset.univ.erase l), closure (componentRegion g.G g.Y j)
      have hF_closed : IsClosed F_other :=
        isClosed_biUnion_finset fun _ _ => isClosed_closure
      have hz_not : z ∈ F_otherᶜ := by
        simp only [F_other, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase,
          Finset.mem_univ, and_true, not_exists]
        intro j hjl
        exact huniq j hjl
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl z hz_not
      have hball_not : ∀ x ∈ Metric.ball z r, ∀ j ≠ l,
          x ∉ closure (componentRegion g.G g.Y j) := fun x hx j hjl hxj => by
        have hmem : x ∈ F_other :=
          Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩, hxj⟩
        exact hball hx hmem
      have hball_cl : ∀ x ∈ Metric.ball z r ∩ S.Ω,
          x ∈ closure (componentRegion g.G g.Y l) := fun x ⟨hxb, hxΩ⟩ => by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hStruct.cover_Ω hxΩ)
        by_cases hjl : j = l
        · exact hjl ▸ hxj
        · exact absurd hxj (hball_not x hxb j hjl)
      have hball_int_comp : ∀ x ∈ Metric.ball z r, x ∈ interior S.Ω →
          x ∈ componentRegion g.G g.Y l := fun x hxb hx_int => by
        have hx_ntear : x ∉ tear g.Ω g.G g.Y := fun htear => by
          have hcard := (hStruct.mem_tear_iff_two_closures x hx_int).mp htear
          obtain ⟨a, ha_act, b, hb_act, hab⟩ := Finset.one_lt_card.mp
            (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
          by_cases hal : a = l
          · have hbl : b ≠ l := hal ▸ hab.symm
            have hxb_cl : x ∈ closure (componentRegion g.G g.Y b) := by
              change x ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp b)
              simpa [activeClosures] using hb_act
            exact hball_not x hxb b hbl hxb_cl
          · have hxa_cl : x ∈ closure (componentRegion g.G g.Y a) := by
              change x ∈ closure (componentRegion (gradient (legendreConj S.Ω φ)) Y_comp a)
              simpa [activeClosures] using ha_act
            exact hball_not x hxb a hal hxa_cl
        have hx_bulk : x ∈ interior S.Ω \ tear g.Ω g.G g.Y := ⟨hx_int, hx_ntear⟩
        have hx_union : ∃ j, x ∈ componentRegion g.G g.Y j := by
          by_contra hnot
          push Not at hnot
          exact hx_bulk.2 ⟨hx_int, fun h => by
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h; exact hnot j hj⟩
        obtain ⟨j, hxj⟩ := hx_union
        by_cases hjl : j = l
        · exact hjl ▸ hxj
        · exact absurd (subset_closure hxj) (hball_not x hxb j hjl)
      have hu_eq_l : ∀ x (hx : x ∈ Metric.ball z r ∩ S.Ω),
          u_fun x = ψ (g.gradPhiAt l (hball_cl x hx)) := fun x hx => by
        by_cases hx_int : x ∈ interior S.Ω
        · exact g.targetPullback_eq_of_mem_componentRegion ψ
            (hball_int_comp x hx.1 hx_int) (hball_cl x hx)
        · have hx_fr : x ∈ frontier S.Ω := ⟨subset_closure hx.2, hx_int⟩
          exact g.targetPullback_eq_of_mem_frontier hO_sub hψ_zero hx_fr (hball_cl x hx)
      refine ⟨r, hr_pos, fun x hx y hy => ?_, fun p hp => ?_⟩
      · rw [hu_eq_l x hx, hu_eq_l y hy]
        have hlow : Lam⁻¹ * dist (g.gradPhiAt l (hball_cl x hx)) (g.gradPhiAt l (hball_cl y hy)) ≤
            dist (g.G (g.gradPhiAt l (hball_cl x hx))) (g.G (g.gradPhiAt l (hball_cl y hy))) :=
          hStruct.lower_lipschitz_G_on_Y l
            (g.gradPhiAt l (hball_cl x hx)) (g.gradPhiAt_mem_Y l _)
            (g.gradPhiAt l (hball_cl y hy)) (g.gradPhiAt_mem_Y l _)
        rw [g.G_gradPhiAt, g.G_gradPhiAt] at hlow
        have hdist_p : dist (g.gradPhiAt l (hball_cl x hx)) (g.gradPhiAt l (hball_cl y hy)) ≤
            Lam * ‖x - y‖ := by
          have hmul := mul_le_mul_of_nonneg_left hlow hLam_nn
          rwa [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul, dist_eq_norm] at hmul
        have hlip := hψ_lip.dist_le_mul
          (g.gradPhiAt l (hball_cl x hx)) (g.gradPhiAt l (hball_cl y hy))
        rw [Real.dist_eq] at hlip
        calc
          |ψ (g.gradPhiAt l (hball_cl x hx)) - ψ (g.gradPhiAt l (hball_cl y hy))|
              ≤ (Lψ : ℝ) * dist (g.gradPhiAt l (hball_cl x hx)) (g.gradPhiAt l (hball_cl y hy)) :=
                hlip
          _ ≤ (Lψ : ℝ) * (Lam * ‖x - y‖) := mul_le_mul_of_nonneg_left hdist_p Lψ.coe_nonneg
          _ = ((Lψ : ℝ) * Lam) * ‖x - y‖ := by ring
      · split_ifs with hp_int
        · have hp_l : pulledBackSeed S.Ω φ p ∈ componentRegion g.G g.Y l :=
            hball_int_comp _ hp hp_int
          have hp_Y : p ∈ g.Y l := hStruct.preimage_componentRegion_subset l p hp_l
          have hp_cl : pulledBackSeed S.Ω φ p ∈ closure (componentRegion g.G g.Y l) :=
            subset_closure hp_l
          have hp_eq : g.gradPhiAt l hp_cl = p :=
            (g.gradPhiAt_unique l hp_cl hp_Y rfl).symm
          dsimp only [u_fun]
          rw [g.targetPullback_eq_of_mem_componentRegion ψ hp_l hp_cl, hp_eq]
        · rfl
  -- Cover compact `frontier S.Ω` by half-radius balls and pick `δ > 0` with `K_δ ⊆ U`.
  have hfr_comp : IsCompact (frontier S.Ω) :=
    S.isCompact_Ω.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans_eq S.isCompact_Ω.isClosed.closure_eq)
  have hfr_ne : (frontier S.Ω).Nonempty := by
    have hcompl_ne : (S.Ωᶜ).Nonempty := by
      obtain ⟨R, hR⟩ := S.isCompact_Ω.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (|R| + 1)
      refine ⟨e₀, fun hmem => ?_⟩
      have h1 : ‖e₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hmem
      have h2 : ‖e₀‖ = |R| + 1 := by
        simp [e₀, PiLp.norm_single, abs_of_pos (show (0 : ℝ) < |R| + 1 by positivity)]
      linarith [le_abs_self R]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclopen : IsClopen S.Ω := isClopen_iff_frontier_eq_empty.mpr hemp
    rcases isClopen_iff.mp hclopen with h0 | huniv
    · exact S.nonempty_Ω.ne_empty h0
    · obtain ⟨y, hy⟩ := hcompl_ne
      exact hy (huniv ▸ Set.mem_univ y)
  choose r_fr hr_fr_pos hr_fr_lip hr_fr_match using
    fun z : { z // z ∈ frontier S.Ω } => hloc_fr z.1 z.2
  obtain ⟨F, hF⟩ := hfr_comp.elim_finite_subcover
    (fun z : { z // z ∈ frontier S.Ω } => Metric.ball z.1 (r_fr z / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_fr_pos ⟨z, hz⟩))⟩)
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ z ∈ F, Metric.ball z.1 (r_fr z / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  -- Choose `δ > 0` so `boundaryStrip S.Ω δ ⊆ U`.
  have hex_δ : ∃ δ > 0, boundaryStrip S.Ω δ ⊆ U := by
    by_cases hK : (S.Ω \ U).Nonempty
    · have hK_comp : IsCompact (S.Ω \ U) := S.isCompact_Ω.diff hU_open
      obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn hK
        (Metric.continuous_infDist_pt (frontier S.Ω)).continuousOn
      have hpos : 0 < Metric.infDist x₀ (frontier S.Ω) := by
        have hnot_fr : x₀ ∉ frontier S.Ω := fun hfr => hx₀K.2 (hF hfr)
        exact (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp hnot_fr
      refine ⟨Metric.infDist x₀ (frontier S.Ω) / 2, half_pos hpos, fun x hx => ?_⟩
      by_contra hxU
      have hle : Metric.infDist x₀ (frontier S.Ω) ≤ Metric.infDist x (frontier S.Ω) :=
        hx₀_min ⟨hx.1, hxU⟩
      linarith [hx.2]
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hK
      exact ⟨1, zero_lt_one, fun x hx => hK hx.1⟩
  obtain ⟨δ, hδ_pos, hKδ_sub⟩ := hex_δ
  refine ⟨δ, hδ_pos, fun x y hseg => ?_, fun p hp => ?_⟩
  · refine lipschitz_segment_of_local fun q hq => ?_
    have hq_U : q ∈ U := hKδ_sub (hseg hq)
    obtain ⟨z, hzF, hqz⟩ := Set.mem_iUnion₂.mp hq_U
    refine ⟨r_fr z / 2, half_pos (hr_fr_pos z), fun a ha b hb => ?_⟩
    have ha_ball : a ∈ Metric.ball z.1 (r_fr z) ∩ S.Ω := by
      refine ⟨?_, (hseg ha.2).1⟩
      rw [Metric.mem_ball] at hqz ⊢
      have h1 : dist a q < r_fr z / 2 := Metric.mem_ball.mp ha.1
      calc
        dist a z.1 ≤ dist a q + dist q z.1 := dist_triangle a q z.1
        _ < r_fr z / 2 + r_fr z / 2 := add_lt_add h1 hqz
        _ = r_fr z := add_halves _
    have hb_ball : b ∈ Metric.ball z.1 (r_fr z) ∩ S.Ω := by
      refine ⟨?_, (hseg hb.2).1⟩
      rw [Metric.mem_ball] at hqz ⊢
      have h1 : dist b q < r_fr z / 2 := Metric.mem_ball.mp hb.1
      calc
        dist b z.1 ≤ dist b q + dist q z.1 := dist_triangle b q z.1
        _ < r_fr z / 2 + r_fr z / 2 := add_lt_add h1 hqz
        _ = r_fr z := add_halves _
    exact hr_fr_lip z a ha_ball b hb_ball
  · obtain ⟨z, _, hpz⟩ := Set.mem_iUnion₂.mp (hKδ_sub hp)
    exact hr_fr_match z p (Metric.ball_subset_ball (half_le_self (hr_fr_pos z).le) hpz)

/-- **Lemma 5.4 (a) (`lem:jump-recovery:a`, `sections/discontinuoustransport.tex:325-331`),
parameterized by `JumpStructureProps`.** -/
theorem lem_jump_recovery_a_of_struct {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O)
    (hO_sub : tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ O)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hψ_zero : ∀ p, gradient (legendreConj S.Ω φ) p ∈ O → ψ p = 0) :
    letI : NeZero d := ⟨by omega⟩
    let g := hStruct.toTearGeometry
    let u_fun := g.targetPullback ψ
    let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
      ⟨fun i =>
        by
          classical
          exact if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
            ψ ((T m).z i)
          else
            u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
    ∃ (hu_mem : MemLp u_fun 2 S.μ)
      (hu_h1 : hu_mem.toLp ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq),
      Tendsto (fun m => cellReconstruction S (T m) (w m) (hw m) (v_disc m))
        atTop (𝓝 hu_mem.toLp) ∧
      limsup (fun m => ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m))) atTop ≤
        ENNReal.ofReal
          ((∫ x, ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
              ⟨hu_mem.toLp, hu_h1⟩ x,
            Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
              (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
                ⟨hu_mem.toLp, hu_h1⟩ x)⟫ ∂S.μ) +
           (∫ x in tear g.Ω g.G g.Y,
              ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ *
                  ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2
              ∂volume
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set u_fun := g.targetPullback ψ
  let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
    ⟨fun i =>
      if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
        ψ ((T m).z i)
      else
        u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
  -- Global Lipschitz constant for `ψ`.
  obtain ⟨Lψ, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_supp hψ_diff (by simp)
  -- Step A1: `u_fun ∈ H¹(bulkOpen)` and bulk energy identity.
  have hu_eq_bulk : ∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
      u_fun x = ψ (gradient φ x) := fun x hx => by
    have hx_union : ∃ l : Fin k, x ∈ componentRegion g.G g.Y l := by
      rcases hx with ⟨hx_int, hx_ntear⟩
      by_contra hnot
      push Not at hnot
      exact hx_ntear ⟨hx_int, fun h => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h; exact hnot l hl⟩
    obtain ⟨l, hx_l⟩ := hx_union
    have hgl := hStruct.gradient_on_componentRegion l x hx_l
    change g.targetPullback ψ x = ψ (gradient φ x)
    rw [g.targetPullback_eq_of_mem_componentRegion ψ hx_l (subset_closure hx_l)]
    congr 1
    exact (g.gradPhiAt_unique l (subset_closure hx_l) hgl.1 hgl.2).symm
  obtain ⟨hu_mem, hu_h1, _, hbulk_eq⟩ :=
    pullback_memLp_h1_and_bulkEnergy_eq S hStruct hψ_lip hψ_supp hu_eq_bulk
  -- Step A2/A4 setup: normalize `φ` and `w` at `x₀ ∈ interior S.Ω` and apply `lem_sample_geometry`.
  obtain ⟨x₀, hx₀⟩ := S.nonempty_interior_Ω
  let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ x - φ x₀
  let w' : ∀ m, Fin (T m).n → ℝ := fun m j => w m j - discreteBrenierPotential (T m) (w m) x₀
  have hw'_pot : ∀ m, IsDiscreteKantorovichPotential S (T m) (w' m) := fun m i => by
    dsimp only [w']; rw [laguerreCell_sub_const]; exact hw m i
  have hφ'_pot : IsBrenierPotential S Y ν φ' := isBrenierPotential_sub_const' S hY hν hφ (φ x₀)
  have hφ'_norm : φ' x₀ = 0 := sub_self _
  have hw'_norm : ∀ m, discreteBrenierPotential (T m) (w' m) x₀ = 0 := fun m => by
    dsimp only [w']; rw [discreteBrenierPotential_sub_const, sub_self]
  have hlow' : HasDistHessianLowerBound S.Ω φ' lam :=
    hasDistHessianLowerBound_sub_const S (hφ.continuous hY hν) hJ.distHessian_lower (φ x₀)
  obtain ⟨hr_bd', hr_tend, hbd_layer'⟩ := lem_sample_geometry S hY T w' hw'_pot hν hH2 hφ'_pot
    hx₀ hφ'_norm hw'_norm hJ.lam_pos hlow'
  have hr_bd : ∀ m (i : Fin (T m).n), ∀ x ∈ laguerreCell S.Ω (T m) (w m) i,
      ‖x - pulledBackSeed S.Ω φ ((T m).z i)‖ ≤
        2 * Real.sqrt (potentialError S.Ω (discreteBrenierPotential (T m) (w' m)) φ' / lam) :=
    fun m i x hx => by
      have hx' : x ∈ laguerreCell S.Ω (T m) (w' m) i := by
        dsimp only [w']; rwa [laguerreCell_sub_const]
      have h1 := hr_bd' m i x hx'
      rwa [pulledBackSeed_sub_const S (hφ.continuous hY hν).continuousOn (φ x₀)] at h1
  refine ⟨hu_mem, hu_h1, ?_, ?_⟩
  · exact tendsto_cellReconstruction_targetPullback hd S T w hw hStruct
      hψ_diff hψ_supp hr_bd hr_tend hu_mem
  · -- Combine Step A3 (interior facets) + Step A4 (boundary layer).
    rw [hbulk_eq]
    obtain ⟨δ, hδ_pos, hstrip_lip, hstrip_match⟩ :=
      targetPullback_boundaryStrip_lip_and_match hd S hStruct hO_open hO_sub hψ_lip hψ_zero
    have hLam_nn : 0 ≤ Lam := (hStruct.lam_pos.trans_le hStruct.lam_le_Lam).le
    have hbd_tend : Tendsto (fun η : ℝ => limsup (fun m => ENNReal.ofReal
        (boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hbd_layer' hδ_pos (mul_nonneg Lψ.coe_nonneg hLam_nn) u_fun hstrip_lip
        (fun m => (v_disc m).toFun) fun m i hi => by
          rw [pulledBackSeed_sub_const S (hφ.continuous hY hν).continuousOn (φ x₀)] at hi ⊢
          exact hstrip_match ((T m).z i) hi
      refine h1.congr fun η => Filter.limsup_congr (Eventually.of_forall fun m => ?_)
      dsimp only [w']
      rw [boundaryLayerEnergy_sub_const]
    -- For every `ε > 0`, pick `η > 0` with boundary layer `limsup < ε / 2`.
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set E_lim : ℝ≥0∞ :=
      ENNReal.ofReal (bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ))
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    have hev_η : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        limsup (fun m => ENNReal.ofReal
          (boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop < (ε : ℝ≥0∞) / 2 :=
      hbd_tend.eventually (gt_mem_nhds hε2)
    obtain ⟨η, hη_lt, hη_pos⟩ := (hev_η.and self_mem_nhdsWithin).exists
    have hint_le : limsup (fun m => ENNReal.ofReal
        (graphEnergy S (T m) (w m) (v_disc m) -
          boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop ≤ E_lim :=
      limsup_interiorEnergy_le hd S hY T w hw hν hH2 hφ hJ hStruct
        hψ_diff hψ_supp hr_bd hr_tend hη_pos
    have hint_lt : limsup (fun m => ENNReal.ofReal
        (graphEnergy S (T m) (w m) (v_disc m) -
          boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η)) atTop <
        E_lim + (ε : ℝ≥0∞) / 2 :=
      lt_of_le_of_lt hint_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hε2.ne')
    have hev_int := Filter.eventually_lt_of_limsup_lt hint_lt
    have hev_bd := Filter.eventually_lt_of_limsup_lt hη_lt
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_int, hev_bd] with m hm_int hm_bd
    have hsplit_m : ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m)) ≤
        ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m) -
          boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η) +
        ENNReal.ofReal (boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η) := by
      have heq : graphEnergy S (T m) (w m) (v_disc m) =
          (graphEnergy S (T m) (w m) (v_disc m) -
            boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η) +
          boundaryLayerEnergy S (T m) (w m) (v_disc m).toFun η := by ring
      conv_lhs => rw [heq]
      exact ENNReal.ofReal_add_le
    calc
      ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m))
          ≤ (E_lim + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 :=
            hsplit_m.trans (add_le_add hm_int.le hm_bd.le)
      _ = E_lim + (ε : ℝ≥0∞) := by rw [add_assoc, ENNReal.add_halves]

end JumpRecoveryA

/-! ## Section 4: Recovery Sequences for Arbitrary `u ∈ D(Q)` (`lem_jump_recovery_b`) -/

section JumpRecoveryB

/-- Compactly supported cutoff of the affine lift `g.affineLift O v`: globally Lipschitz,
compactly supported, vanishes on `G⁻¹(O)`, agrees with `v` on `bulkOpen`, and its bulk + surface
target energy equals `Q(v)`. -/
private lemma affineLift_cutoff_energy_eq {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O)
    (hZO : junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ∪
      tearBoundary hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : MemLp v 2 S.μ)
    (hv_dom : hv_mem.toLp ∈ (jumpQuadraticForm hd S hStruct).domain)
    (hv_lip : ∀ l, ∃ L : ℝ≥0, LipschitzOnWith L v
      (componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l))
    (hv_zero : ∀ l, ∀ x ∈ O ∩
      componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l, v x = 0) :
    let g := hStruct.toTearGeometry
    let Q := jumpQuadraticForm hd S hStruct
    ∃ (w_lip : EuclideanSpace ℝ (Fin d) → ℝ) (Lw : ℝ≥0),
      LipschitzWith Lw w_lip ∧
      HasCompactSupport w_lip ∧
      (∀ p, g.G p ∈ O → w_lip p = 0) ∧
      (∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
        v x = w_lip (gradient φ x)) ∧
      bulkEnergy S hStruct (gradient w_lip) + surfEnergy S hStruct (gradient w_lip) =
        Q.form ⟨hv_mem.toLp, hv_dom⟩ := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set Q := jumpQuadraticForm hd S hStruct
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hJ.distHessian_lower
  -- Global Lipschitz affine lift `w₀ := g.affineLift O v`.
  let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := g.affineLift O v
  obtain ⟨K₀, hw₀_lip⟩ := jump_lift_lipschitz g hO_open hZO hv_lip hv_zero
  -- Continuous extension of `v` on each `closure Ω_l` vanishes on `O ∩ closure Ω_l`.
  choose Lv hLv using hv_lip
  have hv_ext_lip : ∀ l, LipschitzOnWith (Lv l) (extendFrom (componentRegion g.G g.Y l) v)
      (closure (componentRegion g.G g.Y l)) := fun l => by
    obtain ⟨h, hh_lip, hh_eq⟩ := (hLv l).extend_real
    have heq : EqOn (extendFrom (componentRegion g.G g.Y l) v) h
        (closure (componentRegion g.G g.Y l)) := fun x hx =>
      extendFrom_eq hx <|
        ((hh_lip.continuous.tendsto x).mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hh_eq hy).symm)
    intro x hx y hy
    rw [heq hx, heq hy]
    exact hh_lip x y
  have hv_ext_eq_on : ∀ l, ∀ x ∈ componentRegion g.G g.Y l,
      extendFrom (componentRegion g.G g.Y l) v x = v x := fun l x hx =>
    extendFrom_eq (subset_closure hx) ((hLv l).continuousOn x hx)
  have hv_ext_zero_O : ∀ l, ∀ x ∈ closure (componentRegion g.G g.Y l), x ∈ O →
      extendFrom (componentRegion g.G g.Y l) v x = 0 := fun l x hx_cl hxO => by
    have hcont_at : ContinuousWithinAt (extendFrom (componentRegion g.G g.Y l) v)
        (closure (componentRegion g.G g.Y l)) x := (hv_ext_lip l).continuousOn x hx_cl
    have hcl_mem : x ∈ closure (O ∩ componentRegion g.G g.Y l) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hO_open x hxO
      obtain ⟨y, hy_comp, hyd⟩ := Metric.mem_closure_iff.mp hx_cl (min ε r) (lt_min hε hr_pos)
      refine ⟨y, ⟨hball (Metric.mem_ball.mpr (by
        rw [dist_comm]; exact hyd.trans_le (min_le_right _ _))),
        hy_comp⟩, hyd.trans_le (min_le_left _ _)⟩
    obtain ⟨u_seq, hu_mem_seq, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl_mem
    have hval_lim : Tendsto (fun n => extendFrom (componentRegion g.G g.Y l) v (u_seq n)) atTop
        (𝓝 (extendFrom (componentRegion g.G g.Y l) v x)) :=
      hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun n => subset_closure (hu_mem_seq n).2))
    have hval_zero : ∀ n, extendFrom (componentRegion g.G g.Y l) v (u_seq n) = 0 := fun n => by
      rw [hv_ext_eq_on l (u_seq n) (hu_mem_seq n).2]
      exact hv_zero l (u_seq n) (hu_mem_seq n)
    simp_rw [hval_zero] at hval_lim
    exact tendsto_nhds_unique hval_lim tendsto_const_nhds
  -- `w₀` vanishes wherever `g.G p ∈ O`.
  have hw₀_zero_O : ∀ p, g.G p ∈ O → w₀ p = 0 := fun p hpO => by
    have hnot : g.G p ∉ tear g.Ω g.G g.Y \ O := fun h => h.2 hpO
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hStruct.cover_Ω (g.mapsTo_G p))
    change g.affineLift O v p = 0
    rw [g.affineLift_eq_of_not_mem_tear_sdiff hO_open hZO hv_zero hnot hl]
    exact hv_ext_zero_O l (g.G p) hl hpO
  -- Pick `R > 0` with `⋃ l, Y_comp l ⊆ Metric.ball 0 R` and bump `η_bump ≡ 1` on `closedBall 0 R`.
  have hY_union_comp : IsCompact (⋃ l : Fin k, Y_comp l) := isCompact_iUnion hStruct.isCompact_Y
  obtain ⟨R₀, hR₀⟩ := hY_union_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hY_sub_ball : ∀ l, Y_comp l ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    fun l p hp => by
    have h1 : dist p 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ (Set.mem_iUnion.mpr ⟨l, hp⟩))
    exact Metric.mem_ball.mpr (by dsimp only [R]; linarith [le_max_left R₀ 0])
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := lt_add_one R }
  let w_lip : EuclideanSpace ℝ (Fin d) → ℝ := fun p => η p * w₀ p
  have hw_supp : HasCompactSupport w_lip := η.hasCompactSupport.mul_right
  obtain ⟨Lη, hη_lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport η.hasCompactSupport (η.contDiff (n := (1 : ℕ∞)))
      (by simp)
  obtain ⟨M₀_raw, hM₀_raw⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).exists_bound_of_continuousOn
      hw₀_lip.continuous.continuousOn
  set M₀ : ℝ≥0 := ⟨max M₀_raw 0, le_max_right _ _⟩
  have hw₀_bdd : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      |w₀ p| ≤ (M₀ : ℝ) := fun p hp => by
    have h1 : |w₀ p| ≤ M₀_raw := by simpa only [Real.norm_eq_abs] using hM₀_raw p hp
    exact h1.trans (le_max_left _ _)
  have hη_zero_out : ∀ p, p ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) → η p = 0 :=
    fun p hp => η.zero_of_le_dist (by
      have hgt : R + 1 < dist p 0 := not_le.mp (by simpa [Metric.mem_closedBall] using hp)
      simpa [η] using hgt.le)
  have hw_lip_lip : LipschitzWith (Lη * M₀ + K₀) w_lip := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.dist_eq]
    by_cases hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
    · have htri : |η p * w₀ p - η q * w₀ q| ≤
          |η p - η q| * |w₀ p| + |η q| * |w₀ p - w₀ q| := by
        have heq : η p * w₀ p - η q * w₀ q = (η p - η q) * w₀ p + η q * (w₀ p - w₀ q) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have h1 : |η p - η q| ≤ (Lη : ℝ) * dist p q := by
        simpa only [Real.dist_eq] using hη_lip.dist_le_mul p q
      have h2 : |w₀ p - w₀ q| ≤ (K₀ : ℝ) * dist p q := by
        simpa only [Real.dist_eq] using hw₀_lip.dist_le_mul p q
      have h3 : |η q| ≤ 1 := by rw [abs_of_nonneg η.nonneg]; exact η.le_one
      have hmul1 : |η p - η q| * |w₀ p| ≤ ((Lη : ℝ) * (M₀ : ℝ)) * dist p q := by
        calc
          |η p - η q| * |w₀ p| ≤ ((Lη : ℝ) * dist p q) * (M₀ : ℝ) :=
            mul_le_mul h1 (hw₀_bdd p hp) (abs_nonneg _) (mul_nonneg Lη.coe_nonneg dist_nonneg)
          _ = ((Lη : ℝ) * (M₀ : ℝ)) * dist p q := by ring
      have hmul2 : |η q| * |w₀ p - w₀ q| ≤ (K₀ : ℝ) * dist p q := by
        calc
          |η q| * |w₀ p - w₀ q| ≤ 1 * ((K₀ : ℝ) * dist p q) :=
            mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _ = (K₀ : ℝ) * dist p q := one_mul _
      push_cast
      linarith
    · by_cases hq : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
      · rw [abs_sub_comm, dist_comm]
        have htri : |η q * w₀ q - η p * w₀ p| ≤
            |η q - η p| * |w₀ q| + |η p| * |w₀ q - w₀ p| := by
          have heq : η q * w₀ q - η p * w₀ p = (η q - η p) * w₀ q + η p * (w₀ q - w₀ p) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        have h1 : |η q - η p| ≤ (Lη : ℝ) * dist q p := by
          simpa only [Real.dist_eq] using hη_lip.dist_le_mul q p
        have h2 : |w₀ q - w₀ p| ≤ (K₀ : ℝ) * dist q p := by
          simpa only [Real.dist_eq] using hw₀_lip.dist_le_mul q p
        have h3 : |η p| ≤ 1 := by rw [abs_of_nonneg η.nonneg]; exact η.le_one
        have hmul1 : |η q - η p| * |w₀ q| ≤ ((Lη : ℝ) * (M₀ : ℝ)) * dist q p := by
          calc
            |η q - η p| * |w₀ q| ≤ ((Lη : ℝ) * dist q p) * (M₀ : ℝ) :=
              mul_le_mul h1 (hw₀_bdd q hq) (abs_nonneg _) (mul_nonneg Lη.coe_nonneg dist_nonneg)
            _ = ((Lη : ℝ) * (M₀ : ℝ)) * dist q p := by ring
        have hmul2 : |η p| * |w₀ q - w₀ p| ≤ (K₀ : ℝ) * dist q p := by
          calc
            |η p| * |w₀ q - w₀ p| ≤ 1 * ((K₀ : ℝ) * dist q p) :=
              mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
            _ = (K₀ : ℝ) * dist q p := one_mul _
        push_cast
        linarith
      · dsimp only [w_lip]
        rw [hη_zero_out p hp, hη_zero_out q hq, zero_mul, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  have hw_eq_w₀_ball : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      w_lip p = w₀ p := fun p hp => by
    dsimp only [w_lip]
    rw [η.one_of_mem_closedBall hp, one_mul]
  have hw_zero_O : ∀ p, g.G p ∈ O → w_lip p = 0 := fun p hpO => by
    dsimp only [w_lip]
    rw [hw₀_zero_O p hpO, mul_zero]
  -- `v x = w_lip (gradient φ x)` on `bulkOpen`.
  have hv_eq_bulk : ∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
      v x = w_lip (gradient φ x) := fun x hx => by
    have hx_union : ∃ l : Fin k, x ∈ componentRegion g.G g.Y l := by
      rcases hx with ⟨hx_int, hx_ntear⟩
      by_contra hnot
      push Not at hnot
      exact hx_ntear ⟨hx_int, fun h => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h; exact hnot l hl⟩
    obtain ⟨l, hx_l⟩ := hx_union
    have hgl := hStruct.gradient_on_componentRegion l x hx_l
    have hG_eq : g.G (gradient φ x) = x := hgl.2
    rw [hw_eq_w₀_ball _ (Metric.ball_subset_closedBall (hY_sub_ball l hgl.1))]
    have hnot : g.G (gradient φ x) ∉ tear g.Ω g.G g.Y \ O := by
      rw [hG_eq]
      exact fun h => hx.2 h.1
    change v x = g.affineLift O v (gradient φ x)
    rw [g.affineLift_eq_of_not_mem_tear_sdiff hO_open hZO hv_zero hnot
      (by rw [hG_eq]; exact subset_closure hx_l), hG_eq, hv_ext_eq_on l x hx_l]
  refine ⟨w_lip, Lη * M₀ + K₀, hw_lip_lip, hw_supp, hw_zero_O, hv_eq_bulk, ?_⟩
  -- Part 1: Bulk energy equality via `pullback_memLp_h1_and_bulkEnergy_eq`.
  obtain ⟨hv_mem', hv_h1', _, hbulk_eq⟩ :=
    pullback_memLp_h1_and_bulkEnergy_eq S hStruct hw_lip_lip hw_supp hv_eq_bulk
  have hbulk_match : bulkEnergy S hStruct (gradient w_lip) =
      ∫ x, ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
          ⟨hv_mem.toLp, hv_dom.1⟩ x,
        Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
          (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
            ⟨hv_mem.toLp, hv_dom.1⟩ x)⟫ ∂S.μ := by
    rw [← hbulk_eq]
  -- Part 2: Surface energy equality via Rademacher + `null_pushforward_of_volume_zero`.
  have hG_seg : ∀ x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y, ∀ t ∈ Icc (0 : ℝ) 1,
      g.G (g.jumpSegment x t) = x := fun x hx t ht => by
    have hxΩ : x ∈ S.Ω := interior_subset hx.1.1
    set S_act := activeClosures g.G g.Y x
    have hne : S_act.Nonempty := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
    set i := S_act.min' hne
    set j := S_act.max' hne
    have hi : x ∈ closure (componentRegion g.G g.Y i) := by
      have hm := S_act.min'_mem hne; simpa [S_act, i, activeClosures] using hm
    have hj : x ∈ closure (componentRegion g.G g.Y j) := by
      have hm := S_act.max'_mem hne; simpa [S_act, j, activeClosures] using hm
    have hseg_eq : g.jumpSegment x t = (1 - t) • g.gradPhiAt i hi + t • g.gradPhiAt j hj := by
      simp only [TearGeometry.jumpSegment, hx, ↓reduceDIte]; rfl
    have hG_eq_leg : ∀ p, g.G p = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc
        hJ.lam_pos p :=
      fun p => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hJ.lam_pos p
    have hsub_i : ∀ y ∈ S.Ω, φ x + ⟪g.gradPhiAt i hi, y - x⟫ ≤ φ y :=
      (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hJ.lam_pos
        hxΩ _).mpr ((hG_eq_leg _).symm.trans (g.G_gradPhiAt i hi))
    have hsub_j : ∀ y ∈ S.Ω, φ x + ⟪g.gradPhiAt j hj, y - x⟫ ≤ φ y :=
      (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hJ.lam_pos
        hxΩ _).mpr ((hG_eq_leg _).symm.trans (g.G_gradPhiAt j hj))
    rw [hG_eq_leg, hseg_eq]
    refine (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hJ.lam_pos
      hxΩ _).mp fun y hy => ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hsub_i y hy) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hsub_j y hy) ht.1
    linarith
  have hw_seg_formula :
      ∀ x (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y), ∀ t ∈ Icc (0 : ℝ) 1,
      let S_act := activeClosures g.G g.Y x
      have hne : S_act.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      w_lip (g.jumpSegment x t) =
        (1 - t) * extendFrom (componentRegion g.G g.Y (S_act.min' hne)) v x +
        t * extendFrom (componentRegion g.G g.Y (S_act.max' hne)) v x := by
    intro x hx t ht S_act hne
    set i := S_act.min' hne
    set j := S_act.max' hne
    have hi : x ∈ closure (componentRegion g.G g.Y i) := by
      have hm := S_act.min'_mem hne; simpa [S_act, i, activeClosures] using hm
    have hj : x ∈ closure (componentRegion g.G g.Y j) := by
      have hm := S_act.max'_mem hne; simpa [S_act, j, activeClosures] using hm
    have hij : i < j := by
      have h2 := g.two_closures_of_mem_tear x hx.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have hle_i_a : i ≤ a := Finset.min'_le S_act a ha
      have hle_i_b : i ≤ b := Finset.min'_le S_act b hb
      have hle_a_j : a ≤ j := Finset.le_max' S_act a ha
      have hle_b_j : b ≤ j := Finset.le_max' S_act b hb
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact lt_of_le_of_lt hle_i_a (lt_of_lt_of_le hlt hle_b_j)
      · exact lt_of_le_of_lt hle_i_b (lt_of_lt_of_le hlt hle_a_j)
    have hseg_eq : g.jumpSegment x t = (1 - t) • g.gradPhiAt i hi + t • g.gradPhiAt j hj := by
      simp only [TearGeometry.jumpSegment, hx, ↓reduceDIte]; rfl
    have hseg_in_ball : g.jumpSegment x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      have hpi : g.gradPhiAt i hi ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
        hY_sub_ball i (g.gradPhiAt_mem_Y i hi)
      have hpj : g.gradPhiAt j hj ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
        hY_sub_ball j (g.gradPhiAt_mem_Y j hj)
      have hconv := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R) hpi hpj
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [hseg_eq]
      exact Metric.ball_subset_closedBall hconv
    rw [hw_eq_w₀_ball _ hseg_in_ball]
    have hGx := hG_seg x hx t ht
    by_cases hxO : x ∈ O
    · rw [hw₀_zero_O _ (hGx.symm ▸ hxO), hv_ext_zero_O i x hi hxO, hv_ext_zero_O j x hj hxO]
      ring
    · have hp_mem : g.G (g.jumpSegment x t) ∈ tear g.Ω g.G g.Y \ O := by
        rw [hGx]; exact ⟨hx.1, hxO⟩
      have hi' : g.G (g.jumpSegment x t) ∈ closure (componentRegion g.G g.Y i) := hGx.symm ▸ hi
      have hj' : g.G (g.jumpSegment x t) ∈ closure (componentRegion g.G g.Y j) := hGx.symm ▸ hj
      have hseg' : g.jumpSegment x t =
          (1 - t) • g.gradPhiAt i hi' + t • g.gradPhiAt j hj' := by
        conv_lhs => rw [hseg_eq]
        congr 2
        · exact g.gradPhiAt_unique i hi' (g.gradPhiAt_mem_Y i hi) (by rw [g.G_gradPhiAt, hGx])
        · exact g.gradPhiAt_unique j hj' (g.gradPhiAt_mem_Y j hj) (by rw [g.G_gradPhiAt, hGx])
      have hform := g.affineLift_eq_of_mem_tear_sdiff (v := v) hZO hp_mem hij hi' hj' ht.1 hseg'
      simpa only [hGx] using hform
  -- Side traces of `hv_mem.toLp` match `extendFrom (componentRegion g.G g.Y ·) v`.
  have htrace_eq : ∀ x (hx : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y),
      let S_act := activeClosures g.G g.Y x
      have hne : S_act.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      g.traceJump hv_mem.toLp x =
        extendFrom (componentRegion g.G g.Y (S_act.max' hne)) v x -
        extendFrom (componentRegion g.G g.Y (S_act.min' hne)) v x := by
    intro x hx S_act hne
    have hae_comp : ∀ l, (hv_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (componentRegion g.G g.Y l)] extendFrom (componentRegion g.G g.Y l) v :=
      fun l => by
        have h1 : (hv_mem.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
            volume.restrict (componentRegion g.G g.Y l)] v :=
          ae_restrict_of_ae_restrict_of_subset
            ((hStruct.componentRegion_subset_interior l).trans interior_subset)
            (S.ae_μ_iff_ae_volume_Ω.mp hv_mem.coeFn_toLp)
        filter_upwards [h1, ae_restrict_mem (hStruct.isOpen_componentRegion l).measurableSet] with
          y hy hy_l
        rw [hy, hv_ext_eq_on l y hy_l]
    have hhi : x ∈ closure (componentRegion g.G g.Y (S_act.min' hne)) := by
      have hm := S_act.min'_mem hne; simpa [S_act, activeClosures] using hm
    have hhj : x ∈ closure (componentRegion g.G g.Y (S_act.max' hne)) := by
      have hm := S_act.max'_mem hne; simpa [S_act, activeClosures] using hm
    unfold TearGeometry.traceJump TearGeometry.tracePlus TearGeometry.traceMinus
    simp only [hx, ↓reduceDIte]
    have hplus : sideTrace (componentRegion g.G g.Y (S_act.max' hne)) hv_mem.toLp x =
        extendFrom (componentRegion g.G g.Y (S_act.max' hne)) v x := by
      rw [sideTrace_congr_ae (hae_comp (S_act.max' hne)) x]
      exact sideTrace_eq_of_continuousOn_closure (hStruct.isOpen_componentRegion _)
        (hv_ext_lip _).continuousOn hhj
    have hminus : sideTrace (componentRegion g.G g.Y (S_act.min' hne)) hv_mem.toLp x =
        extendFrom (componentRegion g.G g.Y (S_act.min' hne)) v x := by
      rw [sideTrace_congr_ae (hae_comp (S_act.min' hne)) x]
      exact sideTrace_eq_of_continuousOn_closure (hStruct.isOpen_componentRegion _)
        (hv_ext_lip _).continuousOn hhi
    rw [hplus, hminus]
  -- Apply Rademacher + `null_pushforward_of_volume_zero` to differentiate along `g.jumpSegment`.
  set E_nd : Set (EuclideanSpace ℝ (Fin d)) := { p | ¬ DifferentiableAt ℝ w_lip p }
  have hE_null : volume E_nd = 0 := ae_iff.mp hw_lip_lip.ae_differentiableAt
  have hLiftedPhiA : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ),
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ →
      let R := moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont
        ((hφ.convexOn hY hν).subset (Set.subset_univ _) S.convex_Ω)
      let G := gradient (legendreConj S.Ω φ)
      liftedHessianPairing R ψ =
        ∫ p : EuclideanSpace ℝ (Fin d),
          frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume :=
    fun ψ h1 h2 h3 => lem_lifted_hessian_phi_a S hJ.lam_pos hφ_sc hφ_cont ψ h1 h2 h3
  have hLiftedPhiB := fun ψ h1 h2 h3 =>
    lem_lifted_hessian_phi_b_of_struct hd S hY hν hφ hJ hStruct ψ h1 h2 h3
  obtain ⟨_, hpush_surf⟩ :=
    null_pushforward_of_volume_zero hd S hY hν hφ hJ hStruct hLiftedPhiA hLiftedPhiB hE_null
  have htear_meas : MeasurableSet (tear g.Ω g.G g.Y) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hae_reg : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (tear g.Ω g.G g.Y)), x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := by
    have hj0 : ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (tear g.Ω g.G g.Y))
        (junctions g.Ω g.G g.Y) = 0 :=
      le_antisymm
        ((Measure.restrict_apply_le _ _).trans (hStruct.hausdorff_junctions_eq_zero hd).le)
        zero_le
    have hae_nj : ∀ᵐ x ∂((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (tear g.Ω g.G g.Y)), x ∉ junctions g.Ω g.G g.Y :=
      ae_iff.mpr (by simpa using hj0)
    filter_upwards [ae_restrict_mem htear_meas, hae_nj] with x hx hnj
    exact ⟨hx, hnj⟩
  have hsurf_match : surfEnergy S hStruct (gradient w_lip) =
      ∫ x in tear g.Ω g.G g.Y,
        S.ρ x * g.traceJump hv_mem.toLp x * g.traceJump hv_mem.toLp x / ‖g.jumpGradPhi x‖
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    unfold surfEnergy
    refine integral_congr_ae ?_
    filter_upwards [hae_reg, hpush_surf] with x hx hxt
    have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
      have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
      have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h0,
        ae_restrict_of_ae h1] with t ht ht0 ht1
      exact ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
    have hae_val : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        S.ρ x * ‖g.jumpGradPhi x‖ *
          ⟪gradient w_lip (g.jumpSegment x t), g.tearNormal x⟫ ^ 2 =
        S.ρ x * g.traceJump hv_mem.toLp x * g.traceJump hv_mem.toLp x / ‖g.jumpGradPhi x‖ := by
      filter_upwards [hIoo_ae, hxt] with t ht hdiff
      have hdiff_at : DifferentiableAt ℝ w_lip (g.jumpSegment x t) := by
        simpa [E_nd] using hdiff
      set S_act := activeClosures g.G g.Y x
      have hne : S_act.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx.1))
      set i := S_act.min' hne
      set j := S_act.max' hne
      have hi : x ∈ closure (componentRegion g.G g.Y i) := by
        have hm := S_act.min'_mem hne; simpa [S_act, i, activeClosures] using hm
      have hj : x ∈ closure (componentRegion g.G g.Y j) := by
        have hm := S_act.max'_mem hne; simpa [S_act, j, activeClosures] using hm
      have hij : i < j := by
        have h2 := g.two_closures_of_mem_tear x hx.1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact lt_of_le_of_lt (Finset.min'_le S_act a ha)
            (lt_of_lt_of_le hlt (Finset.le_max' S_act b hb))
        · exact lt_of_le_of_lt (Finset.min'_le S_act b hb)
            (lt_of_lt_of_le hlt (Finset.le_max' S_act a ha))
      have hseg_deriv : HasDerivAt (fun s : ℝ => g.jumpSegment x s) (g.jumpGradPhi x) t := by
        have hfun : (fun s : ℝ => g.jumpSegment x s) =
            fun s => (1 - s) • g.gradPhiAt i hi + s • g.gradPhiAt j hj :=
          funext fun s => by simp only [TearGeometry.jumpSegment, hx, ↓reduceDIte]; rfl
        rw [hfun, g.jumpGradPhi_eq hx hij hi hj]
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) • g.gradPhiAt i hi)
            ((-1 : ℝ) • g.gradPhiAt i hi) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (g.gradPhiAt i hi) |>
            fun h => by simpa using h
        have h2 : HasDerivAt (fun s : ℝ => s • g.gradPhiAt j hj)
            ((1 : ℝ) • g.gradPhiAt j hj) t :=
          (hasDerivAt_id t).smul_const (g.gradPhiAt j hj)
        have h3 := h1.add h2
        convert h3 using 1
        simp only [neg_one_smul, one_smul]
        abel
      have hd1 : HasDerivAt (fun s : ℝ => w_lip (g.jumpSegment x s))
          ⟪gradient w_lip (g.jumpSegment x t), g.jumpGradPhi x⟫ t :=
        hdiff_at.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hseg_deriv
      have hd2 : HasDerivAt (fun s : ℝ => w_lip (g.jumpSegment x s))
          (g.traceJump hv_mem.toLp x) t := by
        have hlin : HasDerivAt (fun s : ℝ =>
            (1 - s) * extendFrom (componentRegion g.G g.Y i) v x +
            s * extendFrom (componentRegion g.G g.Y j) v x)
            (extendFrom (componentRegion g.G g.Y j) v x -
              extendFrom (componentRegion g.G g.Y i) v x) t := by
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * extendFrom (componentRegion g.G g.Y i) v x)
              ((-1 : ℝ) * extendFrom (componentRegion g.G g.Y i) v x) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const _) |>
              fun h => by simpa using h
          have h2 : HasDerivAt (fun s : ℝ => s * extendFrom (componentRegion g.G g.Y j) v x)
              ((1 : ℝ) * extendFrom (componentRegion g.G g.Y j) v x) t :=
            (hasDerivAt_id t).mul_const _
          convert h1.add h2 using 1
          ring
        rw [htrace_eq x hx]
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hw_seg_formula x hx s ⟨hs.1.le, hs.2.le⟩
      have huniq : ⟪gradient w_lip (g.jumpSegment x t), g.jumpGradPhi x⟫ =
          g.traceJump hv_mem.toLp x := hd1.unique hd2
      have hnorm_pos : 0 < ‖g.jumpGradPhi x‖ := g.norm_jumpGradPhi_pos hx
      have hinner_n : ⟪gradient w_lip (g.jumpSegment x t), g.tearNormal x⟫ =
          g.traceJump hv_mem.toLp x / ‖g.jumpGradPhi x‖ := by
        unfold TearGeometry.tearNormal
        rw [real_inner_smul_right, huniq, div_eq_inv_mul]
      rw [hinner_n]
      field_simp [hnorm_pos.ne']
    rw [integral_congr_ae hae_val, setIntegral_const, smul_eq_mul]
    have hvol : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by simp [Real.volume_Icc]
    simp only [Measure.real, hvol, one_mul]
  rw [hbulk_match, hsurf_match]
  rfl

/-- Step B2: given `v ∈ D(Q)` Lipschitz on each `Ω_l` and vanishing on `O ∩ Ω_l`, find a smooth
compactly supported target function `ψ` vanishing on `G⁻¹(O')` (`O' ⊇ ∂Σ` open) whose pullback is
arbitrarily close to `v` in `L²(μ)` and whose bulk + surface energy is close to `Q(v)`. -/
private lemma exists_smooth_target_approx_of_lipschitz_cutoff {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d) {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O)
    (hZO : junctions hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ∪
      tearBoundary hStruct.toTearGeometry.Ω hStruct.toTearGeometry.G hStruct.toTearGeometry.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : MemLp v 2 S.μ)
    (hv_dom : hv_mem.toLp ∈ (jumpQuadraticForm hd S hStruct).domain)
    (hv_lip : ∀ l, ∃ L : ℝ≥0, LipschitzOnWith L v
      (componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l))
    (hv_zero : ∀ l, ∀ x ∈ O ∩
      componentRegion hStruct.toTearGeometry.G hStruct.toTearGeometry.Y l, v x = 0)
    {η : ℝ} (hη : 0 < η) :
    let g := hStruct.toTearGeometry
    let Q := jumpQuadraticForm hd S hStruct
    ∃ (O' : Set (EuclideanSpace ℝ (Fin d))) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
      (hu_mem : MemLp (g.targetPullback ψ) 2 S.μ),
      IsOpen O' ∧ tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ O' ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ p, gradient (legendreConj S.Ω φ) p ∈ O' → ψ p = 0) ∧
      ‖hu_mem.toLp - hv_mem.toLp‖ < η ∧
      |bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ) -
        Q.form ⟨hv_mem.toLp, hv_dom⟩| < η := by
  classical
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  set Q := jumpQuadraticForm hd S hStruct
  obtain ⟨w_lip, Lw, hw_lip, hw_supp, hw_zero_O, hv_eq_bulk, hw_energy_eq⟩ :=
    affineLift_cutoff_energy_eq hd S hY hν hφ hJ hStruct hO_open hZO hv_mem hv_dom hv_lip hv_zero
  -- Shrink `O` around compact `tearBoundary` to an open `O'` with positive margin `r₀ / 2`.
  set TB := tearBoundary g.Ω g.G g.Y
  have hTB_sub_O : TB ⊆ O := fun x hx => hZO (Or.inr hx)
  have hTB_comp : IsCompact TB :=
    S.isCompact_Ω.of_isClosed_subset (isClosed_closure.inter isClosed_frontier)
      (fun x hx => S.isCompact_Ω.isClosed.closure_eq ▸ frontier_subset_closure hx.2)
  have hex_O' : ∃ (O' : Set (EuclideanSpace ℝ (Fin d))) (r₀ : ℝ),
      IsOpen O' ∧ TB ⊆ O' ∧ 0 < r₀ ∧
      ∀ x ∈ O', ∀ y, dist y x < r₀ → y ∈ O := by
    by_cases hTB_ne : TB.Nonempty
    · by_cases hOc_ne : (Oᶜ).Nonempty
      · obtain ⟨x₀, hx₀_TB, hx₀_min⟩ := hTB_comp.exists_isMinOn hTB_ne
          (Metric.continuous_infDist_pt (Oᶜ)).continuousOn
        have hr_pos : 0 < Metric.infDist x₀ (Oᶜ) :=
          (hO_open.isClosed_compl.notMem_iff_infDist_pos hOc_ne).mp
            (fun h => h (hTB_sub_O hx₀_TB))
        set r₀ : ℝ := Metric.infDist x₀ (Oᶜ) / 2
        refine ⟨{ x | Metric.infDist x TB < r₀ }, r₀,
          isOpen_lt (Metric.continuous_infDist_pt TB) continuous_const,
          fun x hx => by simp [Metric.infDist_zero_of_mem hx, r₀, hr_pos],
          half_pos hr_pos, fun x hx y hyx => ?_⟩
        obtain ⟨z, hz_TB, hxz⟩ := (Metric.infDist_lt_iff hTB_ne).mp hx
        have hle : Metric.infDist x₀ (Oᶜ) ≤ Metric.infDist z (Oᶜ) := hx₀_min hz_TB
        by_contra hy_notO
        have h1 : Metric.infDist z (Oᶜ) ≤ dist z y := Metric.infDist_le_dist_of_mem hy_notO
        have h2 : dist z y ≤ dist z x + dist x y := dist_triangle z x y
        rw [dist_comm z x, dist_comm x y] at h2
        dsimp only [r₀] at hxz hyx
        linarith
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc_ne
        exact ⟨Set.univ, 1, isOpen_univ, Set.subset_univ _, zero_lt_one,
          fun _ _ y _ => hOc_ne ▸ Set.mem_univ y⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hTB_ne
      exact ⟨∅, 1, isOpen_empty, hTB_ne ▸ Set.Subset.refl _, zero_lt_one,
        fun _ hx => False.elim hx⟩
  obtain ⟨O', r₀, hO'_open, hTB_O', hr₀_pos, hO'_margin⟩ := hex_O'
  -- Mollify `w_lip` via `ext_mollify_lipschitz`.
  obtain ⟨ψ_eps, hψ_sm, hψ_unif, hψ_zero_ball, _, hψ_L2⟩ := ext_mollify_lipschitz hw_lip hw_supp
  -- Sequence `ε n = (lam * r₀ / 2) / (n + 1)` tending to `0⁺`.
  let eps : ℕ → ℝ := fun n => (lam * r₀ / 2) / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by
    have := hJ.lam_pos; positivity
  have heps_lt : ∀ n, eps n < lam * r₀ := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < lam * r₀ := mul_pos hJ.lam_pos hr₀_pos
    have hle : eps n ≤ lam * r₀ / 2 := div_le_self (by positivity) h1
    linarith
  have heps_tend : Tendsto eps atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall heps_pos)
    have h1 : Tendsto (fun n : ℕ => (lam * r₀ / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := lam * r₀ / 2)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.congr fun n => by dsimp only [eps]; ring
  -- `ψ_eps (eps n)` vanishes on `G⁻¹(O')`.
  have hψ_zero_O' : ∀ n p, gradient (legendreConj S.Ω φ) p ∈ O' → ψ_eps (eps n) p = 0 :=
    fun n p hpO' => by
      refine hψ_zero_ball (eps n) (heps_pos n) p fun q hq => hw_zero_O q ?_
      refine hO'_margin (g.G p) hpO' (g.G q) ?_
      have hlip_G := hStruct.lipschitz_G.dist_le_mul q p
      have hqp : dist q p < eps n := Metric.mem_ball.mp hq
      calc
        dist (g.G q) (g.G p) ≤ lam⁻¹ * dist q p := hlip_G
        _ < lam⁻¹ * (lam * r₀) :=
            mul_lt_mul_of_pos_left (hqp.trans (heps_lt n)) (inv_pos.mpr hJ.lam_pos)
        _ = r₀ := by field_simp [hJ.lam_pos.ne']
  -- Apply `tendsto_bulk_add_surface_of_L2_tendsto` to `a_n n = gradient (ψ_eps (eps n))`.
  have han_cont : ∀ n, Continuous (gradient (ψ_eps (eps n))) := fun n =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hψ_sm (eps n) (heps_pos n)).1.continuous_fderiv (by simp))
  have han_supp : ∀ n, HasCompactSupport (gradient (ψ_eps (eps n))) := fun n =>
    HasCompactSupport.of_support_subset_isCompact (hψ_sm (eps n) (heps_pos n)).2 fun p hp => by
      by_contra hnot
      have hev : ψ_eps (eps n) =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      exact hp (by simp [gradient, hev.fderiv_eq])
  have ha_meas : Measurable (gradient w_lip) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ w_lip)
  have ha_bdd : ∀ p, ‖gradient w_lip p‖ ≤ (Lw : ℝ) := fun p => by
    have h1 : ‖fderiv ℝ w_lip p‖ ≤ (Lw : ℝ) := by
      by_cases hd_w : DifferentiableAt ℝ w_lip p
      · refine ContinuousLinearMap.opNorm_le_bound _ Lw.coe_nonneg fun z => ?_
        have hderiv : HasDerivAt (fun t : ℝ => w_lip (p + t • z)) (fderiv ℝ w_lip p z) 0 := by
          have hline : HasDerivAt (fun t : ℝ => p + t • z) z 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
          have hfd0 : HasFDerivAt w_lip (fderiv ℝ w_lip p) (p + (0 : ℝ) • z) := by
            simpa using hd_w.hasFDerivAt
          exact hfd0.comp_hasDerivAt 0 hline
        have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (w_lip (p + t • z) - w_lip p)‖) (𝓝[>] 0)
            (𝓝 ‖fderiv ℝ w_lip p z‖) := by
          have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
            nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne'
          have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left hmono
          simpa only [zero_add, zero_smul, add_zero] using hslope.norm
        refine le_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), Real.norm_eq_abs,
          ← Real.dist_eq]
        have hlip := hw_lip.dist_le_mul (p + t • z) p
        have hdist : dist (p + t • z) p = t * ‖z‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        rw [hdist] at hlip
        have hmul := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht_pos.le)
        refine hmul.trans_eq ?_
        field_simp [ht_pos.ne']
      · rw [fderiv_zero_of_not_differentiableAt hd_w, norm_zero]; exact Lw.coe_nonneg
    simpa [gradient] using h1
  have ha_supp : HasCompactSupport (gradient w_lip) :=
    HasCompactSupport.of_support_subset_isCompact hw_supp fun p hp => by
      by_contra hnot
      have hev : w_lip =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isClosed_tsupport w_lip).isOpen_compl.mem_nhds hnot] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      exact hp (by simp [gradient, hev.fderiv_eq])
  have ha_mem : MemLp (gradient w_lip) 2 volume := by
    have hdom : MemLp ((tsupport (gradient w_lip)).indicator (fun _ => (Lw : ℝ))) 2 volume :=
      memLp_indicator_const (2 : ℝ≥0∞) isClosed_closure.measurableSet.nullMeasurableSet
        (Lw : ℝ) (Or.inr (ha_supp.measure_lt_top (μ := volume)).ne)
    refine hdom.mono' ha_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport (gradient w_lip)
    · rw [Set.indicator_of_mem hp]; exact ha_bdd p
    · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp, norm_zero]
  obtain ⟨idx, hidx_strict, hE_lim⟩ :=
    tendsto_bulk_add_surface_of_L2_tendsto hd S hY hν hφ hJ hStruct han_cont han_supp ha_meas
      Lw.coe_nonneg ha_bdd ha_mem (hψ_L2.comp heps_tend)
  rw [hw_energy_eq] at hE_lim
  -- Choose `j` large enough so BOTH `Lw * eps (idx j) < η` AND `|E_j - Q(v)| < η`.
  have hev_E : ∀ᶠ j in atTop,
      |bulkEnergy S hStruct (gradient (ψ_eps (eps (idx j)))) +
        surfEnergy S hStruct (gradient (ψ_eps (eps (idx j)))) -
        Q.form ⟨hv_mem.toLp, hv_dom⟩| < η := by
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hE_lim η hη
    exact eventually_atTop.mpr ⟨J₁, fun j hj => by simpa [Real.dist_eq] using hJ₁ j hj⟩
  have hev_L2 : ∀ᶠ j in atTop, (Lw : ℝ) * eps (idx j) < η := by
    have h0 : Tendsto (fun j => (Lw : ℝ) * eps (idx j)) atTop (𝓝 0) := by
      have h1 := (tendsto_nhds_of_tendsto_nhdsWithin heps_tend).comp hidx_strict.tendsto_atTop
      simpa [mul_zero] using (tendsto_const_nhds (x := (Lw : ℝ))).mul h1
    obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp h0 η hη
    exact eventually_atTop.mpr ⟨J₂, fun j hj => by
      have hlt := hJ₂ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg Lw.coe_nonneg (heps_pos _).le)] at hlt
      exact hlt⟩
  obtain ⟨j, hjE, hjL2⟩ := (hev_E.and hev_L2).exists
  set ψ := ψ_eps (eps (idx j))
  obtain ⟨hψ_diff, hψ_supp⟩ := hψ_sm (eps (idx j)) (heps_pos (idx j))
  obtain ⟨Lψ, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_supp hψ_diff (by simp)
  have hu_eq_bulk : ∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
      g.targetPullback ψ x = ψ (gradient φ x) := fun x hx => by
    have hx_union : ∃ l : Fin k, x ∈ componentRegion g.G g.Y l := by
      rcases hx with ⟨hx_int, hx_ntear⟩
      by_contra hnot
      push Not at hnot
      exact hx_ntear ⟨hx_int, fun h => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h; exact hnot l hl⟩
    obtain ⟨l, hx_l⟩ := hx_union
    have hgl := hStruct.gradient_on_componentRegion l x hx_l
    rw [g.targetPullback_eq_of_mem_componentRegion ψ hx_l (subset_closure hx_l)]
    congr 1
    exact (g.gradPhiAt_unique l (subset_closure hx_l) hgl.1 hgl.2).symm
  obtain ⟨hu_mem, _, _, _⟩ :=
    pullback_memLp_h1_and_bulkEnergy_eq S hStruct hψ_lip hψ_supp hu_eq_bulk
  -- `‖hu_mem.toLp - hv_mem.toLp‖ ≤ Lw * eps (idx j) < η`.
  have hL2_le : ‖hu_mem.toLp - hv_mem.toLp‖ ≤ (Lw : ℝ) * eps (idx j) := by
    have hsq : ‖hu_mem.toLp - hv_mem.toLp‖ ^ 2 ≤ ((Lw : ℝ) * eps (idx j)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hconst : ((Lw : ℝ) * eps (idx j)) ^ 2 =
          ∫ _ : EuclideanSpace ℝ (Fin d), ((Lw : ℝ) * eps (idx j)) ^ 2 ∂S.μ := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hconst]
      refine integral_mono_ae (memLp_integrable_inner (Lp.memLp _) (Lp.memLp _))
        (integrable_const _) ?_
      have hae_bulk : ∀ᵐ x ∂S.μ, x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))) := by
        refine S.ae_μ_iff_ae_volume_Ω.mpr ?_
        rw [← hStruct.volume_restrict_bulkOpen_eq]
        exact ae_restrict_mem hStruct.isOpen_bulk.measurableSet
      filter_upwards [hae_bulk, Lp.coeFn_sub hu_mem.toLp hv_mem.toLp, hu_mem.coeFn_toLp,
        hv_mem.coeFn_toLp] with x hx hsub hu hv
      rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, hu, hv, hu_eq_bulk x hx,
        hv_eq_bulk x hx, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_unif (eps (idx j)) (heps_pos _) (gradient φ x)) 2
    have hnn : 0 ≤ (Lw : ℝ) * eps (idx j) := mul_nonneg Lw.coe_nonneg (heps_pos _).le
    nlinarith [norm_nonneg (hu_mem.toLp - hv_mem.toLp)]
  exact ⟨O', ψ, hu_mem, hO'_open, hTB_O', hψ_diff, hψ_supp, hψ_zero_O' (idx j),
    hL2_le.trans_lt hjL2, hjE⟩

/-- **Lemma 5.4 (b) (`lem:jump-recovery:b`, `sections/discontinuoustransport.tex:332`),
parameterized by `JumpStructureProps`.** -/
theorem lem_jump_recovery_b_of_struct {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (u : (jumpQuadraticForm hd S hStruct).domain) :
    letI : NeZero d := ⟨by omega⟩
    let Q := jumpQuadraticForm hd S hStruct
    ∃ s : ∀ m, WeightedVec (T m).m (T m).m_pos,
      IsRecoverySeq
        (fun m => cellReconstruction S (T m) (w m) (hw m))
        (fun m => graphOp S (T m) (w m))
        Q u s := by
  intro Q
  have : NeZero d := ⟨by omega⟩
  set g := hStruct.toTearGeometry
  refine exists_recoverySeq_of_approx
    (fun m => cellReconstruction S (T m) (w m) (hw m))
    (fun m => graphOp S (T m) (w m))
    (fun m v => (graphOp_isPositive S (T m) (w m)).2 v)
    Q u ?_ ?_
  · -- Liminf lower bound from `lem_jump_lower_of_struct_liminf`.
    intro s hs_lim
    have hweak : Tendsto
        (fun m => toWeakSpace ℝ (Lp ℝ 2 S.μ) (cellReconstruction S (T m) (w m) (hw m) (s m)))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 S.μ) (u : Lp ℝ 2 S.μ))) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ 2 S.μ)).continuous.tendsto (u : Lp ℝ 2 S.μ)).comp hs_lim
    exact (lem_jump_lower_of_struct_liminf hd S hY T w hw hν hH2 hφ hStruct s u.1 hweak).2
  · -- Approximation by smooth target pullbacks via `lem_jump_dense_of_struct` + Part (a).
    intro j
    set δ : ℝ := 1 / ((j : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨v_seq, O_seq, hv_mem_seq, hv_dom_seq, hO_seq, hv_lip_seq, hv_zero_seq, hdense⟩ :=
      lem_jump_dense_of_struct hd S hStruct hJ.isBoundedLipschitz_interior_Y u
    -- From `‖v_n - u‖² + Q(v_n - u) → 0`, deduce `‖v_n - u‖ → 0` and `Q(v_n) → Q(u)`.
    have hL2_seq : Tendsto (fun n => ‖(hv_mem_seq n).toLp - (u : Lp ℝ 2 S.μ)‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => ‖(hv_mem_seq n).toLp - (u : Lp ℝ 2 S.μ)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ => sq_nonneg _)
          (fun n => le_add_of_nonneg_right (Q.nonneg _)) hdense
      have h1 := hsq.sqrt
      rw [Real.sqrt_zero] at h1
      exact h1.congr fun n => Real.sqrt_sq (norm_nonneg _)
    have hform_seq : Tendsto (fun n => Q.form ⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩)
        atTop (𝓝 (Q.form u)) := by
      let vn_fd : ℕ → FormDomain Q := fun n => ⟨⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩⟩
      let u_fd : FormDomain Q := ⟨u⟩
      have hfd_lim : Tendsto vn_fd atTop (𝓝 u_fd) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have hsq_eq : ∀ n, ‖vn_fd n - u_fd‖ ^ 2 =
            ‖(hv_mem_seq n).toLp - (u : Lp ℝ 2 S.μ)‖ ^ 2 +
              Q.form (⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩ - u) := fun n => by
          have hval : (vn_fd n - u_fd).val = ⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩ - u := by
            rw [sub_eq_add_neg, sub_eq_add_neg]
            rfl
          rw [FormDomain.norm_sq (vn_fd n - u_fd), hval, Submodule.coe_sub]
        have hsq : Tendsto (fun n => ‖vn_fd n - u_fd‖ ^ 2) atTop (𝓝 0) :=
          hdense.congr fun n => (hsq_eq n).symm
        have h1 := hsq.sqrt
        rw [Real.sqrt_zero] at h1
        exact h1.congr fun n => Real.sqrt_sq (norm_nonneg _)
      have h1 : Tendsto (fun n => ‖vn_fd n‖ ^ 2) atTop (𝓝 (‖u_fd‖ ^ 2)) :=
        (hfd_lim.norm).pow 2
      have h2 : Tendsto (fun n => ‖(hv_mem_seq n).toLp‖ ^ 2) atTop (𝓝 (‖(u : Lp ℝ 2 S.μ)‖ ^ 2)) :=
        ((tendsto_iff_norm_sub_tendsto_zero.mpr hL2_seq).norm).pow 2
      have hsub := h1.sub h2
      have hu_eq : ‖u_fd‖ ^ 2 - ‖(u : Lp ℝ 2 S.μ)‖ ^ 2 = Q.form u := by
        rw [FormDomain.norm_sq u_fd]; ring
      rw [hu_eq] at hsub
      exact hsub.congr fun n => by rw [FormDomain.norm_sq (vn_fd n)]; ring
    have hev_L2 : ∀ᶠ n in atTop, ‖(hv_mem_seq n).toLp - (u : Lp ℝ 2 S.μ)‖ < δ / 2 := by
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL2_seq (δ / 2) (half_pos hδ)
      exact eventually_atTop.mpr ⟨N₁, fun n hn => by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₁ n hn⟩
    have hev_Q : ∀ᶠ n in atTop,
        |Q.form ⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩ - Q.form u| < δ / 2 := by
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hform_seq (δ / 2) (half_pos hδ)
      exact eventually_atTop.mpr ⟨N₂, fun n hn => by simpa [Real.dist_eq] using hN₂ n hn⟩
    obtain ⟨n, hn_L2, hn_Q⟩ := (hev_L2.and hev_Q).exists
    -- Apply Step B2 to `(v_seq n, O_seq n)` with tolerance `δ / 2`.
    obtain ⟨O', ψ, hu_mem', hO'_open, hTB_O', hψ_diff, hψ_supp, hψ_zero, hL2_ψ, hE_ψ⟩ :=
      exists_smooth_target_approx_of_lipschitz_cutoff hd S hY hν hφ hJ hStruct
        (hO_seq n).1 (hO_seq n).2 (hv_mem_seq n) (hv_dom_seq n) (hv_lip_seq n) (hv_zero_seq n)
        (half_pos hδ)
    -- Apply Part (a) (`lem_jump_recovery_a_of_struct`) to `(O', ψ)`.
    obtain ⟨hu_mem, hu_h1, hrec_lim, hrec_limsup⟩ :=
      lem_jump_recovery_a_of_struct hd S hY T w hw hν hH2 hφ hJ hStruct
        hO'_open hTB_O' hψ_diff hψ_supp hψ_zero
    -- Identify the bulk integral in Part (a) with `bulkEnergy S hStruct (gradient ψ)`.
    obtain ⟨Lψ, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_supp hψ_diff (by simp)
    have hu_eq_bulk : ∀ x ∈ (hStruct.bulkOpen : Set (EuclideanSpace ℝ (Fin d))),
        g.targetPullback ψ x = ψ (gradient φ x) := fun x hx => by
      have hx_union : ∃ l : Fin k, x ∈ componentRegion g.G g.Y l := by
        rcases hx with ⟨hx_int, hx_ntear⟩
        by_contra hnot
        push Not at hnot
        exact hx_ntear ⟨hx_int, fun h => by
          obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h; exact hnot l hl⟩
      obtain ⟨l, hx_l⟩ := hx_union
      have hgl := hStruct.gradient_on_componentRegion l x hx_l
      rw [g.targetPullback_eq_of_mem_componentRegion ψ hx_l (subset_closure hx_l)]
      congr 1
      exact (g.gradPhiAt_unique l (subset_closure hx_l) hgl.1 hgl.2).symm
    obtain ⟨_, _, _, hbulk_eq⟩ :=
      pullback_memLp_h1_and_bulkEnergy_eq S hStruct hψ_lip hψ_supp hu_eq_bulk
    rw [hbulk_eq] at hrec_limsup
    have htoLp_eq : hu_mem.toLp = hu_mem'.toLp :=
      Lp.ext (hu_mem.coeFn_toLp.trans hu_mem'.coeFn_toLp.symm)
    let v_disc_j : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
      ⟨fun i =>
        by
          classical
          exact if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
            ψ ((T m).z i)
          else
            g.targetPullback ψ (pulledBackSeed S.Ω φ ((T m).z i))⟩
    refine ⟨hu_mem.toLp, bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ),
      v_disc_j, ?_, ?_, hrec_lim, hrec_limsup⟩
    · rw [htoLp_eq]
      calc
        ‖hu_mem'.toLp - (u : Lp ℝ 2 S.μ)‖
            = ‖(hu_mem'.toLp - (hv_mem_seq n).toLp) + ((hv_mem_seq n).toLp - u.1)‖ := by
              congr 1; abel
        _ ≤ ‖hu_mem'.toLp - (hv_mem_seq n).toLp‖ + ‖(hv_mem_seq n).toLp - u.1‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hL2_ψ hn_L2
        _ = δ := add_halves δ
    · have htri : |bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ) -
          Q.form u| ≤
          |bulkEnergy S hStruct (gradient ψ) + surfEnergy S hStruct (gradient ψ) -
            Q.form ⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩| +
          |Q.form ⟨(hv_mem_seq n).toLp, hv_dom_seq n⟩ - Q.form u| := abs_sub_le _ _ _
      linarith

end JumpRecoveryB

/-! ## Section 5: Main Lemma 5.4 Theorems -/

section MainTheorems

/-- **Lemma 5.4 (a) (`lem:jump-recovery:a`, `sections/discontinuoustransport.tex:325-331`):**
for any smooth compactly supported target function `ψ ∈ C_c^∞(ℝ^d)` vanishing on `G⁻¹(O)` with
open `O ⊇ ∂Σ`, setting `u = g.targetPullback ψ` and `v_m^i = ψ(z_m^i)` for `x_m^i ∈ int Ω` and
`u(x_m^i)` for `x_m^i ∈ ∂Ω`, we have `I_m v_m → u` in `L²(μ)` and
`limsup Q_m(v_m) ≤ ∫_{Ω \ Σ} ∇u · H⁻¹ ∇u dμ +
  ∫_Σ ∫_0^1 ρ |[∇φ]| (∇ψ(σ(x,t)) · n)² dt dH^{d-1}`. -/
theorem lem_jump_recovery_a {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO_open : IsOpen O)
    (hO_sub : tearBoundary S.Ω (gradient (legendreConj S.Ω φ)) Y_comp ⊆ O)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_diff : ContDiff ℝ ∞ ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hψ_zero : ∀ p, gradient (legendreConj S.Ω φ) p ∈ O → ψ p = 0) :
    letI : NeZero d := ⟨by omega⟩
    let hStruct := lem_jump_structure hd S hY hν hφ hJ
    let g := hStruct.toTearGeometry
    let u_fun := g.targetPullback ψ
    let v_disc : ∀ m, WeightedVec (T m).m (T m).m_pos := fun m =>
      ⟨fun i =>
        by
          classical
          exact if pulledBackSeed S.Ω φ ((T m).z i) ∈ interior S.Ω then
            ψ ((T m).z i)
          else
            u_fun (pulledBackSeed S.Ω φ ((T m).z i))⟩
    ∃ (hu_mem : MemLp u_fun 2 S.μ)
      (hu_h1 : hu_mem.toLp ∈ sobolevH1On S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq),
      Tendsto (fun m => cellReconstruction S (T m) (w m) (hw m) (v_disc m))
        atTop (𝓝 hu_mem.toLp) ∧
      limsup (fun m => ENNReal.ofReal (graphEnergy S (T m) (w m) (v_disc m))) atTop ≤
        ENNReal.ofReal
          ((∫ x, ⟪weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
              ⟨hu_mem.toLp, hu_h1⟩ x,
            Matrix.toEuclideanLin (hessianMatrix φ x)⁻¹
              (weakGradOn S hStruct.bulkOpen hStruct.volume_restrict_bulkOpen_eq
                ⟨hu_mem.toLp, hu_h1⟩ x)⟫ ∂S.μ) +
           (∫ x in tear g.Ω g.G g.Y,
              ∫ t in Icc (0 : ℝ) 1,
                S.ρ x * ‖g.jumpGradPhi x‖ *
                  ⟪gradient ψ (g.jumpSegment x t), g.tearNormal x⟫ ^ 2
              ∂volume
              ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))))) :=
  lem_jump_recovery_a_of_struct hd S hY T w hw hν hH2 hφ hJ
    (lem_jump_structure hd S hY hν hφ hJ) hO_open hO_sub hψ_diff hψ_supp hψ_zero

/-- **Lemma 5.4 (b) (`lem:jump-recovery:b`, `sections/discontinuoustransport.tex:332`):**
Every `u ∈ D(Q)` admits a recovery sequence `s_m` (`I_m s_m → u` in `L²(μ)` and
`Q_m(s_m) → Q(u)`), constructed via `lem_jump_dense`, Phase 1's `jump_lift_lipschitz`,
`lem_lifted_hessian`, `lem_lifted_hessian_phi`, `lem_jump_recovery_a`, and `lem_jump_lower`. -/
theorem lem_jump_recovery_b {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    (T : ℕ → DiscreteTarget d Y)
    (w : ∀ m, Fin (T m).n → ℝ)
    (hw : ∀ m, IsDiscreteKantorovichPotential S (T m) (w m))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    (hH2 : Tendsto (fun m => (T m).measure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (u : (jumpQuadraticForm hd S (lem_jump_structure hd S hY hν hφ hJ)).domain) :
    letI : NeZero d := ⟨by omega⟩
    let Q := jumpQuadraticForm hd S (lem_jump_structure hd S hY hν hφ hJ)
    ∃ s : ∀ m, WeightedVec (T m).m (T m).m_pos,
      IsRecoverySeq
        (fun m => cellReconstruction S (T m) (w m) (hw m))
        (fun m => graphOp S (T m) (w m))
        Q u s :=
  lem_jump_recovery_b_of_struct hd S hY T w hw hν hH2 hφ hJ
    (lem_jump_structure hd S hY hν hφ hJ) u

end MainTheorems

end LaguerreLaplacian

end
