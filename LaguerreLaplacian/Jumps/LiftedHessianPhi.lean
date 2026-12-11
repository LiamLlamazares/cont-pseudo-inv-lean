/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import LaguerreLaplacian.Jumps.JumpStructure
public import LaguerreLaplacian.Jumps.LiftedHessian
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Phase 4 Bulk-Plus-Surface Splitting of `Γ_φ` (`lem:lifted-hessian-phi` (b))

Proves `lem_lifted_hessian_phi_b_of_struct` and the main theorem
`lem_lifted_hessian_phi_b` (`appendices/liftedHessians.tex:317-320`):
under `d ≥ 2`, `(H1)`, and `(J)`, the lifted Hessian `Γ_φ` splits into its bulk Hessian
density on `int Ω \ Σ` and its rank-one surface jump density on the tear `Σ`:
`∫ ψ : dΓ_φ = ∫_{int Ω \ Σ} ψ(x, ∇φ(x)) : H(x) dx +
  ∫_Σ ∫_0^1 |[∇φ](x)| ψ(x, σ(x, t)) : (n ⊗ n) dt dH^{d-1}(x)`.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix MatrixOrder NNReal Pointwise
  RealInnerProductSpace

namespace LaguerreLaplacian

open Framework Analysis

section PhiBHelpers

/-- A function that is `ContinuousOn` a Borel measurable set `s` and vanishes outside `s` is
Borel measurable. -/
private lemma measurable_of_continuousOn_zero_compl {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : ContinuousOn f s) (hf_zero : ∀ x ∉ s, f x = 0) :
    Measurable f := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have hcont_sub : Continuous (s.domRestrict f) := hf_cont.domRestrict
  have hopen_sub : IsOpen ((s.domRestrict f) ⁻¹' U) := hU.preimage hcont_sub
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨V, hV_open, hV_eq⟩ := hopen_sub
  have hsplit : f ⁻¹' U = (s ∩ V) ∪
      (sᶜ ∩ (if (0 : EuclideanSpace ℝ (Fin d)) ∈ U then Set.univ else ∅)) := by
    ext x
    by_cases hxs : x ∈ s
    · have hxV : x ∈ V ↔ f x ∈ U := by
        have hmem : (⟨x, hxs⟩ : s) ∈ Subtype.val ⁻¹' V ↔
            (⟨x, hxs⟩ : s) ∈ (s.domRestrict f) ⁻¹' U := by
          rw [hV_eq]
        simpa [Set.domRestrict] using hmem
      simp [hxs, hxV]
    · by_cases h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U <;> simp [hxs, hf_zero x hxs, h0U]
  rw [hsplit]
  refine (hs.inter hV_open.measurableSet).union (hs.compl.inter ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-- Borel measurability of `tear`, `junctions`, and `tear \ junctions` under
`JumpStructureProps`. -/
private lemma measurableSet_tear_and_junctions {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    let G := gradient (legendreConj S.Ω φ)
    MeasurableSet (tear S.Ω G Y_comp) ∧
    MeasurableSet (junctions S.Ω G Y_comp) ∧
    MeasurableSet (tear S.Ω G Y_comp \ junctions S.Ω G Y_comp) := by
  intro G
  have htear : MeasurableSet (tear S.Ω G Y_comp) :=
    isOpen_interior.measurableSet.diff
      (MeasurableSet.iUnion fun l => (hStruct.isOpen_componentRegion l).measurableSet)
  have hjunc_eq : junctions S.Ω G Y_comp =
      tear S.Ω G Y_comp ∩
        ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin k) => 3 ≤ A.card),
          ⋂ l ∈ A, closure (componentRegion G Y_comp l) := by
    ext x
    simp only [junctions, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hcard⟩
      refine ⟨hx, activeClosures G Y_comp x, hcard, fun l hl => ?_⟩
      simpa [activeClosures] using hl
    · rintro ⟨hx, A, hcard, hA⟩
      refine ⟨hx, hcard.trans (Finset.card_le_card fun l hl => ?_)⟩
      simpa [activeClosures] using hA l hl
  have hjunc : MeasurableSet (junctions S.Ω G Y_comp) := by
    rw [hjunc_eq]
    exact htear.inter (Finset.measurableSet_biUnion _ fun A _ =>
      Finset.measurableSet_biInter _ fun l _ => isClosed_closure.measurableSet)
  exact ⟨htear, hjunc, htear.diff hjunc⟩

/-- Borel measurability of `g.tearNormal` under `JumpStructureProps`. -/
private lemma measurable_tearNormal {d k : ℕ}
    {S : SourceData d} {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    Measurable hStruct.toTearGeometry.tearNormal := by
  classical
  let g := hStruct.toTearGeometry
  let G := gradient (legendreConj S.Ω φ)
  have hmeas_sets := measurableSet_tear_and_junctions hStruct
  set S0 := tear S.Ω G Y_comp \ junctions S.Ω G Y_comp
  have hLam_pos : 0 < Lam := hStruct.lam_pos.trans_le hStruct.lam_le_Lam
  -- Extended component inverse `Ginv l x = g.gradPhiAt l _` on `closure Ω_l`, `0` outside
  let Ginv : Fin k → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun l x => if hx : x ∈ closure (componentRegion G Y_comp l) then g.gradPhiAt l hx else 0
  have hGinv_meas : ∀ l : Fin k, Measurable (Ginv l) := by
    intro l
    refine measurable_of_continuousOn_zero_compl
      (isClosed_closure (s := componentRegion G Y_comp l)).measurableSet ?_
      (fun x hx => by simp [Ginv, hx])
    -- `Ginv l` is `Lam`-Lipschitz on `closure Ω_l`
    let LLam : ℝ≥0 := ⟨Lam, hLam_pos.le⟩
    have hlip : LipschitzOnWith LLam (Ginv l) (closure (componentRegion G Y_comp l)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      simp only [Ginv, hx, hy, ↓reduceDIte, LLam]
      have hlow : Lam⁻¹ * dist (g.gradPhiAt l hx) (g.gradPhiAt l hy) ≤
          dist (G (g.gradPhiAt l hx)) (G (g.gradPhiAt l hy)) :=
        hStruct.lower_lipschitz_G_on_Y l
          (g.gradPhiAt l hx) (g.gradPhiAt_mem_Y l hx)
          (g.gradPhiAt l hy) (g.gradPhiAt_mem_Y l hy)
      have hGx : G (g.gradPhiAt l hx) = x := g.G_gradPhiAt l hx
      have hGy : G (g.gradPhiAt l hy) = y := g.G_gradPhiAt l hy
      rw [hGx, hGy] at hlow
      have hmul := mul_le_mul_of_nonneg_left hlow hLam_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hLam_pos.ne', one_mul] at hmul
      exact hmul
    exact hlip.continuousOn
  -- Measurability of pair strata `Σ_{i, j} := { x ∈ S0 | activeClosures x = {i, j} }`
  let Stratum : Fin k → Fin k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i j => { x ∈ S0 | activeClosures G Y_comp x = ({i, j} : Finset (Fin k)) }
  have hStratum_meas : ∀ i j : Fin k, MeasurableSet (Stratum i j) := by
    intro i j
    have heq : Stratum i j =
        S0 ∩ (⋂ l ∈ ({i, j} : Finset (Fin k)), closure (componentRegion G Y_comp l)) ∩
          (⋂ l ∈ (({i, j} : Finset (Fin k))ᶜ : Finset (Fin k)),
            (closure (componentRegion G Y_comp l))ᶜ) := by
      ext x
      simp only [Stratum, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_compl,
        Set.mem_ofPred_eq, Finset.ext_iff]
      constructor
      · rintro ⟨hx, hact⟩
        refine ⟨⟨hx, fun l hl => ?_⟩, fun l hl hcl => hl ?_⟩
        · have : l ∈ activeClosures G Y_comp x := (hact l).mpr hl
          simpa [activeClosures] using this
        · have : l ∈ activeClosures G Y_comp x := by simpa [activeClosures] using hcl
          exact (hact l).mp this
      · rintro ⟨⟨hx, hin⟩, hout⟩
        refine ⟨hx, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
        · by_contra hnot
          exact hout l hnot (by simpa [activeClosures] using hl)
        · simpa [activeClosures] using hin l hl
    rw [heq]
    exact (hmeas_sets.2.2.inter (Finset.measurableSet_biInter _ fun l _ =>
      isClosed_closure.measurableSet)).inter
      (Finset.measurableSet_biInter _ fun l _ => isClosed_closure.measurableSet.compl)
  -- Express `g.jumpGradPhi` as a finite sum over `i < j` of indicator pieces
  have hjump_eq : g.jumpGradPhi = fun x =>
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j ∧ x ∈ Stratum i j then Ginv j x - Ginv i x else 0 := by
    funext x
    by_cases hx : x ∈ S0
    · have h2 := g.two_closures_of_mem_tear x hx.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have ha' : x ∈ closure (componentRegion G Y_comp a) := by
        simpa [activeClosures, g, G, JumpStructureProps.toTearGeometry] using ha
      have hb' : x ∈ closure (componentRegion G Y_comp b) := by
        simpa [activeClosures, g, G, JumpStructureProps.toTearGeometry] using hb
      have hpair : ∃ i j : Fin k, i < j ∧ activeClosures G Y_comp x = {i, j} ∧
          x ∈ closure (componentRegion G Y_comp i) ∧
          x ∈ closure (componentRegion G Y_comp j) := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨a, b, hlt, g.activeClosures_eq_pair_of_mem_regular_tear hx hlt ha' hb', ha', hb'⟩
        · exact ⟨b, a, hgt, g.activeClosures_eq_pair_of_mem_regular_tear hx hgt hb' ha', hb', ha'⟩
      obtain ⟨i₀, j₀, hij₀, hact, hi₀, hj₀⟩ := hpair
      have hval : g.jumpGradPhi x = Ginv j₀ x - Ginv i₀ x := by
        rw [g.jumpGradPhi_eq hx hij₀ hi₀ hj₀]
        simp [Ginv, hi₀, hj₀]
      rw [hval]
      have huniq : ∀ i j : Fin k, (i < j ∧ x ∈ Stratum i j) ↔ (i = i₀ ∧ j = j₀) := by
        intro i j
        constructor
        · rintro ⟨hij, _, hact'⟩
          have hset : ({i, j} : Finset (Fin k)) = {i₀, j₀} := hact'.symm.trans hact
          have hi_in : i ∈ ({i₀, j₀} : Finset (Fin k)) := hset ▸ Finset.mem_insert_self i {j}
          have hj_in : j ∈ ({i₀, j₀} : Finset (Fin k)) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in hj_in
          rcases hi_in with rfl | rfl <;> rcases hj_in with rfl | rfl
          · exact absurd hij (lt_irrefl _)
          · exact ⟨rfl, rfl⟩
          · exact absurd (hij.trans hij₀) (lt_irrefl _)
          · exact absurd hij (lt_irrefl _)
        · rintro ⟨rfl, rfl⟩
          exact ⟨hij₀, hx, hact⟩
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [huniq i₀ j₀]
        · intro j _ hjj₀
          have : ¬ (i₀ < j ∧ x ∈ Stratum i₀ j) := by rw [huniq]; tauto
          simp [this]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro i _ hii₀
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (i < j ∧ x ∈ Stratum i j) := by rw [huniq]; tauto
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have h0 : g.jumpGradPhi x = 0 := by
        have hx' : x ∉ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := hx
        simp only [TearGeometry.jumpGradPhi, hx', ↓reduceDIte]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (i < j ∧ x ∈ Stratum i j) := fun ⟨_, hxS⟩ => hx hxS.1
      simp [hnot]
  have hjump_meas : Measurable g.jumpGradPhi := by
    rw [hjump_eq]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, true_and]
      exact Measurable.ite (hStratum_meas i j) ((hGinv_meas j).sub (hGinv_meas i)) measurable_const
    · simp only [hij, false_and, ↓reduceIte]
      exact measurable_const
  change Measurable (fun x => ‖g.jumpGradPhi x‖⁻¹ • g.jumpGradPhi x)
  exact (hjump_meas.norm.inv).smul hjump_meas

/-- The regular tear `S0 = Σ \ J` is `(μHE[d - 1], d - 1)`-rectifiable (proved purely from
`hJ.isBoundedLipschitz_interior_Y`, `hStruct.lipschitz_G`, and Mathlib Hausdorff measure
bounds, with zero external axioms). -/
private lemma isRectifiableSet_regularTear {d k : ℕ} (hd : 2 ≤ d)
    {S : SourceData d} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam) :
    IsRectifiableSet (d - 1)
      (tear S.Ω (gradient (legendreConj S.Ω φ)) Y_comp \
        junctions S.Ω (gradient (legendreConj S.Ω φ)) Y_comp) := by
  let G := gradient (legendreConj S.Ω φ)
  let g := hStruct.toTearGeometry
  set S0 := tear S.Ω G Y_comp \ junctions S.Ω G Y_comp
  have hmeas := (measurableSet_tear_and_junctions hStruct).2.2
  -- Step 1: `S0 ⊆ ⋃ l, G '' frontier (interior (Y_comp l))`
  have hS0_sub : S0 ⊆ ⋃ l : Fin k, G '' frontier (interior (Y_comp l)) := by
    intro x hx
    obtain ⟨l, hl_cl⟩ := Set.mem_iUnion.mp (g.cover_Ω (interior_subset hx.1.1))
    let p := g.gradPhiAt l hl_cl
    have hp_Y : p ∈ Y_comp l := g.gradPhiAt_mem_Y l hl_cl
    have hGp : G p = x := g.G_gradPhiAt l hl_cl
    have hp_not_int : p ∉ interior (Y_comp l) := fun hp_int =>
      hx.1.2 (Set.mem_iUnion.mpr ⟨l, p, hp_int, hGp⟩)
    have hp_fr : p ∈ frontier (interior (Y_comp l)) := by
      refine ⟨?_, ?_⟩
      · rwa [hStruct.closure_interior_Y l]
      · rwa [interior_interior]
    exact Set.mem_iUnion.mpr ⟨l, p, hp_fr, hGp⟩
  -- Step 2: Each `frontier (interior (Y_comp l))` is covered by finitely many Lipschitz images
  -- of bounded balls in `ℝ^{d - 1}`
  have hcov_l : ∀ l : Fin k,
      ∃ (N : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d))
        (A : Fin N → Set (EuclideanSpace ℝ (Fin (d - 1)))) (L : Fin N → ℝ≥0),
        (∀ m, Bornology.IsBounded (A m) ∧ LipschitzWith (L m) (f m)) ∧
        frontier (interior (Y_comp l)) ⊆ ⋃ m, f m '' A m := by
    intro l
    let U := interior (Y_comp l)
    obtain ⟨hU_open, _, hU_lip⟩ := hJ.isBoundedLipschitz_interior_Y l
    have hfr_comp : IsCompact (frontier U) :=
      (hStruct.isCompact_Y l).of_isClosed_subset isClosed_frontier (by
        intro p hp; rw [← hStruct.closure_interior_Y l]; exact hp.1)
    -- At every `p₀ ∈ frontier U`, build a local Lipschitz graph covering `frontier U ∩ cyl`
    have hchart : ∀ p₀ ∈ frontier U,
        ∃ (V : Set (EuclideanSpace ℝ (Fin d)))
          (Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d))
          (A : Set (EuclideanSpace ℝ (Fin (d - 1)))) (L : ℝ≥0),
          IsOpen V ∧ p₀ ∈ V ∧ Bornology.IsBounded A ∧ LipschitzWith L Φ ∧
          frontier U ∩ V ⊆ Φ '' A := by
      intro p₀ hp₀
      obtain ⟨u, r, s₀, h, Lh, hu_norm, hr_pos, hs₀_pos, hh_lip, _, _, hcyl_iff⟩ := hU_lip p₀ hp₀
      -- Build linear isometry `e : ℝ^{d-1} ≃ₗᵢ (ℝ ∙ u)ᗮ`
      have hfin_orth : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ =
          d - 1 := by
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d)))) = 1 :=
          finrank_span_singleton (by
            intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)
        have hsum := Submodule.finrank_add_finrank_orthogonal
          (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))
        rw [h1, finrank_euclideanSpace_fin] at hsum
        omega
      let b := (stdOrthonormalBasis ℝ
        (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ).reindex (finCongr hfin_orth)
      let e : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ]
          (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := b.repr.symm
      let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
        fun z => p₀ + (e z).1 + h (e z).1 • u
      have hΦ_lip : LipschitzWith (1 + Lh) Φ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro z₁ z₂
        rw [dist_eq_norm, dist_eq_norm]
        have hdiff : Φ z₁ - Φ z₂ = ((e z₁).1 - (e z₂).1) + (h (e z₁).1 - h (e z₂).1) • u := by
          dsimp only [Φ]; module
        rw [hdiff]
        have h1 : ‖(e z₁).1 - (e z₂).1‖ = ‖z₁ - z₂‖ := by
          have : (e z₁).1 - (e z₂).1 = (e (z₁ - z₂)).1 := by simp [map_sub]
          rw [this]
          exact e.norm_map (z₁ - z₂)
        have h2 : ‖(h (e z₁).1 - h (e z₂).1) • u‖ ≤ (Lh : ℝ) * ‖z₁ - z₂‖ := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
          calc
            dist (h (e z₁).1) (h (e z₂).1) ≤ (Lh : ℝ) * dist (e z₁).1 (e z₂).1 :=
              hh_lip.dist_le_mul _ _
            _ = (Lh : ℝ) * ‖z₁ - z₂‖ := by rw [dist_eq_norm, h1]
        calc
          ‖((e z₁).1 - (e z₂).1) + (h (e z₁).1 - h (e z₂).1) • u‖
            ≤ ‖(e z₁).1 - (e z₂).1‖ + ‖(h (e z₁).1 - h (e z₂).1) • u‖ := norm_add_le _ _
          _ ≤ ‖z₁ - z₂‖ + (Lh : ℝ) * ‖z₁ - z₂‖ := add_le_add h1.le h2
          _ = ((1 + Lh : ℝ≥0) : ℝ) * ‖z₁ - z₂‖ := by push_cast; ring
      have hp₀_cyl : p₀ ∈ graphCylinder p₀ u r s₀ := by
        simp [graphCylinder, projPerp, hr_pos, hs₀_pos]
      refine ⟨graphCylinder p₀ u r s₀, Φ, Metric.ball 0 r, 1 + Lh,
        isOpen_graphCylinder p₀ u r s₀, hp₀_cyl, Metric.isBounded_ball, hΦ_lip, ?_⟩
      intro p ⟨hp_fr, hp_cyl⟩
      -- Show `⟪p - p₀, u⟫ = h (projPerp u (p - p₀))`
      have hge : h (projPerp u (p - p₀)) ≤ ⟪p - p₀, u⟫ := by
        by_contra hlt
        push Not at hlt
        have hpU : p ∈ U := (hcyl_iff p hp_cyl).mpr hlt
        exact hp_fr.2 (hU_open.interior_eq.symm ▸ hpU)
      have hle : ⟪p - p₀, u⟫ ≤ h (projPerp u (p - p₀)) := by
        by_contra hgt
        push Not at hgt
        let O : Set (EuclideanSpace ℝ (Fin d)) :=
          graphCylinder p₀ u r s₀ ∩ { q | h (projPerp u (q - p₀)) < ⟪q - p₀, u⟫ }
        have hO_open : IsOpen O := by
          refine (isOpen_graphCylinder p₀ u r s₀).inter (isOpen_lt ?_ ?_)
          · exact hh_lip.continuous.comp (by unfold projPerp; fun_prop)
          · fun_prop
        have hpO : p ∈ O := ⟨hp_cyl, hgt⟩
        have hO_disj : Disjoint O U := by
          rw [Set.disjoint_left]
          intro q hqO hqU
          have hlt := (hcyl_iff q hqO.1).mp hqU
          exact lt_irrefl _ (lt_trans hlt hqO.2)
        have hp_not_cl : p ∉ closure U := by
          rw [mem_closure_iff]
          push Not
          exact ⟨O, hO_open, hpO, by
            rw [Set.inter_comm]
            exact Set.disjoint_iff_inter_eq_empty.mp hO_disj.symm⟩
        exact hp_not_cl hp_fr.1
      have heq : ⟪p - p₀, u⟫ = h (projPerp u (p - p₀)) := le_antisymm hle hge
      -- Express `projPerp u (p - p₀)` as `e z` with `‖z‖ < r`
      have hξ_orth : projPerp u (p - p₀) ∈
          (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        unfold projPerp
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
          mul_one, sub_self]
      let ξ : (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ :=
        ⟨projPerp u (p - p₀), hξ_orth⟩
      let z := e.symm ξ
      refine ⟨z, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have hz_norm : ‖z‖ = ‖projPerp u (p - p₀)‖ := e.symm.norm_map ξ
        rw [hz_norm]
        exact hp_cyl.1
      · have hez : (e z).1 = projPerp u (p - p₀) := by
          simp [z, ξ]
        dsimp only [Φ]
        rw [hez, ← heq]
        unfold projPerp
        abel
    choose V Φ A L hV_open hp₀V hA_bdd hΦ_lip hsub using hchart
    have hcov_fr : frontier U ⊆ ⋃ p₀ : frontier U, V p₀.1 p₀.2 := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp₀V p hp⟩
    obtain ⟨t, ht⟩ := hfr_comp.elim_finite_subcover (fun p₀ : frontier U => V p₀.1 p₀.2)
      (fun p₀ => hV_open p₀.1 p₀.2) hcov_fr
    let e_fin := t.equivFin
    refine ⟨t.card,
      fun m => Φ (e_fin.symm m).1.1 (e_fin.symm m).1.2,
      fun m => A (e_fin.symm m).1.1 (e_fin.symm m).1.2,
      fun m => L (e_fin.symm m).1.1 (e_fin.symm m).1.2,
      fun m => ⟨hA_bdd _ _, hΦ_lip _ _⟩, ?_⟩
    intro p hp
    have hp_u := ht hp
    simp only [Set.mem_iUnion] at hp_u
    obtain ⟨p₀, hp₀t, hpV⟩ := hp_u
    refine Set.mem_iUnion.mpr ⟨e_fin ⟨p₀, hp₀t⟩, ?_⟩
    have hmem := hsub p₀.1 p₀.2 ⟨hp, hpV⟩
    simpa [Equiv.symm_apply_apply] using hmem
  choose N f_loc A_loc L_loc hloc_props hloc_cov using hcov_l
  -- Step 3: Flatten finite union over `(l : Fin k, m : Fin (N l))` and compose with `G`
  let ι := Σ l : Fin k, Fin (N l)
  let e_ι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let L_G : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hStruct.lam_pos.le⟩
  let f_seq : ℕ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun n =>
    if hn : n < Fintype.card ι then
      let idx := e_ι.symm ⟨n, hn⟩
      G ∘ f_loc idx.1 idx.2
    else fun _ => 0
  let A_seq : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1))) := fun n =>
    if hn : n < Fintype.card ι then
      let idx := e_ι.symm ⟨n, hn⟩
      A_loc idx.1 idx.2
    else ∅
  let L_seq : ℕ → ℝ≥0 := fun n =>
    if hn : n < Fintype.card ι then
      let idx := e_ι.symm ⟨n, hn⟩
      L_G * L_loc idx.1 idx.2
    else 0
  have hseq_lip : ∀ n, Bornology.IsBounded (A_seq n) ∧ LipschitzWith (L_seq n) (f_seq n) := by
    intro n
    by_cases hn : n < Fintype.card ι
    · simp only [A_seq, f_seq, L_seq, hn, ↓reduceDIte]
      exact ⟨(hloc_props _ _).1, hStruct.lipschitz_G.comp (hloc_props _ _).2⟩
    · simp only [A_seq, f_seq, L_seq, hn, ↓reduceDIte]
      exact ⟨Bornology.isBounded_empty, LipschitzWith.const 0⟩
  have hS0_cov_fin : S0 ⊆ ⋃ n ∈ Finset.range (Fintype.card ι), f_seq n '' A_seq n := by
    intro x hx
    obtain ⟨l, p, hp_fr, rfl⟩ := Set.mem_iUnion.mp (hS0_sub hx)
    obtain ⟨m, z, hzA, rfl⟩ := Set.mem_iUnion.mp (hloc_cov l hp_fr)
    let n := (e_ι ⟨l, m⟩).1
    have hn : n < Fintype.card ι := (e_ι ⟨l, m⟩).2
    refine Set.mem_biUnion (Finset.mem_range.mpr hn) ?_
    have hidx : e_ι.symm ⟨n, hn⟩ = ⟨l, m⟩ := by simp [n]
    refine ⟨z, ?_, ?_⟩
    · simp only [A_seq, hn, ↓reduceDIte]
      rw [hidx]
      exact hzA
    · simp only [f_seq, hn, ↓reduceDIte, Function.comp_apply]
      rw [hidx]
  -- Step 4: Bound `(μHE[d - 1]) S0 < ⊤` via `LipschitzWith.hausdorffMeasure_image_le`
  have hfin_piece : ∀ n,
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (f_seq n '' A_seq n) < ⊤ := by
    intro n
    obtain ⟨hA_bdd, hf_lip⟩ := hseq_lip n
    obtain ⟨R, hR⟩ := hA_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1)))
    have hH_le : (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) (f_seq n '' A_seq n) ≤
        ((L_seq n : ℝ≥0∞) ^ ((d - 1 : ℕ) : ℝ)) *
          (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d - 1)))) (A_seq n) :=
      hf_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) (A_seq n)
    have hH_src_fin :
        (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d - 1)))) (A_seq n) < ⊤ := by
      have hvol_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R) < ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
        Measure.euclideanHausdorffMeasure_def] at hvol_fin
      simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hvol_fin
      have hfac_ne : (volume.addHaarScalarFactor
          (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞) ≠ 0 := by
        intro h0
        have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :=
          Metric.measure_ball_pos volume 0 zero_lt_one
        rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
          Measure.euclideanHausdorffMeasure_def] at hpos
        simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, h0,
          zero_mul] at hpos
        exact lt_irrefl (0 : ℝ≥0∞) hpos
      have hcb_fin :
          (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (d - 1))))
            (Metric.closedBall 0 R) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hfac_ne] at hvol_fin
        exact lt_irrefl ⊤ hvol_fin
      exact (measure_mono hR).trans_lt hcb_fin
    have hH_img_fin :
        (μH[((d - 1 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) (f_seq n '' A_seq n) < ⊤ :=
      hH_le.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _)
        ENNReal.coe_ne_top) hH_src_fin)
    rw [Measure.euclideanHausdorffMeasure_def]
    simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hH_img_fin
  have hS0_fin : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) S0 < ⊤ := by
    calc
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) S0
        ≤ (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
            (⋃ n ∈ Finset.range (Fintype.card ι), f_seq n '' A_seq n) := measure_mono hS0_cov_fin
      _ ≤ ∑ n ∈ Finset.range (Fintype.card ι),
            (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (f_seq n '' A_seq n) :=
          measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun n _ => hfin_piece n
  have hdiff_empty : S0 \ ⋃ n : ℕ, f_seq n '' A_seq n = ∅ := by
    rw [Set.sdiff_eq_empty]
    intro x hx
    obtain ⟨n, _, hxn⟩ := Set.mem_iUnion₂.mp (hS0_cov_fin hx)
    exact Set.mem_iUnion.mpr ⟨n, hxn⟩
  exact ⟨hmeas, hS0_fin, f_seq, A_seq, L_seq,
    fun n => ⟨(hseq_lip n).1, (hseq_lip n).2.lipschitzOnWith⟩, by rw [hdiff_empty, measure_empty]⟩

/-- If `G = ∇φ*` is differentiable at `p` and `q ∈ ∂(φ + χ_Ω)(G p)`, then `DG(p)(q - p) = 0`. -/
private lemma fderiv_legendreGrad_sub_eq_zero {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    {p q : EuclideanSpace ℝ (Fin d)}
    (hGp : DifferentiableAt ℝ (gradient (legendreConj S.Ω φ)) p)
    (hq : gradient (legendreConj S.Ω φ) q = gradient (legendreConj S.Ω φ) p) :
    (fderiv ℝ (gradient (legendreConj S.Ω φ)) p) (q - p) = 0 := by
  let G := gradient (legendreConj S.Ω φ)
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun r => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam r
  have hGx_mem : G p ∈ S.Ω := by
    rw [hG_eq]; exact legendreGrad_mem S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p
  have hp_sub : ∀ y ∈ S.Ω, φ (G p) + ⟪p, y - G p⟫ ≤ φ y := by
    have h1 : legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p = G p := by
      rw [hG_eq]
    exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hGx_mem p).mpr h1
  have hq_sub : ∀ y ∈ S.Ω, φ (G p) + ⟪q, y - G p⟫ ≤ φ y := by
    have h1 : legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam q = G p := by
      rw [← hG_eq]; exact hq
    exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hGx_mem q).mpr h1
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, G (p + t • (q - p)) = G p := by
    intro t ⟨ht0, ht1⟩
    conv_lhs => rw [hG_eq]
    refine (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hGx_mem (p + t • (q - p))).mp fun y hy => ?_
    have h1 := mul_le_mul_of_nonneg_left (hp_sub y hy) (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (hq_sub y hy) ht0
    have hrew : p + t • (q - p) = (1 - t) • p + t • q := by module
    rw [hrew, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  have hderiv : HasDerivAt (fun t : ℝ => G (p + t • (q - p)))
      ((fderiv ℝ G p) (q - p)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
    have h2 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • (q - p)) := by
      simpa using hGp.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (G (p + t • (q - p)) - G p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ G p) (q - p))) := by
    have h := hderiv.tendsto_slope_zero_right
    simpa [slope_def_module] using h
  have hzero : (fun t : ℝ => t⁻¹ • (G (p + t • (q - p)) - G p)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => (0 : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [hconst t ⟨ht.1.le, ht.2.le⟩, sub_self, smul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

/-- Symmetric PSD helper for `fderivMatrix (gradient (legendreConj S.Ω φ)) p`. -/
private lemma fderivMatrix_legendreGrad_posSemidef {d : ℕ} (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    {p : EuclideanSpace ℝ (Fin d)}
    (hGp : DifferentiableAt ℝ (gradient (legendreConj S.Ω φ)) p) :
    (fderivMatrix (gradient (legendreConj S.Ω φ)) p).PosSemidef := by
  let G := gradient (legendreConj S.Ω φ)
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun r => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam r
  have hG_diff' : DifferentiableAt ℝ
      (legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam) p := hG_eq ▸ hGp
  have hsym : (fderivMatrix G p).IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff]
    intro u v
    rw [toEuclideanLin_fderivMatrix, toEuclideanLin_fderivMatrix]
    have h := isSymmetric_fderiv_legendreGrad S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
      hG_diff'
    simpa [hG_eq] using h u v
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x => ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hinner : ⟪v, Matrix.toEuclideanLin (fderivMatrix G p) v⟫ =
      x ⬝ᵥ (fderivMatrix G p *ᵥ x) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
      dotProduct, Matrix.mulVec, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnn := (fderiv_legendreGrad_inner_bounds S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
    hG_diff' v).1
  rw [toEuclideanLin_fderivMatrix] at hinner
  simp only [star_trivial]
  rw [← hinner, real_inner_comm]
  simpa [hG_eq] using hnn

/-- Entry bound `|H a b| ≤ 2 * Lam` for any symmetric matrix `lam • 1 ≤ H ≤ Lam • 1` (`0 < lam`). -/
private lemma abs_entry_le_two_mul_of_loewner_bounds {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hH_herm : H.IsHermitian)
    (hH_lo : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H)
    (hH_hi : H ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ)) (a b : Fin d) :
    |H a b| ≤ 2 * Lam := by
  have hH_psd : H.PosSemidef := by
    have h1 : (H - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := hH_lo
    have h2 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.smul Matrix.PosSemidef.one hlam.le
    have hrew : H = (H - lam • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by abel
    rw [hrew]; exact h1.add h2
  have hquad_bounds : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v) ∧
      v ⬝ᵥ (H *ᵥ v) ≤ Lam * (v ⬝ᵥ v) := by
    intro v
    have hnn := hH_psd.dotProduct_mulVec_nonneg v
    have hhi_psd : (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef := hH_hi
    have hhi := hhi_psd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn hhi
    exact ⟨hnn, by linarith⟩
  let ea : Fin d → ℝ := Pi.single a 1
  let eb : Fin d → ℝ := Pi.single b 1
  have hH_sym : H b a = H a b := by
    have h := congrFun (congrFun hH_herm.eq a) b
    simpa [Matrix.conjTranspose_apply] using h
  have hev_single : ∀ i j : Fin d, (Pi.single i (1 : ℝ)) ⬝ᵥ (H *ᵥ Pi.single j 1) = H i j := by
    intro i j; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hplus := hquad_bounds (ea + eb)
  have hminus := hquad_bounds (ea - eb)
  have hdp_plus : (ea + eb) ⬝ᵥ (H *ᵥ (ea + eb)) = H a a + H b b + 2 * H a b := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hev_single, hev_single, hev_single, hev_single, hH_sym]; ring
  have hdp_minus : (ea - eb) ⬝ᵥ (H *ᵥ (ea - eb)) = H a a + H b b - 2 * H a b := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hev_single, hev_single, hev_single, hev_single, hH_sym]; ring
  have hnorm_ab : 0 ≤ ea ⬝ᵥ eb ∧ ea ⬝ᵥ eb ≤ 1 := by
    by_cases h : a = b <;> simp [ea, eb, dotProduct, Pi.single_apply, h, eq_comm]
  have hnorm_ba : 0 ≤ eb ⬝ᵥ ea ∧ eb ⬝ᵥ ea ≤ 1 := by
    by_cases h : b = a <;> simp [ea, eb, dotProduct, Pi.single_apply, h, eq_comm]
  have h1 : ea ⬝ᵥ ea = 1 := by simp [ea, dotProduct, Pi.single_apply]
  have h2 : eb ⬝ᵥ eb = 1 := by simp [eb, dotProduct, Pi.single_apply]
  have hnorm_plus : (ea + eb) ⬝ᵥ (ea + eb) ≤ 4 := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct]; linarith
  have hnorm_minus : (ea - eb) ⬝ᵥ (ea - eb) ≤ 4 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]; linarith
  have hLam_nn : 0 ≤ Lam := by
    have h0 := hquad_bounds ea
    rw [h1, mul_one] at h0
    linarith
  rw [hdp_plus] at hplus
  rw [hdp_minus] at hminus
  rw [abs_le]
  constructor <;> nlinarith

/-- Bulk component piece of `lem:lifted-hessian-phi:b`: for each component `l : Fin k`,
`∫_{G⁻¹(Ω_l)} ψ(G p, p) : adj(DG p) dp = ∫_{Ω_l} ψ(x, ∇φ x) : H(x) dx`. -/
private lemma liftedHessian_phi_b_bulk_piece {d k : ℕ}
    (S : SourceData d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (l : Fin k) :
    let G := gradient (legendreConj S.Ω φ)
    let Ω_l := componentRegion G Y_comp l
    ∫ p in G ⁻¹' Ω_l, frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ x in Ω_l, frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x) ∂volume := by
  intro G Ω_l
  have hlam : 0 < lam := hStruct.lam_pos
  have hLam : 0 < Lam := hlam.trans_le hStruct.lam_le_Lam
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun r => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam r
  have hW_open : IsOpen (G ⁻¹' Ω_l) :=
    (hStruct.isOpen_componentRegion l).preimage hStruct.lipschitz_G.continuous
  have hW_sub_Y : G ⁻¹' Ω_l ⊆ Y_comp l := fun p hp => hStruct.preimage_componentRegion_subset l p hp
  have hG_inj : Set.InjOn G (G ⁻¹' Ω_l) := by
    intro p hp q hq hGpq
    have hlow : Lam⁻¹ * dist p q ≤ dist (G p) (G q) :=
      hStruct.lower_lipschitz_G_on_Y l p (hW_sub_Y hp) q (hW_sub_Y hq)
    rw [hGpq, dist_self] at hlow
    have hdist0 : dist p q ≤ 0 := nonpos_of_mul_nonpos_right hlow (inv_pos.mpr hLam)
    exact dist_le_zero.mp hdist0
  have hG_img : G '' (G ⁻¹' Ω_l) = Ω_l := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hx
      have hgrad := hStruct.gradient_on_componentRegion l x hx
      refine ⟨gradient φ x, ?_, hgrad.2⟩
      change G (gradient φ x) ∈ Ω_l
      dsimp only [G]
      rw [hgrad.2]
      exact hx
  have hgrad_G : ∀ p ∈ G ⁻¹' Ω_l, gradient φ (G p) = p := by
    intro p hp
    have hgrad := hStruct.gradient_on_componentRegion l (G p) hp
    have hlow := hStruct.lower_lipschitz_G_on_Y l (gradient φ (G p)) hgrad.1 p (hW_sub_Y hp)
    rw [hgrad.2, dist_self] at hlow
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right hlow (inv_pos.mpr hLam))
  let LLam : ℝ≥0 := ⟨Lam, hLam.le⟩
  have hgrad_lip : LipschitzOnWith LLam (gradient φ) Ω_l := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' := hStruct.gradient_on_componentRegion l x hx
    have hy' := hStruct.gradient_on_componentRegion l y hy
    have hlow := hStruct.lower_lipschitz_G_on_Y l (gradient φ x) hx'.1 (gradient φ y) hy'.1
    rw [hx'.2, hy'.2] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hLam.le
    rw [← mul_assoc, mul_inv_cancel₀ hLam.ne', one_mul] at hmul
    exact hmul
  -- Integrability of `g_bulk x = frobInner (ψ (x, ∇φ x)) (H x)` on `Ω_l`
  let g_bulk : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x)
  have hint_bulk : IntegrableOn g_bulk (G '' (G ⁻¹' Ω_l)) volume := by
    rw [hG_img]
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
    have hΩl_sub_bulk : Ω_l ⊆ interior S.Ω \ tear S.Ω G Y_comp := fun x hx =>
      ⟨hStruct.componentRegion_subset_interior l hx, fun ht => ht.2 (Set.mem_iUnion.mpr ⟨l, hx⟩)⟩
    have hae_H : ∀ᵐ x ∂volume.restrict Ω_l,
        (hessianMatrix φ x).IsHermitian ∧
        lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix φ x ∧
        hessianMatrix φ x ≤ Lam • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hΩl_sub_bulk hStruct.hessian_bounds_ae
    have hΩl_fin : volume Ω_l < ⊤ :=
      (measure_mono (fun x hx => interior_subset
        (hStruct.componentRegion_subset_interior l hx))).trans_lt S.isCompact_Ω.measure_lt_top
    have : Fact (volume Ω_l < ⊤) := ⟨hΩl_fin⟩
    unfold g_bulk frobInner
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    have hcont_ab : ContinuousOn (fun x => ψ (x, gradient φ x) a b) Ω_l := by
      have h1 : ContinuousOn (fun x => (x, gradient φ x)) Ω_l :=
        continuousOn_id.prodMk hgrad_lip.continuousOn
      exact ((continuous_apply b).comp ((continuous_apply a).comp hψ_cont)).comp_continuousOn h1
    have hmeas_H : Measurable (fun x => hessianMatrix φ x a b) :=
      measurable_fderivMatrix_entry (gradient φ) a b
    refine Integrable.mono' (integrable_const (Mψ * (2 * Lam)))
      ((hcont_ab.aestronglyMeasurable (hStruct.isOpen_componentRegion l).measurableSet).mul
        hmeas_H.aestronglyMeasurable) ?_
    filter_upwards [hae_H] with x ⟨hH_herm, hH_lo, hH_hi⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMψ (x, gradient φ x) a b)
      (abs_entry_le_two_mul_of_loewner_bounds hlam hH_herm hH_lo hH_hi a b)
      (abs_nonneg _) hMψ_nn
  -- Apply `ext_area_formula` to `G` on `G ⁻¹' Ω_l`
  have harea := ext_area_formula hStruct.lipschitz_G hW_open.measurableSet hG_inj hint_bulk
  rw [hG_img] at harea
  rw [← harea]
  -- Pointwise a.e. equality on `G ⁻¹' Ω_l` via `HasFDerivAt.of_local_left_inverse`
  have hae_G : ∀ᵐ p ∂volume, DifferentiableAt ℝ G p := by
    rw [hG_eq]
    exact legendreGrad_ae_differentiableAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  refine setIntegral_congr_ae hW_open.measurableSet ?_
  filter_upwards [hae_G] with p hGp hp_mem
  let M : Matrix (Fin d) (Fin d) ℝ := fderivMatrix G p
  have hM_psd : M.PosSemidef := fderivMatrix_legendreGrad_posSemidef S hlam hφ_sc hφ_cont hGp
  -- Lower bound `‖M v‖ ≥ Lam⁻¹ * ‖v‖` from `lower_lipschitz_G_on_Y l` on open `G ⁻¹' Ω_l`
  have hM_low : ∀ v : EuclideanSpace ℝ (Fin d), Lam⁻¹ * ‖v‖ ≤ ‖(fderiv ℝ G p) v‖ := by
    intro v
    have hderiv : HasDerivAt (fun t : ℝ => G (p + t • v)) ((fderiv ℝ G p) v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h2 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
        simpa using hGp.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (G (p + t • v) - G p)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(fderiv ℝ G p) v‖) := by
      simpa [slope_def_module] using hderiv.tendsto_slope_zero_right.norm
    have hev_W : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • v ∈ G ⁻¹' Ω_l := by
      have hcont : Continuous (fun t : ℝ => p + t • v) := by fun_prop
      have hnhds : G ⁻¹' Ω_l ∈ 𝓝 (p + (0 : ℝ) • v) := by simpa using hW_open.mem_nhds hp_mem
      exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hnhds)
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev_W, self_mem_nhdsWithin] with t htW ht_pos
    have ht0 : 0 < t := ht_pos
    have hlow :=
      hStruct.lower_lipschitz_G_on_Y l (p + t • v) (hW_sub_Y htW) p (hW_sub_Y hp_mem)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0.le] at hlow
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc
      Lam⁻¹ * ‖v‖ = t⁻¹ * (Lam⁻¹ * (t * ‖v‖)) := by field_simp [ht0.ne']
      _ ≤ t⁻¹ * ‖G (p + t • v) - G p‖ :=
          mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr ht0.le)
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv0 : (fderiv ℝ G p) v = 0 := by
      rw [← toEuclideanLin_fderivMatrix]
      ext a
      exact congrFun hMx a
    have hle := hM_low v
    rw [hv0, norm_zero] at hle
    have hv_norm : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (inv_pos.mpr hLam)
    have hv_eq : v = 0 := norm_le_zero_iff.mp hv_norm
    exact hx0 (by ext a; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp a) hv_eq)
  have hM_det_pos : 0 < M.det := lt_of_le_of_ne hM_psd.det_nonneg hM_det_ne.symm
  -- Build `f' : ℝ^d ≃L[ℝ] ℝ^d` for `fderiv ℝ G p` with inverse `M⁻¹`
  let f' : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Matrix.toEuclideanLin M
        invFun := Matrix.toEuclideanLin M⁻¹
        map_add' := fun u v => map_add _ u v
        map_smul' := fun c u => map_smul _ c u
        left_inv := fun v => by
          ext a
          change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) a = v.ofLp a
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det_ne),
            Matrix.one_mulVec]
        right_inv := fun v => by
          ext a
          change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) a = v.ofLp a
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det_ne),
            Matrix.one_mulVec] }
  have hf'_eq : (f' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = fderiv ℝ G p := by
    ext v a
    change (Matrix.toEuclideanLin M v).ofLp a = ((fderiv ℝ G p) v).ofLp a
    rw [toEuclideanLin_fderivMatrix]
  have hinv_fderiv : HasFDerivAt (gradient φ) (f'.symm : _ →L[ℝ] _) (G p) := by
    refine HasFDerivAt.of_local_left_inverse (f := G)
      (hgrad_lip.continuousOn.continuousAt ((hStruct.isOpen_componentRegion l).mem_nhds hp_mem))
      ?_ ?_
    · rw [hgrad_G p hp_mem, hf'_eq]
      exact hGp.hasFDerivAt
    · filter_upwards [(hStruct.isOpen_componentRegion l).mem_nhds hp_mem] with y hy
      exact (hStruct.gradient_on_componentRegion l y hy).2
  have hH_eq : hessianMatrix φ (G p) = M⁻¹ := by
    unfold hessianMatrix
    rw [hinv_fderiv.fderiv]
    apply Matrix.toEuclideanLin.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hadj_eq : M.adjugate = |M.det| • hessianMatrix φ (G p) := by
    rw [abs_of_pos hM_det_pos, hH_eq, Matrix.inv_def, smul_smul, Ring.inverse_eq_inv',
      mul_inv_cancel₀ hM_det_ne, one_smul]
  dsimp only [g_bulk]
  rw [hgrad_G p hp_mem, hadj_eq]
  unfold frobInner
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Junction piece of `lem:lifted-hessian-phi:b`: `∫_{G⁻¹(J)} ψ(G p, p) : adj(DG p) dp = 0`. -/
private lemma liftedHessian_phi_b_junction_piece {d k : ℕ}
    (S : SourceData d)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    let G := gradient (legendreConj S.Ω φ)
    ∫ p in G ⁻¹' junctions S.Ω G Y_comp,
      frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume = 0 := by
  intro G
  let g := hStruct.toTearGeometry
  have hlam : 0 < lam := hStruct.lam_pos
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun r => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam r
  have hW_meas : MeasurableSet (G ⁻¹' junctions S.Ω G Y_comp) :=
    hStruct.lipschitz_G.continuous.measurable (measurableSet_tear_and_junctions hStruct).2.1
  have hae_G : ∀ᵐ p ∂volume, DifferentiableAt ℝ G p := by
    rw [hG_eq]
    exact legendreGrad_ae_differentiableAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  refine integral_eq_zero_of_ae ?_
  change ∀ᵐ p ∂volume.restrict (G ⁻¹' junctions S.Ω G Y_comp),
    frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate = 0
  rw [ae_restrict_iff' hW_meas]
  filter_upwards [hae_G] with p hGp hp_junc
  have hcard : 3 ≤ (activeClosures G Y_comp (G p)).card := hp_junc.2
  have hne : (activeClosures G Y_comp (G p)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i, hi_act⟩ := hne
  have hcard_er : 2 ≤ ((activeClosures G Y_comp (G p)).erase i).card := by
    rw [Finset.card_erase_of_mem hi_act]; omega
  obtain ⟨j, hj_er, l, hl_er, hjl⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((activeClosures G Y_comp (G p)).erase i).card)
  have hj_act : j ∈ activeClosures G Y_comp (G p) := Finset.mem_of_mem_erase hj_er
  have hl_act : l ∈ activeClosures G Y_comp (G p) := Finset.mem_of_mem_erase hl_er
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj_er).symm
  have hil : i ≠ l := (Finset.ne_of_mem_erase hl_er).symm
  have hi_cl : G p ∈ closure (componentRegion G Y_comp i) := by simpa [activeClosures] using hi_act
  have hj_cl : G p ∈ closure (componentRegion G Y_comp j) := by simpa [activeClosures] using hj_act
  have hl_cl : G p ∈ closure (componentRegion G Y_comp l) := by simpa [activeClosures] using hl_act
  let p_i := g.gradPhiAt i hi_cl
  let p_j := g.gradPhiAt j hj_cl
  let p_l := g.gradPhiAt l hl_cl
  have hker_i : (fderiv ℝ G p) (p_i - p) = 0 :=
    fderiv_legendreGrad_sub_eq_zero S hlam hφ_sc hφ_cont hGp (g.G_gradPhiAt i hi_cl)
  have hker_j : (fderiv ℝ G p) (p_j - p) = 0 :=
    fderiv_legendreGrad_sub_eq_zero S hlam hφ_sc hφ_cont hGp (g.G_gradPhiAt j hj_cl)
  have hker_l : (fderiv ℝ G p) (p_l - p) = 0 :=
    fderiv_legendreGrad_sub_eq_zero S hlam hφ_sc hφ_cont hGp (g.G_gradPhiAt l hl_cl)
  let M : Matrix (Fin d) (Fin d) ℝ := fderivMatrix G p
  have hM_ker_ji : M *ᵥ (p_j - p_i).ofLp = 0 := by
    have h1 : (fderiv ℝ G p) (p_j - p_i) = 0 := by
      have hrew : p_j - p_i = (p_j - p) - (p_i - p) := by abel
      rw [hrew, map_sub, hker_j, hker_i, sub_self]
    rw [← toEuclideanLin_fderivMatrix] at h1
    ext a; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp a) h1
  have hM_ker_li : M *ᵥ (p_l - p_i).ofLp = 0 := by
    have h1 : (fderiv ℝ G p) (p_l - p_i) = 0 := by
      have hrew : p_l - p_i = (p_l - p) - (p_i - p) := by abel
      rw [hrew, map_sub, hker_l, hker_i, sub_self]
    rw [← toEuclideanLin_fderivMatrix] at h1
    ext a; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp a) h1
  have hnot_coll : ¬ Collinear ℝ ({p_i, p_j, p_l} : Set (EuclideanSpace ℝ (Fin d))) :=
    hJ.no_three_collinear i j l hij hjl hil
      p_i (g.gradPhiAt_mem_Y i hi_cl)
      p_j (g.gradPhiAt_mem_Y j hj_cl)
      p_l (g.gradPhiAt_mem_Y l hl_cl)
  have hli : LinearIndependent ℝ
      (![ (⟨(p_j - p_i).ofLp, hM_ker_ji⟩ : M.mulVecLin.ker),
          (⟨(p_l - p_i).ofLp, hM_ker_li⟩ : M.mulVecLin.ker) ]) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : c 0 • (p_j - p_i) + c 1 • (p_l - p_i) = 0 := by
      ext a
      have h := congrFun (congrArg Subtype.val hc) a
      simpa [Fin.sum_univ_two] using h
    have hc0 : c 0 = 0 := by
      by_contra h0
      apply hnot_coll
      rw [collinear_iff_of_mem (Set.mem_insert p_i _)]
      refine ⟨p_l - p_i, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨-(c 1 / c 0), ?_⟩
        have h1 : c 0 • (p_j - p_i) = -(c 1 • (p_l - p_i)) := eq_neg_of_add_eq_zero_left hvec
        have h2 : p_j - p_i = -(c 1 / c 0) • (p_l - p_i) := by
          calc
            p_j - p_i = (c 0)⁻¹ • (c 0 • (p_j - p_i)) := by
              rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = (c 0)⁻¹ • (-(c 1 • (p_l - p_i))) := by rw [h1]
            _ = -(c 1 / c 0) • (p_l - p_i) := by
                rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        simp only [vadd_eq_add]
        rw [← h2]; abel
      · exact ⟨1, by simp⟩
    have hc1 : c 1 = 0 := by
      by_contra h1
      rw [hc0, zero_smul, zero_add] at hvec
      have hpli : p_l - p_i = 0 := (smul_eq_zero.mp hvec).resolve_left h1
      have hpl_eq : p_l = p_i := sub_eq_zero.mp hpli
      apply hnot_coll
      rw [collinear_iff_of_mem (Set.mem_insert p_i _)]
      refine ⟨p_j - p_i, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hpl_eq]⟩
    intro a; fin_cases a
    · exact hc0
    · exact hc1
  have hfin_ker : 2 ≤ Module.finrank ℝ M.mulVecLin.ker := by
    simpa using hli.fintype_card_le_finrank
  have hM_herm : M.IsHermitian :=
    (fderivMatrix_legendreGrad_posSemidef S hlam hφ_sc hφ_cont hGp).isHermitian
  have hadj0 : M.adjugate = 0 := adjugate_eq_zero_of_two_le_finrank_ker hM_herm hfin_ker
  simp [M, hadj0, frobInner]

private lemma mem_closure_of_mem_activeClosures {d k : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Y : Fin k → Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {l : Fin k}
    (h : l ∈ activeClosures G Y x) :
    x ∈ closure (componentRegion G Y l) := by
  simpa [activeClosures] using h

/-- Regular tear piece of `lem:lifted-hessian-phi:b`:
`∫_{G⁻¹(Σ \ J)} ψ(G p, p) : adj(DG p) dp =
  ∫_Σ ∫_0^1 |[∇φ](x)| ψ(x, σ(x, t)) : (n ⊗ n) dt dH^{d-1}(x)`. -/
private lemma liftedHessian_phi_b_regular_tear_piece {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hφ_sc : StrongConvexOn S.Ω lam φ) (hφ_cont : ContinuousOn φ S.Ω)
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    let G := gradient (legendreConj S.Ω φ)
    let g := hStruct.toTearGeometry
    ∫ p in G ⁻¹' (tear S.Ω G Y_comp \ junctions S.Ω G Y_comp),
      frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ x in tear S.Ω G Y_comp,
        ∫ t in Icc (0 : ℝ) 1,
          ‖g.jumpGradPhi x‖ *
            frobInner (ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
        ∂volume
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  intro G g
  have hlam : 0 < lam := hStruct.lam_pos
  have hG_eq : G = legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam :=
    funext fun r => gradient_legendreConj S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam r
  set S0 := tear S.Ω G Y_comp \ junctions S.Ω G Y_comp
  set W_reg := G ⁻¹' S0
  have hS0_rect : IsRectifiableSet (d - 1) S0 := isRectifiableSet_regularTear hd hJ hStruct
  have hW_meas : MeasurableSet W_reg :=
    hStruct.lipschitz_G.continuous.measurable hS0_rect.1
  -- `W_reg` is bounded (lies in convex hull of compact `⋃ l, Y_comp l`), hence `volume W_reg < ⊤`
  have hW_fin : volume W_reg < ⊤ := by
    have hY_comp : IsCompact (⋃ l : Fin k, Y_comp l) := isCompact_iUnion hStruct.isCompact_Y
    obtain ⟨R, hR⟩ := hY_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    have hW_sub : W_reg ⊆ Metric.closedBall 0 R := by
      intro p hp
      have h2 := g.two_closures_of_mem_tear (G p) hp.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
      have ha' : G p ∈ closure (componentRegion G Y_comp a) := mem_closure_of_mem_activeClosures ha
      have hb' : G p ∈ closure (componentRegion G Y_comp b) := mem_closure_of_mem_activeClosures hb
      have hp_seg : p ∈ segment ℝ (g.gradPhiAt a ha') (g.gradPhiAt b hb') :=
        hStruct.preimage_regular_tear_subset_segment p a b hab hp
          (g.gradPhiAt a ha') (g.gradPhiAt_mem_Y a ha') (g.G_gradPhiAt a ha')
          (g.gradPhiAt b hb') (g.gradPhiAt_mem_Y b hb') (g.G_gradPhiAt b hb')
      have ha_cb : g.gradPhiAt a ha' ∈ Metric.closedBall 0 R :=
        hR (Set.mem_iUnion.mpr ⟨a, g.gradPhiAt_mem_Y a ha'⟩)
      have hb_cb : g.gradPhiAt b hb' ∈ Metric.closedBall 0 R :=
        hR (Set.mem_iUnion.mpr ⟨b, g.gradPhiAt_mem_Y b hb'⟩)
      exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).segment_subset ha_cb hb_cb hp_seg
    exact (measure_mono hW_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top
  -- Coarea integrand `h_coarea p := frobInner (ψ (G p, p)) (n(G p) ⊗ n(G p))`
  let h_coarea : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p => frobInner (ψ (G p, p)) (outerProd (g.tearNormal (G p)) (g.tearNormal (G p)))
  have hh_meas : Measurable h_coarea := by
    have hn_meas : Measurable (fun p => g.tearNormal (G p)) :=
      (measurable_tearNormal hStruct).comp hStruct.lipschitz_G.continuous.measurable
    unfold h_coarea frobInner
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    have hψ_ab : Measurable (fun p => ψ (G p, p) a b) :=
      ((continuous_apply b).comp ((continuous_apply a).comp
        (hψ_cont.comp (hStruct.lipschitz_G.continuous.prodMk continuous_id)))).measurable
    have hn_a : Measurable (fun p => (g.tearNormal (G p)).ofLp a) :=
      (EuclideanSpace.proj a).continuous.measurable.comp hn_meas
    have hn_b : Measurable (fun p => (g.tearNormal (G p)).ofLp b) :=
      (EuclideanSpace.proj b).continuous.measurable.comp hn_meas
    exact hψ_ab.mul (hn_a.mul hn_b)
  have hh_bdd : ∃ M : ℝ, ∀ p ∈ W_reg, |h_coarea p| ≤ M := by
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
    refine ⟨(d : ℝ) ^ 2 * Mψ, fun p hp => ?_⟩
    have hn_norm : ‖g.tearNormal (G p)‖ = 1 := g.norm_tearNormal hp
    unfold h_coarea frobInner
    calc
      |∑ a : Fin d, ∑ b : Fin d,
          ψ (G p, p) a b * outerProd (g.tearNormal (G p)) (g.tearNormal (G p)) a b|
        ≤ ∑ a : Fin d, |∑ b : Fin d,
            ψ (G p, p) a b * outerProd (g.tearNormal (G p)) (g.tearNormal (G p)) a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ b : Fin d,
            |ψ (G p, p) a b * outerProd (g.tearNormal (G p)) (g.tearNormal (G p)) a b| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, Mψ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          have ha : |(g.tearNormal (G p)).ofLp a| ≤ 1 := by
            simpa [Real.norm_eq_abs, hn_norm] using PiLp.norm_apply_le (g.tearNormal (G p)) a
          have hb : |(g.tearNormal (G p)).ofLp b| ≤ 1 := by
            simpa [Real.norm_eq_abs, hn_norm] using PiLp.norm_apply_le (g.tearNormal (G p)) b
          have hab : |outerProd (g.tearNormal (G p)) (g.tearNormal (G p)) a b| ≤ 1 := by
            change |(g.tearNormal (G p)).ofLp a * (g.tearNormal (G p)).ofLp b| ≤ 1
            rw [abs_mul]
            nlinarith [abs_nonneg ((g.tearNormal (G p)).ofLp a),
              abs_nonneg ((g.tearNormal (G p)).ofLp b)]
          calc
            |ψ (G p, p) a b| * |outerProd (g.tearNormal (G p)) (g.tearNormal (G p)) a b|
              ≤ Mψ * 1 := mul_le_mul (hMψ (G p, p) a b) hab (abs_nonneg _) hMψ_nn
            _ = Mψ := mul_one _
      _ = (d : ℝ) ^ 2 * Mψ := by simp [sq, mul_assoc]
  -- Pointwise a.e. rank-one adjugate identity on `W_reg`
  have hae_G : ∀ᵐ p ∂volume, DifferentiableAt ℝ G p := by
    rw [hG_eq]
    exact legendreGrad_ae_differentiableAt S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
  have hcongr_coarea :
      ∫ p in W_reg, frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ p in W_reg, h_coarea p * jacobianCodimOne (fderivMatrix G p) ∂volume := by
    refine setIntegral_congr_ae hW_meas ?_
    filter_upwards [hae_G] with p hGp hp_reg
    have h2 := g.two_closures_of_mem_tear (G p) hp_reg.1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have ha' : G p ∈ closure (componentRegion G Y_comp a) := mem_closure_of_mem_activeClosures ha
    have hb' : G p ∈ closure (componentRegion G Y_comp b) := mem_closure_of_mem_activeClosures hb
    have hpair : ∃ i j : Fin k, i < j ∧
        G p ∈ closure (componentRegion G Y_comp i) ∧
        G p ∈ closure (componentRegion G Y_comp j) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, ha', hb'⟩
      · exact ⟨b, a, hgt, hb', ha'⟩
    obtain ⟨i, j, hij, hi_cl, hj_cl⟩ := hpair
    have hker_i := fderiv_legendreGrad_sub_eq_zero S hlam hφ_sc hφ_cont hGp (g.G_gradPhiAt i hi_cl)
    have hker_j := fderiv_legendreGrad_sub_eq_zero S hlam hφ_sc hφ_cont hGp (g.G_gradPhiAt j hj_cl)
    have hker_jump : (fderiv ℝ G p) (g.jumpGradPhi (G p)) = 0 := by
      rw [g.jumpGradPhi_eq hp_reg hij hi_cl hj_cl]
      have hrew : g.gradPhiAt j hj_cl - g.gradPhiAt i hi_cl =
          (g.gradPhiAt j hj_cl - p) - (g.gradPhiAt i hi_cl - p) := by abel
      rw [hrew, map_sub, hker_j, hker_i, sub_self]
    have hker_n : (fderivMatrix G p) *ᵥ (g.tearNormal (G p)).ofLp = 0 := by
      have h1 : (fderiv ℝ G p) (g.tearNormal (G p)) = 0 := by
        have hpos := g.norm_jumpGradPhi_pos hp_reg
        rw [g.jumpGradPhi_eq_norm_smul_tearNormal hp_reg, map_smul] at hker_jump
        exact (smul_eq_zero.mp hker_jump).resolve_left hpos.ne'
      rw [← toEuclideanLin_fderivMatrix] at h1
      ext c; exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp c) h1
    have hM_psd := fderivMatrix_legendreGrad_posSemidef S hlam hφ_sc hφ_cont hGp
    have hadj := adjugate_posSemidef_rank_one_ker hM_psd (g.norm_tearNormal hp_reg) hker_n
    rw [hadj]
    dsimp only [h_coarea]
    unfold frobInner
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcongr_coarea]
  -- Apply `ext_federer_coarea` to `G` on `W_reg → S0`
  have hcoarea := ext_federer_coarea hd hW_meas hW_fin hS0_rect hStruct.lipschitz_G
    (Set.image_preimage_subset G S0) hh_meas hh_bdd
  rw [hcoarea]
  -- Evaluate each fibre integral `W_reg ∩ G ⁻¹' {x} = segment ℝ p_i p_j`
  have hfibre :
      ∫ x in S0, (∫ p in W_reg ∩ G ⁻¹' {x}, h_coarea p
          ∂(μHE[1] : Measure (EuclideanSpace ℝ (Fin d))))
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ x in S0, ∫ t in Icc (0 : ℝ) 1,
          ‖g.jumpGradPhi x‖ *
            frobInner (ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
        ∂volume
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine setIntegral_congr_fun hS0_rect.1 fun x hx => ?_
    have h2 := g.two_closures_of_mem_tear x hx.1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have ha' : x ∈ closure (componentRegion G Y_comp a) := mem_closure_of_mem_activeClosures ha
    have hb' : x ∈ closure (componentRegion G Y_comp b) := mem_closure_of_mem_activeClosures hb
    have hpair : ∃ i j : Fin k, i < j ∧
        x ∈ closure (componentRegion G Y_comp i) ∧
        x ∈ closure (componentRegion G Y_comp j) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, ha', hb'⟩
      · exact ⟨b, a, hgt, hb', ha'⟩
    obtain ⟨i, j, hij, hi_cl, hj_cl⟩ := hpair
    let p_i := g.gradPhiAt i hi_cl
    let p_j := g.gradPhiAt j hj_cl
    have hseg_G : ∀ p ∈ segment ℝ p_i p_j, G p = x := by
      intro p hp
      rw [segment_eq_image] at hp
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
      have hxΩ : x ∈ S.Ω := interior_subset hx.1.1
      have hpi_sub : ∀ y ∈ S.Ω, φ x + ⟪p_i, y - x⟫ ≤ φ y := by
        have h1 : legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p_i = x := by
          rw [← hG_eq]; exact g.G_gradPhiAt i hi_cl
        exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
          hxΩ p_i).mpr h1
      have hpj_sub : ∀ y ∈ S.Ω, φ x + ⟪p_j, y - x⟫ ≤ φ y := by
        have h1 : legendreGrad S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam p_j = x := by
          rw [← hG_eq]; exact g.G_gradPhiAt j hj_cl
        exact (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
          hxΩ p_j).mpr h1
      rw [hG_eq]
      refine (subgradient_iff_legendreGrad_eq S.isCompact_Ω S.nonempty_Ω hφ_cont hφ_sc hlam
        hxΩ ((1 - t) • p_i + t • p_j)).mp fun y hy => ?_
      have h1 := mul_le_mul_of_nonneg_left (hpi_sub y hy) (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left (hpj_sub y hy) ht0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith
    have hfibre_eq : W_reg ∩ G ⁻¹' {x} = segment ℝ p_i p_j := by
      ext p
      constructor
      · intro ⟨hpW, hpGx⟩
        have hGp : G p = x := Set.mem_singleton_iff.mp hpGx
        exact hStruct.preimage_regular_tear_subset_segment p i j hij.ne hpW
          p_i (g.gradPhiAt_mem_Y i hi_cl) ((g.G_gradPhiAt i hi_cl).trans hGp.symm)
          p_j (g.gradPhiAt_mem_Y j hj_cl) ((g.G_gradPhiAt j hj_cl).trans hGp.symm)
      · intro hp_seg
        have hGp : G p = x := hseg_G p hp_seg
        exact ⟨by simpa [W_reg, hGp] using hx, hGp⟩
    have hjseg_eq : ∀ t : ℝ, g.jumpSegment x t = (1 - t) • p_i + t • p_j := by
      intro t
      have hx' : x ∈ tear g.Ω g.G g.Y \ junctions g.Ω g.G g.Y := hx
      have hSeq := g.activeClosures_eq_pair_of_mem_regular_tear hx' hij hi_cl hj_cl
      simp only [TearGeometry.jumpSegment, hx', ↓reduceDIte]
      set S_act := activeClosures g.G g.Y x
      have hne : S_act.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (g.two_closures_of_mem_tear x hx'.1))
      have hmin : S_act.min' hne = i := by
        apply le_antisymm (Finset.min'_le S_act i (by rw [hSeq]; simp))
        refine Finset.le_min' S_act hne i fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact le_rfl
        · exact hij.le
      have hmax : S_act.max' hne = j := by
        apply le_antisymm _ (Finset.le_max' S_act j (by rw [hSeq]; simp))
        refine Finset.max'_le S_act hne j fun m hm => ?_
        rw [hSeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hij.le
        · exact le_rfl
      have hpi_eq : g.gradPhiAt (S_act.min' hne)
          (by have hmem : S_act.min' hne ∈ S_act := S_act.min'_mem hne
              simpa [S_act, activeClosures] using hmem) = p_i :=
        g.gradPhiAt_unique i hi_cl (by rw [← hmin]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)
      have hpj_eq : g.gradPhiAt (S_act.max' hne)
          (by have hmem : S_act.max' hne ∈ S_act := S_act.max'_mem hne
              simpa [S_act, activeClosures] using hmem) = p_j :=
        g.gradPhiAt_unique j hj_cl (by rw [← hmax]; exact g.gradPhiAt_mem_Y _ _) (g.G_gradPhiAt _ _)
      rw [hpi_eq, hpj_eq]
    rw [hfibre_eq, setIntegral_segment_euclideanHausdorffMeasure_one p_i p_j h_coarea,
      ← g.jumpGradPhi_eq hx hij hi_cl hj_cl, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hGt : G ((1 - t) • p_i + t • p_j) = x :=
      hseg_G _ (segment_eq_image ℝ p_i p_j ▸ ⟨t, ht, rfl⟩)
    dsimp only [h_coarea]
    rw [hGt, hjseg_eq t]
  rw [hfibre]
  -- Extend from `S0 = Σ \ J` to `Σ` since `(μHE[d - 1]) J = 0`
  refine setIntegral_congr_set ?_
  have hjunc_sub : junctions S.Ω G Y_comp ⊆ tear S.Ω G Y_comp := fun _ hx => hx.1
  have hdiff1 : S0 \ tear S.Ω G Y_comp = ∅ := Set.sdiff_eq_empty.mpr Set.sdiff_subset
  have hdiff2 : tear S.Ω G Y_comp \ S0 = junctions S.Ω G Y_comp := by
    ext x; simp only [S0, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun h => ⟨hjunc_sub h, fun _ => h⟩⟩
  exact ae_eq_set.mpr ⟨by rw [hdiff1, measure_empty],
    by rw [hdiff2]; exact hStruct.hausdorff_junctions_eq_zero hd⟩

end PhiBHelpers

section LiftedHessianPhiB

/-- **Lemma B.2 (b) (`lem:lifted-hessian-phi:b`, `appendices/liftedHessians.tex:317-320`),
parameterized by `hStruct : JumpStructureProps S Y_comp φ lam Lam`:**
bulk-plus-surface splitting of `Γ_φ` under `d ≥ 2`, `(H1)`, `(J)`, and `JumpStructureProps`. -/
theorem lem_lifted_hessian_phi_b_of_struct {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (hStruct : JumpStructureProps S Y_comp φ lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ) :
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
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro g R
  have hφ_cont : ContinuousOn φ S.Ω := (hφ.continuous hY hν).continuousOn
  have hφ_sc : StrongConvexOn S.Ω lam φ :=
    (ext_distHessian_lower_iff_strongConvexOn S.isCompact_Ω S.convex_Ω S.nonempty_interior_Ω
      hφ_cont lam).mp hJ.distHessian_lower
  -- Step 1: Apply `lem_lifted_hessian_phi_a`
  have hphi_a := lem_lifted_hessian_phi_a S hJ.lam_pos hφ_sc hφ_cont ψ hψ_cont hψ_supp hψ_sub
  let G := gradient (legendreConj S.Ω φ)
  have hR_eq : R = moreauProx S.Ω φ S.isCompact_Ω S.nonempty_Ω hφ_cont
      (hφ_sc.convexOn (fun _ => by have := hJ.lam_pos; positivity)) := rfl
  rw [hR_eq, hphi_a]
  -- Step 2: Global integrability of `p ↦ ψ(G p, p) : adj(DG p)` and restriction to `G ⁻¹' int Ω`
  have hint_all : Integrable
      (fun p => frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate) volume := by
    obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_closedBall (0 : _ × _)
    have hsupp : Function.support (fun p => frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      intro p hp
      by_contra hnot
      apply hp
      have h0 : ψ (G p, p) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hle : dist (G p, p) (0 : _ × _) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
        rw [Prod.dist_eq] at hle
        simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right] at hle
        exact hnot (Metric.mem_closedBall.mpr
          (by rw [dist_zero_right]; exact (le_max_right _ _).trans hle))
      simp [h0, frobInner]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
    have : Fact (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) < ⊤) :=
      ⟨(isCompact_closedBall _ _).measure_lt_top⟩
    unfold frobInner
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    have hcont_ab : Continuous (fun p => ψ (G p, p) a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp
        (hψ_cont.comp (hStruct.lipschitz_G.continuous.prodMk continuous_id)))
    refine Integrable.mono'
      (integrable_const (Mψ * ((d.factorial : ℝ) * (max (lam⁻¹) 1) ^ d)))
      (hcont_ab.aestronglyMeasurable.mul
        (measurable_fderivMatrix_adjugate_entry G a b).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hadj_le : |(fderivMatrix G p).adjugate a b| ≤
        (d.factorial : ℝ) * (max (lam⁻¹) 1) ^ d :=
      abs_fderivMatrix_adjugate_le_of_lipschitzWith hStruct.lipschitz_G p a b
    exact mul_le_mul (hMψ (G p, p) a b) hadj_le (abs_nonneg _) hMψ_nn
  have hres_int :
      ∫ p : EuclideanSpace ℝ (Fin d),
        frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ p in G ⁻¹' (interior S.Ω),
        frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    have h0 : ψ (G p, p) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hp (hψ_sub hmem).1
    simp [h0, frobInner]
  rw [hres_int]
  -- Step 3: Split `G ⁻¹' (interior S.Ω)` into bulk `⋃ l, G⁻¹(Ω_l)`, junctions `G⁻¹(J)`,
  -- and regular tear `G⁻¹(Σ \ J)`
  have hmeas_sets := measurableSet_tear_and_junctions hStruct
  set W_bulk := G ⁻¹' (interior S.Ω \ tear S.Ω G Y_comp)
  set W_junc := G ⁻¹' junctions S.Ω G Y_comp
  set W_reg := G ⁻¹' (tear S.Ω G Y_comp \ junctions S.Ω G Y_comp)
  have hW_bulk_meas : MeasurableSet W_bulk :=
    hStruct.lipschitz_G.continuous.measurable hStruct.isOpen_bulk.measurableSet
  have hW_junc_meas : MeasurableSet W_junc :=
    hStruct.lipschitz_G.continuous.measurable hmeas_sets.2.1
  have hW_reg_meas : MeasurableSet W_reg :=
    hStruct.lipschitz_G.continuous.measurable hmeas_sets.2.2
  have hpart : G ⁻¹' (interior S.Ω) = (W_bulk ∪ W_junc) ∪ W_reg := by
    ext p
    simp only [W_bulk, W_junc, W_reg, Set.mem_union, Set.mem_preimage, Set.mem_sdiff]
    constructor
    · intro hp
      by_cases ht : G p ∈ tear S.Ω G Y_comp
      · by_cases hj : G p ∈ junctions S.Ω G Y_comp
        · exact Or.inl (Or.inr hj)
        · exact Or.inr ⟨ht, hj⟩
      · exact Or.inl (Or.inl ⟨hp, ht⟩)
    · rintro ((⟨hp, _⟩ | hj) | ⟨ht, _⟩)
      · exact hp
      · exact hj.1.1
      · exact ht.1
  have hdisj_bj : Disjoint W_bulk W_junc := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hp1.2 hp2.1
  have hdisj_bj_r : Disjoint (W_bulk ∪ W_junc) W_reg := by
    rw [Set.disjoint_left]
    rintro p (hp1 | hp2) hp3
    · exact hp1.2 hp3.1
    · exact hp3.2 hp2
  rw [hpart, setIntegral_union hdisj_bj_r hW_reg_meas hint_all.integrableOn hint_all.integrableOn,
    setIntegral_union hdisj_bj hW_junc_meas hint_all.integrableOn hint_all.integrableOn]
  -- Step 4: Evaluate each of the three pieces
  have hbulk_eq :
      ∫ p in W_bulk, frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ x in interior S.Ω \ tear S.Ω G Y_comp,
        frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x) ∂volume := by
    have hΩ_union : interior S.Ω \ tear S.Ω G Y_comp =
        ⋃ l ∈ (Finset.univ : Finset (Fin k)), componentRegion G Y_comp l := by
      ext x
      simp only [tear, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_and,
        not_not]
      constructor
      · rintro ⟨hx, h⟩; exact h hx
      · rintro ⟨l, hl⟩; exact ⟨hStruct.componentRegion_subset_interior l hl, fun _ => ⟨l, hl⟩⟩
    have hW_union : W_bulk =
        ⋃ l ∈ (Finset.univ : Finset (Fin k)), G ⁻¹' componentRegion G Y_comp l := by
      ext p
      simp only [W_bulk, hΩ_union, Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left]
    have hW_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
        (Function.onFun Disjoint (fun l => G ⁻¹' componentRegion G Y_comp l)) := by
      intro i _ j _ hij
      exact (hStruct.pairwise_disjoint_componentRegion hij).preimage G
    have hΩ_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise
        (Function.onFun Disjoint (componentRegion G Y_comp)) := fun i _ j _ hij =>
      hStruct.pairwise_disjoint_componentRegion hij
    have hint_Ω : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        IntegrableOn (fun x => frobInner (ψ (x, gradient φ x)) (hessianMatrix φ x))
          (componentRegion G Y_comp l) volume := by
      intro l _
      obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_entry_bound_of_compact_support hψ_cont hψ_supp
      have hlam := hStruct.lam_pos
      have hLam := hlam.trans_le hStruct.lam_le_Lam
      let LLam : ℝ≥0 := ⟨Lam, hLam.le⟩
      have hgrad_lip : LipschitzOnWith LLam (gradient φ) (componentRegion G Y_comp l) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro x hx y hy
        have hx' := hStruct.gradient_on_componentRegion l x hx
        have hy' := hStruct.gradient_on_componentRegion l y hy
        have hlow := hStruct.lower_lipschitz_G_on_Y l (gradient φ x) hx'.1 (gradient φ y) hy'.1
        rw [hx'.2, hy'.2] at hlow
        have hmul := mul_le_mul_of_nonneg_left hlow hLam.le
        rw [← mul_assoc, mul_inv_cancel₀ hLam.ne', one_mul] at hmul
        exact hmul
      have hΩl_sub_bulk : componentRegion G Y_comp l ⊆ interior S.Ω \ tear S.Ω G Y_comp :=
        fun x hx => ⟨hStruct.componentRegion_subset_interior l hx,
          fun ht => ht.2 (Set.mem_iUnion.mpr ⟨l, hx⟩)⟩
      have hae_H := ae_restrict_of_ae_restrict_of_subset hΩl_sub_bulk hStruct.hessian_bounds_ae
      have hΩl_fin : volume (componentRegion G Y_comp l) < ⊤ :=
        (measure_mono (fun x hx => interior_subset
          (hStruct.componentRegion_subset_interior l hx))).trans_lt S.isCompact_Ω.measure_lt_top
      have : Fact (volume (componentRegion G Y_comp l) < ⊤) := ⟨hΩl_fin⟩
      unfold frobInner
      refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
      have hcont_ab : ContinuousOn (fun x => ψ (x, gradient φ x) a b)
          (componentRegion G Y_comp l) :=
        ((continuous_apply b).comp ((continuous_apply a).comp hψ_cont)).comp_continuousOn
          (continuousOn_id.prodMk hgrad_lip.continuousOn)
      refine Integrable.mono' (integrable_const (Mψ * (2 * Lam)))
        ((hcont_ab.aestronglyMeasurable (hStruct.isOpen_componentRegion l).measurableSet).mul
          (measurable_fderivMatrix_entry (gradient φ) a b).aestronglyMeasurable) ?_
      filter_upwards [hae_H] with x ⟨hH_herm, hH_lo, hH_hi⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMψ (x, gradient φ x) a b)
        (abs_entry_le_two_mul_of_loewner_bounds hlam hH_herm hH_lo hH_hi a b)
        (abs_nonneg _) hMψ_nn
    rw [hW_union, hΩ_union,
      integral_biUnion_finset Finset.univ
        (fun l _ => (hStruct.isOpen_componentRegion l).measurableSet.preimage
          hStruct.lipschitz_G.continuous.measurable)
        hW_disj (fun _ _ => hint_all.integrableOn),
      integral_biUnion_finset Finset.univ
        (fun l _ => (hStruct.isOpen_componentRegion l).measurableSet)
        hΩ_disj hint_Ω]
    refine Finset.sum_congr rfl fun l _ =>
      liftedHessian_phi_b_bulk_piece S hφ_sc hφ_cont hStruct ψ hψ_cont hψ_supp l
  have hjunc_eq :
      ∫ p in W_junc, frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume = 0 :=
    liftedHessian_phi_b_junction_piece S hφ_sc hφ_cont hJ hStruct ψ
  have hreg_eq :
      ∫ p in W_reg, frobInner (ψ (G p, p)) (fderivMatrix G p).adjugate ∂volume =
      ∫ x in tear S.Ω G Y_comp,
        ∫ t in Icc (0 : ℝ) 1,
          ‖g.jumpGradPhi x‖ *
            frobInner (ψ (x, g.jumpSegment x t)) (outerProd (g.tearNormal x) (g.tearNormal x))
        ∂volume
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) :=
    liftedHessian_phi_b_regular_tear_piece hd S hφ_sc hφ_cont hJ hStruct ψ hψ_cont hψ_supp
  rw [hbulk_eq, hjunc_eq, add_zero, hreg_eq]
  rfl

/-- **Lemma B.2 (b) (`lem:lifted-hessian-phi:b`, `appendices/liftedHessians.tex:317-320`):**
Bulk-plus-surface splitting of `Γ_φ` under `(H1)` and `(J)`:
`∫ ψ : dΓ_φ = ∫_{int Ω \ Σ} ψ(x, ∇φ(x)) : H(x) dx +
  ∫_Σ ∫_0^1 |[∇φ](x)| ψ(x, σ(x, t)) : (n ⊗ n) dt dH^{d-1}(x)`. -/
theorem lem_lifted_hessian_phi_b {d k : ℕ} (hd : 2 ≤ d)
    (S : SourceData d)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hν : ν Yᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsBrenierPotential S Y ν φ)
    {Y_comp : Fin k → Set (EuclideanSpace ℝ (Fin d))} {lam Lam : ℝ}
    (hJ : JumpTransportHypotheses S ν φ Y_comp lam Lam)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ interior S.Ω ×ˢ Set.univ) :
    let hStruct := lem_jump_structure hd S hY hν hφ hJ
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
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) := by
  exact lem_lifted_hessian_phi_b_of_struct hd S hY hν hφ hJ
    (lem_jump_structure hd S hY hν hφ hJ) ψ hψ_cont hψ_supp hψ_sub

end LiftedHessianPhiB

end LaguerreLaplacian
