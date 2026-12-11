/-
Copyright (c) 2026 Liam Llamazares. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liam Llamazares
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finite Closed Cover Lipschitz Lemma and Affine Lift (`lem:jump-lift-lipschitz`)

This file formalizes:
1. The segment-subdivision lemma on a finite closed cover of a convex set
   (`lipschitzOnWith_of_finite_closed_cover`, `lipschitzWith_of_finite_closed_cover`;
   `appendices/liftedHessians.tex`, lines 477--480).
2. The tear geometry interface (`componentRegion`, `tear`, `activeClosures`, `junctions`,
   `tearBoundary`, `TearGeometry`), the affine lift `TearGeometry.affineLift` (`eq:lift`),
   its characterizations, and the global Lipschitz continuity theorem `jump_lift_lipschitz`
   (`appendices/liftedHessians.tex`, lines 452--481;
   `sections/discontinuoustransport.tex`, lines 101--159, 400--412).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace LaguerreLaplacian

section JumpLiftLipschitz

private lemma dist_le_of_finite_closed_cover_Icc
    {ι F : Type*} [PseudoMetricSpace F]
    {g : ℝ → F} {A : ι → Set ℝ} {M : ℝ}
    (hclosed : ∀ i, IsClosed (A i))
    (hlip : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, dist (g u) (g v) ≤ M * |v - u|) :
    ∀ {n : ℕ} (S : Finset ι), S.card = n →
      ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ ⋃ i ∈ S, A i →
        dist (g a) (g b) ≤ M * (b - a) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS a b hab hcov
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
    have ha : a ∈ ⋃ i ∈ S, A i := hcov ⟨le_rfl, hab⟩
    simp [hSempty] at ha
  | succ n ih =>
    intro S hS a b hab hcov
    have ha : a ∈ ⋃ i ∈ S, A i := hcov ⟨le_rfl, hab⟩
    simp only [Set.mem_iUnion, exists_prop] at ha
    obtain ⟨i₀, hi₀S, ha_i₀⟩ := ha
    let T : Set ℝ := A i₀ ∩ Icc a b
    have hT_compact : IsCompact T := isCompact_Icc.inter_left (hclosed i₀)
    have hT_ne : T.Nonempty := ⟨a, ha_i₀, le_rfl, hab⟩
    let c : ℝ := sSup T
    have hc_mem : c ∈ T := hT_compact.sSup_mem hT_ne
    have hc_i₀ : c ∈ A i₀ := hc_mem.1
    have hac : a ≤ c := hc_mem.2.1
    have hcb : c ≤ b := hc_mem.2.2
    have h_ac : dist (g a) (g c) ≤ M * (c - a) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hac)] using hlip i₀ a ha_i₀ c hc_i₀
    rcases eq_or_lt_of_le hcb with hc_eq | hcb_lt
    · rw [← hc_eq]
      exact h_ac
    · have hIoc_sub : Ioc c b ⊆ ⋃ i ∈ S.erase i₀, A i := by
        intro t ht
        have ht_in : t ∈ ⋃ i ∈ S, A i := hcov ⟨hac.trans ht.1.le, ht.2⟩
        simp only [Set.mem_iUnion, exists_prop] at ht_in ⊢
        obtain ⟨i, hiS, hti⟩ := ht_in
        refine ⟨i, Finset.mem_erase.mpr ⟨?_, hiS⟩, hti⟩
        rintro rfl
        have hT_bdd : BddAbove T := ⟨b, fun y hy ↦ hy.2.2⟩
        have hle : t ≤ c := le_csSup hT_bdd ⟨hti, hac.trans ht.1.le, ht.2⟩
        exact not_lt_of_ge hle ht.1
      have hU_closed : IsClosed (⋃ i ∈ S.erase i₀, A i) :=
        (S.erase i₀).finite_toSet.isClosed_biUnion fun i _ ↦ hclosed i
      have hIcc_sub : Icc c b ⊆ ⋃ i ∈ S.erase i₀, A i := by
        rw [← closure_Ioc hcb_lt.ne]
        exact closure_minimal hIoc_sub hU_closed
      have hcard : (S.erase i₀).card = n := by
        rw [Finset.card_erase_of_mem hi₀S, hS]
        rfl
      have h_cb : dist (g c) (g b) ≤ M * (b - c) := ih (S.erase i₀) hcard hcb hIcc_sub
      calc dist (g a) (g b)
          ≤ dist (g a) (g c) + dist (g c) (g b) := dist_triangle (g a) (g c) (g b)
        _ ≤ M * (c - a) + M * (b - c) := add_le_add h_ac h_cb
        _ = M * (b - a) := by ring

/-- Companion segment-subdivision lemma (`appendices/liftedHessians.tex`, lines 477--480):
if `f` from a real normed space to a pseudometric space is `K`-Lipschitz on every piece of a
finite closed cover of a convex set `s`, then `f` is `K`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_finite_closed_cover
    {ι E F : Type*} [Finite ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F]
    {s : Set E} (hs : Convex ℝ s)
    {C : ι → Set E} (hclosed : ∀ i, IsClosed (C i))
    (hcover : s ⊆ ⋃ i, C i)
    {f : E → F} {K : ℝ≥0}
    (hlip : ∀ i, LipschitzOnWith K f (C i)) :
    LipschitzOnWith K f s := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_sub : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_dist : ∀ u v : ℝ, dist (γ u) (γ v) = |v - u| * dist x y := by
    intro u v
    have hdiff : γ u - γ v = (v - u) • (x - y) := by
      dsimp [γ]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  have hres := dist_le_of_finite_closed_cover_Icc
    (g := f ∘ γ) (A := fun i ↦ γ ⁻¹' C i) (M := (K : ℝ) * dist x y)
    (fun i ↦ (hclosed i).preimage hγ_cont)
    (fun i u hu v hv ↦ by
      have h1 := (hlip i).dist_le_mul (γ u) hu (γ v) hv
      rw [hγ_dist u v] at h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1)
    Finset.univ rfl (zero_le_one : (0 : ℝ) ≤ 1)
    (fun t ht ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (hγ_sub t ht))
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simpa [Function.comp, hγ0, hγ1] using hres

/-- Global specialization of `lipschitzOnWith_of_finite_closed_cover` to `s = Set.univ`. -/
theorem lipschitzWith_of_finite_closed_cover
    {ι E F : Type*} [Finite ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F]
    {C : ι → Set E} (hclosed : ∀ i, IsClosed (C i))
    (hcover : Set.univ ⊆ ⋃ i, C i)
    {f : E → F} {K : ℝ≥0}
    (hlip : ∀ i, LipschitzOnWith K f (C i)) :
    LipschitzWith K f :=
  lipschitzOnWith_univ.mp <|
    lipschitzOnWith_of_finite_closed_cover convex_univ hclosed hcover hlip

/-- Source region `Ω_l := G(int Y_l)` corresponding to the `l`-th target component
(`sections/discontinuoustransport.tex`, line 101). -/
def componentRegion {d k : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Fin k → Set (EuclideanSpace ℝ (Fin d))) (l : Fin k) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  G '' interior (Y l)

/-- The tear (jump set) `Σ := int Ω \ ⋃_l Ω_l`
(`sections/discontinuoustransport.tex`, line 103). -/
def tear {d k : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  interior Ω \ ⋃ l, componentRegion G Y l

/-- The finset of component indices `l` whose closure `closure Ω_l` contains `x`. -/
noncomputable def activeClosures {d k : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin k) :=
  letI := Classical.decPred fun l ↦ x ∈ closure (componentRegion G Y l)
  Finset.univ.filter fun l ↦ x ∈ closure (componentRegion G Y l)

/-- The junction set `J := {x ∈ Σ | x lies in at least three closures closure Ω_l}`
(`sections/discontinuoustransport.tex`, line 105). -/
def junctions {d k : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ tear Ω G Y | 3 ≤ (activeClosures G Y x).card}

/-- The boundary trace of the tear `∂Σ := closure Σ ∩ frontier Ω`
(`sections/discontinuoustransport.tex`, lines 157 and 352). -/
def tearBoundary {d k : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  closure (tear Ω G Y) ∩ frontier Ω

/-- Geometric interface established by `(H1)`, `(J)`, and `lem:jump-structure` (a), (b), (d)
needed to define the affine lift `ṽ` (`eq:lift`) and prove `lem:jump-lift-lipschitz`. -/
structure TearGeometry (d k : ℕ) where
  /-- Source domain `Ω ⊂ ℝ^d`. -/
  Ω : Set (EuclideanSpace ℝ (Fin d))
  /-- Target components `Y_1, ..., Y_k ⊂ ℝ^d`. -/
  Y : Fin k → Set (EuclideanSpace ℝ (Fin d))
  /-- Dual transport gradient `G = ∇φ* : ℝ^d → ℝ^d`. -/
  G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- `(H1)`: `Ω` is compact. -/
  isCompact_Ω : IsCompact Ω
  /-- `(J)`: each target component `Y_l` is compact. -/
  isCompact_Y : ∀ l, IsCompact (Y l)
  /-- `(J)`: each `Y_l` is the closure of its interior. -/
  closure_interior_Y : ∀ l, closure (interior (Y l)) = Y l
  /-- `(J)`: the target components `Y_1, ..., Y_k` are pairwise disjoint. -/
  disjoint_Y : Pairwise (Function.onFun Disjoint Y)
  /-- `lem:jump-structure` (a): `∇φ*(ℝ^d) ⊆ Ω`. -/
  mapsTo_G : ∀ p, G p ∈ Ω
  /-- `lem:jump-structure` (a): `∇φ*` is globally Lipschitz on `ℝ^d`. -/
  lipschitz_G : ∃ L : ℝ≥0, LipschitzWith L G
  /-- `lem:jump-structure` (a) (`eq:bilipschitz-Y`): `∇φ*` is uniformly expansive on each `Y_l`. -/
  lower_lipschitz_G_on_Y : ∃ c : ℝ, 0 < c ∧
    ∀ l, ∀ p ∈ Y l, ∀ q ∈ Y l, c * dist p q ≤ dist (G p) (G q)
  /-- `lem:jump-structure` (a) + `eq:subgradient-inverse`: points mapped into `Ω_l` lie in `Y_l`. -/
  preimage_componentRegion_subset : ∀ l p, G p ∈ componentRegion G Y l → p ∈ Y l
  /-- `lem:jump-structure` (b): the closures `closure Ω_l` cover `Ω`. -/
  cover_Ω : Ω ⊆ ⋃ l, closure (componentRegion G Y l)
  /-- `lem:jump-structure` (b) (`eq:two-closures`): distinct closures meet only in `closure Σ`. -/
  inter_closure_subset_closure_tear : ∀ i j, i ≠ j →
    closure (componentRegion G Y i) ∩ closure (componentRegion G Y j) ⊆ closure (tear Ω G Y)
  /-- `lem:jump-structure` (b): every point of `Σ` lies in at least two closures `closure Ω_l`. -/
  two_closures_of_mem_tear : ∀ x ∈ tear Ω G Y, 2 ≤ (activeClosures G Y x).card
  /-- `lem:jump-structure` (d) (`eq:jump-segment`) + `eq:subgradient-inverse`: the preimage
  under `G` of a non-junction tear point in `closure Ω_i ∩ closure Ω_j` lies on the segment
  joining its unique preimages in `Y_i` and `Y_j`. -/
  preimage_regular_tear_subset_segment :
    ∀ p i j, i ≠ j →
      G p ∈ tear Ω G Y \ junctions Ω G Y →
      ∀ p_i ∈ Y i, G p_i = G p →
      ∀ p_j ∈ Y j, G p_j = G p →
      p ∈ segment ℝ p_i p_j

namespace TearGeometry

variable {d k : ℕ} (g : TearGeometry d k)

lemma continuous_G : Continuous g.G := by
  rcases g.lipschitz_G with ⟨L, hL⟩
  exact hL.continuous

lemma activeClosures_nonempty (p : EuclideanSpace ℝ (Fin d)) :
    (activeClosures g.G g.Y (g.G p)).Nonempty := by
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (g.cover_Ω (g.mapsTo_G p))
  exact ⟨l, by simpa [activeClosures] using hl⟩

lemma image_Y_eq_closure_componentRegion (l : Fin k) :
    g.G '' g.Y l = closure (componentRegion g.G g.Y l) := by
  apply Set.Subset.antisymm
  · rw [← g.closure_interior_Y l]
    exact image_closure_subset_closure_image g.continuous_G
  · have hclosed : IsClosed (g.G '' g.Y l) :=
      ((g.isCompact_Y l).image g.continuous_G).isClosed
    exact closure_minimal (Set.image_mono interior_subset) hclosed

lemma existsUnique_preimage_in_Y (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (componentRegion g.G g.Y l)) :
    ∃! q, q ∈ g.Y l ∧ g.G q = x := by
  rw [← g.image_Y_eq_closure_componentRegion l] at hx
  rcases hx with ⟨q, hqY, hqG⟩
  refine ⟨q, ⟨hqY, hqG⟩, ?_⟩
  rintro q' ⟨hq'Y, hq'G⟩
  rcases g.lower_lipschitz_G_on_Y with ⟨c, hc, hbilip⟩
  have hle : c * dist q' q ≤ 0 := by
    simpa [hq'G, hqG] using hbilip l q' hq'Y q hqY
  have hdist : dist q' q ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  exact dist_le_zero.mp hdist

/-- The inverse map `∇φ_l : closure Ω_l → Y_l` of `G = ∇φ*` on `Y_l`
(`lem:jump-structure` (a)), constructed via the proved unique preimage in `Y_l`. -/
noncomputable def gradPhiAt (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (componentRegion g.G g.Y l)) : EuclideanSpace ℝ (Fin d) :=
  (g.existsUnique_preimage_in_Y l hx).exists.choose

lemma gradPhiAt_mem_Y (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (componentRegion g.G g.Y l)) :
    g.gradPhiAt l hx ∈ g.Y l :=
  (g.existsUnique_preimage_in_Y l hx).exists.choose_spec.1

lemma G_gradPhiAt (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (componentRegion g.G g.Y l)) :
    g.G (g.gradPhiAt l hx) = x :=
  (g.existsUnique_preimage_in_Y l hx).exists.choose_spec.2

lemma gradPhiAt_unique (l : Fin k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (componentRegion g.G g.Y l))
    {q : EuclideanSpace ℝ (Fin d)} (hqY : q ∈ g.Y l) (hqG : g.G q = x) :
    q = g.gradPhiAt l hx :=
  (g.existsUnique_preimage_in_Y l hx).unique ⟨hqY, hqG⟩ ⟨g.gradPhiAt_mem_Y l hx, g.G_gradPhiAt l hx⟩

/-- The affine lift `ṽ : ℝ^d → ℝ` (`sections/discontinuoustransport.tex`, `eq:lift`).
At `p ∈ ℝ^d` with `x = G(p)`:
- if `x ∉ Σ \ O`, `ṽ(p) = v_i(x)` is the common value of the continuous extensions
  `v_l = extendFrom Ω_l v` for every active closure `x ∈ closure Ω_l`;
- if `x ∈ Σ \ O`, `x` lies in exactly two closures `closure Ω_i, closure Ω_j` (`i < j`),
  `p` lies on the segment `[∇φ_i(x), ∇φ_j(x)]` at parameter
  `t = ‖p - ∇φ_i(x)‖ / ‖∇φ_j(x) - ∇φ_i(x)‖`, and `ṽ(p) = (1 - t) v_i(x) + t v_j(x)`. -/
noncomputable def affineLift
    (O : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  letI := Classical.dec (g.G p ∈ tear g.Ω g.G g.Y \ O)
  let x := g.G p
  let S := activeClosures g.G g.Y x
  have hne : S.Nonempty := g.activeClosures_nonempty p
  let i := S.min' hne
  let j := S.max' hne
  have hi : x ∈ closure (componentRegion g.G g.Y i) := by
    have hmem : i ∈ S := S.min'_mem hne
    simpa [S, activeClosures] using hmem
  have hj : x ∈ closure (componentRegion g.G g.Y j) := by
    have hmem : j ∈ S := S.max'_mem hne
    simpa [S, activeClosures] using hmem
  if x ∈ tear g.Ω g.G g.Y \ O then
    let p_i := g.gradPhiAt i hi
    let p_j := g.gradPhiAt j hj
    let t := ‖p - p_i‖ / ‖p_j - p_i‖
    (1 - t) * extendFrom (componentRegion g.G g.Y i) v x +
      t * extendFrom (componentRegion g.G g.Y j) v x
  else
    extendFrom (componentRegion g.G g.Y i) v x

private lemma extendFrom_eq_zero_of_mem_open {l : Fin k}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx_cl : x ∈ closure (componentRegion g.G g.Y l)) (hxO : x ∈ O) :
    extendFrom (componentRegion g.G g.Y l) v x = 0 := by
  apply extendFrom_eq hx_cl
  have hmem : O ∩ componentRegion g.G g.Y l ∈ 𝓝[componentRegion g.G g.Y l] x := by
    rw [Set.inter_comm]
    exact inter_mem_nhdsWithin (componentRegion g.G g.Y l) (hO.mem_nhds hxO)
  exact tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem fun y hy ↦ (hv_zero y hy).symm)

private lemma mem_tear_of_two_closures {x : EuclideanSpace ℝ (Fin d)}
    (hx_int : x ∈ interior g.Ω) (hcard : 2 ≤ (activeClosures g.G g.Y x).card) :
    x ∈ tear g.Ω g.G g.Y := by
  refine ⟨hx_int, ?_⟩
  rintro ⟨_, ⟨l, rfl⟩, hxl⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard)
  have hpick : ∃ m ∈ activeClosures g.G g.Y x, m ≠ l := by
    by_cases hil : i = l
    · exact ⟨j, hj, hil ▸ hij.symm⟩
    · exact ⟨i, hi, hil⟩
  rcases hpick with ⟨m, hm, hml⟩
  have hxm : x ∈ closure (componentRegion g.G g.Y m) := by
    simpa [activeClosures] using hm
  rw [← g.image_Y_eq_closure_componentRegion m] at hxm
  rcases hxm with ⟨q, hqYm, hqG⟩
  have hqYl : q ∈ g.Y l := g.preimage_componentRegion_subset l q (hqG.symm ▸ hxl)
  exact Set.disjoint_left.mp (g.disjoint_Y hml) hqYm hqYl

/-- Choice-independence characterization of `affineLift` outside `Σ \ O`
(`sections/discontinuoustransport.tex`, line 404 & `eq:lift`):
whenever `G(p) ∉ Σ \ O`, `ṽ(p)` equals `v_l(G(p))` for every `l` with `G(p) ∈ closure Ω_l`. -/
lemma affineLift_eq_of_not_mem_tear_sdiff
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : g.G p ∉ tear g.Ω g.G g.Y \ O)
    {l : Fin k} (hl : g.G p ∈ closure (componentRegion g.G g.Y l)) :
    g.affineLift O v p = extendFrom (componentRegion g.G g.Y l) v (g.G p) := by
  simp only [affineLift, hp, ↓reduceIte]
  set x := g.G p
  set S := activeClosures g.G g.Y x
  have hne : S.Nonempty := g.activeClosures_nonempty p
  set i := S.min' hne
  have hi : x ∈ closure (componentRegion g.G g.Y i) := by
    have hmem : i ∈ S := S.min'_mem hne
    simpa [S, activeClosures] using hmem
  by_cases hil : i = l
  · subst hil; rfl
  · have hxO : x ∈ O := by
      have hx_cl_tear : x ∈ closure (tear g.Ω g.G g.Y) :=
        g.inter_closure_subset_closure_tear i l hil ⟨hi, hl⟩
      have hxΩ : x ∈ g.Ω := g.mapsTo_G p
      by_cases hx_int : x ∈ interior g.Ω
      · have hcard : 2 ≤ S.card := by
          have hiS : i ∈ S := S.min'_mem hne
          have hlS : l ∈ S := by simpa [S, activeClosures] using hl
          have hsub : ({i, l} : Finset (Fin k)) ⊆ S := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> assumption
          calc 2 = ({i, l} : Finset (Fin k)).card := (Finset.card_pair hil).symm
            _ ≤ S.card := Finset.card_le_card hsub
        have hx_tear : x ∈ tear g.Ω g.G g.Y := g.mem_tear_of_two_closures hx_int hcard
        by_contra hxnotO
        exact hp ⟨hx_tear, hxnotO⟩
      · have hx_fr : x ∈ frontier g.Ω := ⟨subset_closure hxΩ, hx_int⟩
        exact hZO (Or.inr ⟨hx_cl_tear, hx_fr⟩)
    rw [g.extendFrom_eq_zero_of_mem_open hO (hv_zero i) hi hxO,
      g.extendFrom_eq_zero_of_mem_open hO (hv_zero l) hl hxO]

/-- Characterization of `affineLift` on `Σ \ O`
(`sections/discontinuoustransport.tex`, `eq:lift`):
whenever `x = G(p) ∈ Σ \ O`, `i < j`, `x ∈ closure Ω_i ∩ closure Ω_j`, and
`p = (1 - t) • ∇φ_i(x) + t • ∇φ_j(x)` with `t ∈ [0, 1]`, we have
`ṽ(p) = (1 - t) v_i(x) + t v_j(x)`. -/
lemma affineLift_eq_of_mem_tear_sdiff
    {O : Set (EuclideanSpace ℝ (Fin d))}
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : g.G p ∈ tear g.Ω g.G g.Y \ O)
    {i j : Fin k} (hij : i < j)
    (hi : g.G p ∈ closure (componentRegion g.G g.Y i))
    (hj : g.G p ∈ closure (componentRegion g.G g.Y j))
    {t : ℝ} (ht0 : 0 ≤ t)
    (hseg : p = (1 - t) • g.gradPhiAt i hi + t • g.gradPhiAt j hj) :
    g.affineLift O v p =
      (1 - t) * extendFrom (componentRegion g.G g.Y i) v (g.G p) +
        t * extendFrom (componentRegion g.G g.Y j) v (g.G p) := by
  simp only [affineLift, hp, ↓reduceIte]
  set x := g.G p
  set S := activeClosures g.G g.Y x
  have hne : S.Nonempty := g.activeClosures_nonempty p
  have hiS : i ∈ S := by simpa [S, activeClosures] using hi
  have hjS : j ∈ S := by simpa [S, activeClosures] using hj
  have hnotJ : x ∉ junctions g.Ω g.G g.Y := fun hJ ↦ hp.2 (hZO (Or.inl hJ))
  have hcard_le : S.card ≤ 2 := by
    by_contra hgt
    exact hnotJ ⟨hp.1, Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)⟩
  have hsub : ({i, j} : Finset (Fin k)) ⊆ S := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hSeq : S = {i, j} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hij.ne]
    exact hcard_le
  have hmin : S.min' hne = i := by
    apply le_antisymm
    · exact Finset.min'_le S i hiS
    · refine Finset.le_min' S hne i fun m hm ↦ ?_
      rw [hSeq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact le_rfl
      · exact hij.le
  have hmax : S.max' hne = j := by
    apply le_antisymm
    · refine Finset.max'_le S hne j fun m hm ↦ ?_
      rw [hSeq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hij.le
      · exact le_rfl
    · exact Finset.le_max' S j hjS
  have hne_pts : g.gradPhiAt j hj - g.gradPhiAt i hi ≠ 0 := by
    intro h0
    have heq : g.gradPhiAt j hj = g.gradPhiAt i hi := sub_eq_zero.mp h0
    have hmem_i : g.gradPhiAt j hj ∈ g.Y i := heq ▸ g.gradPhiAt_mem_Y i hi
    exact Set.disjoint_left.mp (g.disjoint_Y hij.ne) hmem_i (g.gradPhiAt_mem_Y j hj)
  have hnorm_pos : ‖g.gradPhiAt j hj - g.gradPhiAt i hi‖ ≠ 0 := norm_ne_zero_iff.mpr hne_pts
  have hsub_p : p - g.gradPhiAt i hi = t • (g.gradPhiAt j hj - g.gradPhiAt i hi) := by
    rw [hseg, sub_smul, one_smul, smul_sub]
    abel
  have ht_eq : ‖p - g.gradPhiAt i hi‖ / ‖g.gradPhiAt j hj - g.gradPhiAt i hi‖ = t := by
    rw [hsub_p, norm_smul, Real.norm_of_nonneg ht0, mul_div_cancel_right₀ _ hnorm_pos]
  have hpi : g.gradPhiAt (S.min' (g.activeClosures_nonempty p))
      (by
        have hmem : S.min' (g.activeClosures_nonempty p) ∈ S := S.min'_mem _
        simpa [S, activeClosures] using hmem) = g.gradPhiAt i hi := by
    apply g.gradPhiAt_unique i hi (by rw [← hmin]; exact g.gradPhiAt_mem_Y _ _)
    exact g.G_gradPhiAt _ _
  have hpj : g.gradPhiAt (S.max' (g.activeClosures_nonempty p))
      (by
        have hmem : S.max' (g.activeClosures_nonempty p) ∈ S := S.max'_mem _
        simpa [S, activeClosures] using hmem) = g.gradPhiAt j hj := by
    apply g.gradPhiAt_unique j hj (by rw [← hmax]; exact g.gradPhiAt_mem_Y _ _)
    exact g.G_gradPhiAt _ _
  change (1 - ‖p - g.gradPhiAt (S.min' (g.activeClosures_nonempty p)) _‖ /
      ‖g.gradPhiAt (S.max' (g.activeClosures_nonempty p)) _ -
        g.gradPhiAt (S.min' (g.activeClosures_nonempty p)) _‖) *
      extendFrom (componentRegion g.G g.Y (S.min' (g.activeClosures_nonempty p))) v (g.G p) +
    ‖p - g.gradPhiAt (S.min' (g.activeClosures_nonempty p)) _‖ /
      ‖g.gradPhiAt (S.max' (g.activeClosures_nonempty p)) _ -
        g.gradPhiAt (S.min' (g.activeClosures_nonempty p)) _‖ *
      extendFrom (componentRegion g.G g.Y (S.max' (g.activeClosures_nonempty p))) v (g.G p) = _
  rw [hpi, hpj, ht_eq, hmin, hmax]

private lemma isClosed_junctions_union_tearBoundary :
    IsClosed (junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y) := by
  let T₃ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | 3 ≤ (activeClosures g.G g.Y x).card}
  have hT₃_eq : T₃ =
      ⋃ S : {S : Finset (Fin k) // 3 ≤ S.card},
        ⋂ l ∈ S.1, closure (componentRegion g.G g.Y l) := by
    ext x
    simp only [T₃, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    constructor
    · intro hcard
      refine ⟨activeClosures g.G g.Y x, hcard, fun l hl ↦ ?_⟩
      simpa [activeClosures] using hl
    · rintro ⟨S, hScard, hSmem⟩
      have hsub : S ⊆ activeClosures g.G g.Y x := fun l hl ↦ by
        simpa [activeClosures] using hSmem l hl
      exact hScard.trans (Finset.card_le_card hsub)
  have hT₃_closed : IsClosed T₃ := by
    rw [hT₃_eq]
    exact isClosed_iUnion_of_finite fun S ↦
      isClosed_biInter fun l _ ↦ isClosed_closure
  have hJ_tear : junctions g.Ω g.G g.Y ⊆ tear g.Ω g.G g.Y := fun _ hy ↦ hy.1
  have hJ_T₃ : junctions g.Ω g.G g.Y ⊆ T₃ := fun _ hy ↦ hy.2
  have hJ_Ω : junctions g.Ω g.G g.Y ⊆ g.Ω := fun _ hy ↦ interior_subset hy.1.1
  have hcl_J : closure (junctions g.Ω g.G g.Y) ⊆
      junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y := by
    intro x hx
    have hx_cl_tear : x ∈ closure (tear g.Ω g.G g.Y) := closure_mono hJ_tear hx
    have hx_T₃ : x ∈ T₃ := hT₃_closed.closure_subset_iff.mpr hJ_T₃ hx
    have hx_Ω : x ∈ g.Ω := g.isCompact_Ω.isClosed.closure_subset_iff.mpr hJ_Ω hx
    by_cases hx_int : x ∈ interior g.Ω
    · have hcard2 : 2 ≤ (activeClosures g.G g.Y x).card :=
        le_trans (by decide : 2 ≤ 3) hx_T₃
      exact Or.inl ⟨g.mem_tear_of_two_closures hx_int hcard2, hx_T₃⟩
    · exact Or.inr ⟨hx_cl_tear, ⟨subset_closure hx_Ω, hx_int⟩⟩
  have hTB_closed : IsClosed (tearBoundary g.Ω g.G g.Y) :=
    isClosed_closure.inter isClosed_frontier
  rw [← closure_subset_iff_isClosed, closure_union, hTB_closed.closure_eq]
  exact Set.union_subset hcl_J Set.subset_union_right

private lemma exists_pos_dist_Y {i j : Fin k} (hij : i ≠ j)
    (hi : (g.Y i).Nonempty) (hj : (g.Y j).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ g.Y i, ∀ b ∈ g.Y j, δ ≤ ‖b - a‖ := by
  have hK : IsCompact (g.Y i ×ˢ g.Y j) := (g.isCompact_Y i).prod (g.isCompact_Y j)
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖ :=
    continuous_norm.comp (continuous_snd.sub continuous_fst)
  obtain ⟨⟨a₀, b₀⟩, h₀, hmin⟩ := hK.exists_isMinOn (hi.prod hj) hcont.continuousOn
  have hab : b₀ - a₀ ≠ 0 := by
    intro h
    have heq : b₀ = a₀ := sub_eq_zero.mp h
    exact Set.disjoint_left.mp (g.disjoint_Y hij) h₀.1 (heq ▸ h₀.2)
  refine ⟨‖b₀ - a₀‖, norm_pos_iff.mpr hab, fun a ha b hb ↦ ?_⟩
  exact isMinOn_iff.mp hmin (a, b) ⟨ha, hb⟩

private lemma affineLift_eq_on_Y
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {l : Fin k} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ g.Y l) :
    g.affineLift O v p = extendFrom (componentRegion g.G g.Y l) v (g.G p) := by
  have hl : g.G p ∈ closure (componentRegion g.G g.Y l) := by
    rw [← g.image_Y_eq_closure_componentRegion l]
    exact ⟨p, hp, rfl⟩
  by_cases htear : g.G p ∈ tear g.Ω g.G g.Y \ O
  · have h2 : 2 ≤ (activeClosures g.G g.Y (g.G p)).card :=
      g.two_closures_of_mem_tear (g.G p) htear.1
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have hother : ∃ m ∈ activeClosures g.G g.Y (g.G p), m ≠ l := by
      by_cases hal : a = l
      · exact ⟨b, hb, hal ▸ hab.symm⟩
      · exact ⟨a, ha, hal⟩
    obtain ⟨m, hmS, hml⟩ := hother
    have hm : g.G p ∈ closure (componentRegion g.G g.Y m) := by
      simpa [activeClosures] using hmS
    have hp_eq : p = g.gradPhiAt l hl := g.gradPhiAt_unique l hl hp rfl
    rcases lt_or_gt_of_ne hml with hml_lt | hlm_lt
    · have hseg : p = (1 - (1 : ℝ)) • g.gradPhiAt m hm + (1 : ℝ) • g.gradPhiAt l hl := by
        rw [sub_self, zero_smul, zero_add, one_smul]
        exact hp_eq
      simpa using g.affineLift_eq_of_mem_tear_sdiff hZO htear hml_lt hm hl zero_le_one hseg
    · have hseg : p = (1 - (0 : ℝ)) • g.gradPhiAt l hl + (0 : ℝ) • g.gradPhiAt m hm := by
        rw [sub_zero, one_smul, zero_smul, add_zero]
        exact hp_eq
      simpa using g.affineLift_eq_of_mem_tear_sdiff hZO htear hlm_lt hl hm le_rfl hseg
  · exact g.affineLift_eq_of_not_mem_tear_sdiff hO hZO hv_zero htear hl

private lemma affineLift_eq_on_frontier
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {l : Fin k} {p : EuclideanSpace ℝ (Fin d)}
    (hp : g.G p ∈ frontier g.Ω ∩ closure (componentRegion g.G g.Y l)) :
    g.affineLift O v p = extendFrom (componentRegion g.G g.Y l) v (g.G p) := by
  have hnot_sdiff : g.G p ∉ tear g.Ω g.G g.Y \ O := fun h ↦ hp.1.2 h.1.1
  exact g.affineLift_eq_of_not_mem_tear_sdiff hO hZO hv_zero hnot_sdiff hp.2

private lemma regular_tear_segment_formula
    {O O₀ : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    (hZO₀ : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O₀)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {i j : Fin k} (hij : i < j)
    {p : EuclideanSpace ℝ (Fin d)}
    (hp : g.G p ∈ (closure (componentRegion g.G g.Y i) ∩
      closure (componentRegion g.G g.Y j)) \ O₀) :
    let hi := hp.1.1
    let hj := hp.1.2
    let p_i := g.gradPhiAt i hi
    let p_j := g.gradPhiAt j hj
    let t := ‖p - p_i‖ / ‖p_j - p_i‖
    t ∈ Icc (0 : ℝ) 1 ∧
      g.affineLift O v p =
        (1 - t) * extendFrom (componentRegion g.G g.Y i) v (g.G p) +
          t * extendFrom (componentRegion g.G g.Y j) v (g.G p) := by
  have hi : g.G p ∈ closure (componentRegion g.G g.Y i) := hp.1.1
  have hj : g.G p ∈ closure (componentRegion g.G g.Y j) := hp.1.2
  have hnotO₀ : g.G p ∉ O₀ := hp.2
  have hnotJ : g.G p ∉ junctions g.Ω g.G g.Y := fun h ↦ hnotO₀ (hZO₀ (Or.inl h))
  have hnotTB : g.G p ∉ tearBoundary g.Ω g.G g.Y := fun h ↦ hnotO₀ (hZO₀ (Or.inr h))
  have hcl_tear : g.G p ∈ closure (tear g.Ω g.G g.Y) :=
    g.inter_closure_subset_closure_tear i j hij.ne ⟨hi, hj⟩
  have hint : g.G p ∈ interior g.Ω := by
    by_contra hnot_int
    exact hnotTB ⟨hcl_tear, ⟨subset_closure (g.mapsTo_G p), hnot_int⟩⟩
  have hcard : 2 ≤ (activeClosures g.G g.Y (g.G p)).card := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ activeClosures g.G g.Y (g.G p) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · simpa [activeClosures] using hi
      · simpa [activeClosures] using hj
    calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij.ne).symm
      _ ≤ (activeClosures g.G g.Y (g.G p)).card := Finset.card_le_card hsub
  have htear : g.G p ∈ tear g.Ω g.G g.Y := g.mem_tear_of_two_closures hint hcard
  have hseg_mem : p ∈ segment ℝ (g.gradPhiAt i hi) (g.gradPhiAt j hj) :=
    g.preimage_regular_tear_subset_segment p i j hij.ne ⟨htear, hnotJ⟩
      (g.gradPhiAt i hi) (g.gradPhiAt_mem_Y i hi) (g.G_gradPhiAt i hi)
      (g.gradPhiAt j hj) (g.gradPhiAt_mem_Y j hj) (g.G_gradPhiAt j hj)
  rw [segment_eq_image] at hseg_mem
  obtain ⟨t, ht, hseg⟩ := hseg_mem
  have hne_pts : g.gradPhiAt j hj - g.gradPhiAt i hi ≠ 0 := by
    intro h0
    have heq : g.gradPhiAt j hj = g.gradPhiAt i hi := sub_eq_zero.mp h0
    have hmem_i : g.gradPhiAt j hj ∈ g.Y i := heq ▸ g.gradPhiAt_mem_Y i hi
    exact Set.disjoint_left.mp (g.disjoint_Y hij.ne) hmem_i (g.gradPhiAt_mem_Y j hj)
  have hnorm_pos : ‖g.gradPhiAt j hj - g.gradPhiAt i hi‖ ≠ 0 := norm_ne_zero_iff.mpr hne_pts
  have hsub_p : p - g.gradPhiAt i hi = t • (g.gradPhiAt j hj - g.gradPhiAt i hi) := by
    calc p - g.gradPhiAt i hi
        = ((1 - t) • g.gradPhiAt i hi + t • g.gradPhiAt j hj) - g.gradPhiAt i hi :=
          congrArg (· - g.gradPhiAt i hi) hseg.symm
      _ = t • (g.gradPhiAt j hj - g.gradPhiAt i hi) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
  have ht_eq : ‖p - g.gradPhiAt i hi‖ / ‖g.gradPhiAt j hj - g.gradPhiAt i hi‖ = t := by
    rw [hsub_p, norm_smul, Real.norm_of_nonneg ht.1, mul_div_cancel_right₀ _ hnorm_pos]
  dsimp only
  rw [ht_eq]
  refine ⟨ht, ?_⟩
  by_cases hxO : g.G p ∈ O
  · have hnot_sdiff : g.G p ∉ tear g.Ω g.G g.Y \ O := fun h ↦ h.2 hxO
    rw [g.affineLift_eq_of_not_mem_tear_sdiff hO hZO hv_zero hnot_sdiff hi,
      g.extendFrom_eq_zero_of_mem_open hO (hv_zero i) hi hxO,
      g.extendFrom_eq_zero_of_mem_open hO (hv_zero j) hj hxO]
    ring
  · exact g.affineLift_eq_of_mem_tear_sdiff hZO ⟨htear, hxO⟩ hij hi hj ht.1 hseg.symm

end TearGeometry

private lemma lipschitzOnWith_extendFrom_closure {α : Type*} [PseudoMetricSpace α]
    {f : α → ℝ} {s : Set α} {K : ℝ≥0} (hf : LipschitzOnWith K f s) :
    LipschitzOnWith K (extendFrom s f) (closure s) := by
  obtain ⟨h, hh_lip, hh_eq⟩ := hf.extend_real
  have heq : EqOn (extendFrom s f) h (closure s) := fun x hx ↦
    extendFrom_eq hx <|
      ((hh_lip.continuous.tendsto x).mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hh_eq hy).symm)
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hh_lip x y

private lemma lipschitzOnWith_regular_tear_piece
    {d k : ℕ} (g : TearGeometry d k)
    {O O₀ : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    (hZO₀ : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O₀)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0)
    {i j : Fin k} (hij : i < j)
    {L_i L_j : ℝ≥0}
    (hvi_lip : LipschitzOnWith L_i (extendFrom (componentRegion g.G g.Y i) v)
      (closure (componentRegion g.G g.Y i)))
    (hvj_lip : LipschitzOnWith L_j (extendFrom (componentRegion g.G g.Y j) v)
      (closure (componentRegion g.G g.Y j))) :
    ∃ K : ℝ≥0, LipschitzOnWith K (g.affineLift O v)
      (g.G ⁻¹' ((closure (componentRegion g.G g.Y i) ∩
        closure (componentRegion g.G g.Y j)) \ O₀)) := by
  set P := g.G ⁻¹' ((closure (componentRegion g.G g.Y i) ∩
    closure (componentRegion g.G g.Y j)) \ O₀)
  rcases P.eq_empty_or_nonempty with hP_empty | ⟨p₀, hp₀⟩
  · refine ⟨0, ?_⟩
    rw [hP_empty]
    exact LipschitzOnWith.of_dist_le_mul fun _ hx ↦ (Set.notMem_empty _ hx).elim
  rcases g.lipschitz_G with ⟨L_G, hLG⟩
  rcases g.lower_lipschitz_G_on_Y with ⟨c, hc, hbilip⟩
  obtain ⟨δ, hδ, hδ_le⟩ := g.exists_pos_dist_Y hij.ne
    ⟨g.gradPhiAt i hp₀.1.1, g.gradPhiAt_mem_Y i hp₀.1.1⟩
    ⟨g.gradPhiAt j hp₀.1.2, g.gradPhiAt_mem_Y j hp₀.1.2⟩
  have hK_i : IsCompact (closure (componentRegion g.G g.Y i)) :=
    g.image_Y_eq_closure_componentRegion i ▸ (g.isCompact_Y i).image g.continuous_G
  have hK_j : IsCompact (closure (componentRegion g.G g.Y j)) :=
    g.image_Y_eq_closure_componentRegion j ▸ (g.isCompact_Y j).image g.continuous_G
  obtain ⟨B_i, hB_i⟩ := hK_i.exists_bound_of_continuousOn hvi_lip.continuousOn
  obtain ⟨B_j, hB_j⟩ := hK_j.exists_bound_of_continuousOn hvj_lip.continuousOn
  have hBi_nn : 0 ≤ B_i := (norm_nonneg _).trans (hB_i (g.G p₀) hp₀.1.1)
  have hBj_nn : 0 ≤ B_j := (norm_nonneg _).trans (hB_j (g.G p₀) hp₀.1.2)
  let K_real : ℝ :=
    (L_i : ℝ) * (L_G : ℝ) + (L_j : ℝ) * (L_G : ℝ) +
      ((1 + 3 * ((L_G : ℝ) / c)) / δ) * (B_j + B_i)
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨⟨K_real, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have hp_form := g.regular_tear_segment_formula hO hZO hZO₀ hv_zero hij hp
  have hq_form := g.regular_tear_segment_formula hO hZO hZO₀ hv_zero hij hq
  set p_i := g.gradPhiAt i hp.1.1
  set p_j := g.gradPhiAt j hp.1.2
  set q_i := g.gradPhiAt i hq.1.1
  set q_j := g.gradPhiAt j hq.1.2
  set t_p := ‖p - p_i‖ / ‖p_j - p_i‖
  set t_q := ‖q - q_i‖ / ‖q_j - q_i‖
  have htp : t_p ∈ Icc (0 : ℝ) 1 := hp_form.1
  have htq : t_q ∈ Icc (0 : ℝ) 1 := hq_form.1
  have hDp_ge : δ ≤ ‖p_j - p_i‖ :=
    hδ_le p_i (g.gradPhiAt_mem_Y i hp.1.1) p_j (g.gradPhiAt_mem_Y j hp.1.2)
  have hDq_ge : δ ≤ ‖q_j - q_i‖ :=
    hδ_le q_i (g.gradPhiAt_mem_Y i hq.1.1) q_j (g.gradPhiAt_mem_Y j hq.1.2)
  have hDp_pos : 0 < ‖p_j - p_i‖ := hδ.trans_le hDp_ge
  have hDq_pos : 0 < ‖q_j - q_i‖ := hδ.trans_le hDq_ge
  have hdist_i : dist p_i q_i ≤ ((L_G : ℝ) / c) * dist p q := by
    have h1 : c * dist p_i q_i ≤ dist (g.G p_i) (g.G q_i) :=
      hbilip i p_i (g.gradPhiAt_mem_Y i hp.1.1) q_i (g.gradPhiAt_mem_Y i hq.1.1)
    rw [g.G_gradPhiAt i hp.1.1, g.G_gradPhiAt i hq.1.1] at h1
    have h2 : c * dist p_i q_i ≤ (L_G : ℝ) * dist p q := h1.trans (hLG.dist_le_mul p q)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hdist_j : dist p_j q_j ≤ ((L_G : ℝ) / c) * dist p q := by
    have h1 : c * dist p_j q_j ≤ dist (g.G p_j) (g.G q_j) :=
      hbilip j p_j (g.gradPhiAt_mem_Y j hp.1.2) q_j (g.gradPhiAt_mem_Y j hq.1.2)
    rw [g.G_gradPhiAt j hp.1.2, g.G_gradPhiAt j hq.1.2] at h1
    have h2 : c * dist p_j q_j ≤ (L_G : ℝ) * dist p q := h1.trans (hLG.dist_le_mul p q)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hN_diff : |‖p - p_i‖ - ‖q - q_i‖| ≤ (1 + (L_G : ℝ) / c) * dist p q := by
    calc |‖p - p_i‖ - ‖q - q_i‖|
        ≤ ‖(p - p_i) - (q - q_i)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(p - q) - (p_i - q_i)‖ := by abel_nf
      _ ≤ ‖p - q‖ + ‖p_i - q_i‖ := norm_sub_le _ _
      _ = dist p q + dist p_i q_i := by simp only [dist_eq_norm]
      _ ≤ dist p q + ((L_G : ℝ) / c) * dist p q := by gcongr
      _ = (1 + (L_G : ℝ) / c) * dist p q := by ring
  have hD_diff : |‖q_j - q_i‖ - ‖p_j - p_i‖| ≤ (2 * ((L_G : ℝ) / c)) * dist p q := by
    calc |‖q_j - q_i‖ - ‖p_j - p_i‖|
        ≤ ‖(q_j - q_i) - (p_j - p_i)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(q_j - p_j) - (q_i - p_i)‖ := by abel_nf
      _ ≤ ‖q_j - p_j‖ + ‖q_i - p_i‖ := norm_sub_le _ _
      _ = dist p_j q_j + dist p_i q_i := by
          rw [← dist_eq_norm, ← dist_eq_norm, dist_comm q_j p_j, dist_comm q_i p_i]
      _ ≤ ((L_G : ℝ) / c) * dist p q + ((L_G : ℝ) / c) * dist p q :=
          add_le_add hdist_j hdist_i
      _ = (2 * ((L_G : ℝ) / c)) * dist p q := by ring
  have ht_diff : |t_p - t_q| ≤ ((1 + 3 * ((L_G : ℝ) / c)) / δ) * dist p q := by
    have hident :
        t_p - t_q =
          ((‖p - p_i‖ - ‖q - q_i‖) + t_q * (‖q_j - q_i‖ - ‖p_j - p_i‖)) / ‖p_j - p_i‖ := by
      dsimp only [t_p, t_q]
      field_simp [hDp_pos.ne', hDq_pos.ne']
      ring
    have hnum :
        |(‖p - p_i‖ - ‖q - q_i‖) + t_q * (‖q_j - q_i‖ - ‖p_j - p_i‖)| ≤
          (1 + 3 * ((L_G : ℝ) / c)) * dist p q := by
      calc |(‖p - p_i‖ - ‖q - q_i‖) + t_q * (‖q_j - q_i‖ - ‖p_j - p_i‖)|
          ≤ |‖p - p_i‖ - ‖q - q_i‖| + |t_q * (‖q_j - q_i‖ - ‖p_j - p_i‖)| := abs_add_le _ _
        _ = |‖p - p_i‖ - ‖q - q_i‖| + t_q * |‖q_j - q_i‖ - ‖p_j - p_i‖| := by
            rw [abs_mul, abs_of_nonneg htq.1]
        _ ≤ |‖p - p_i‖ - ‖q - q_i‖| + 1 * |‖q_j - q_i‖ - ‖p_j - p_i‖| := by
            gcongr
            exact htq.2
        _ ≤ (1 + (L_G : ℝ) / c) * dist p q + 1 * ((2 * ((L_G : ℝ) / c)) * dist p q) := by
            gcongr
        _ = (1 + 3 * ((L_G : ℝ) / c)) * dist p q := by ring
    rw [hident, abs_div, abs_of_pos hDp_pos]
    calc |(‖p - p_i‖ - ‖q - q_i‖) + t_q * (‖q_j - q_i‖ - ‖p_j - p_i‖)| / ‖p_j - p_i‖
        ≤ ((1 + 3 * ((L_G : ℝ) / c)) * dist p q) / ‖p_j - p_i‖ :=
          div_le_div_of_nonneg_right hnum hDp_pos.le
      _ ≤ ((1 + 3 * ((L_G : ℝ) / c)) * dist p q) / δ :=
          div_le_div_of_nonneg_left (by positivity) hδ hDp_ge
      _ = ((1 + 3 * ((L_G : ℝ) / c)) / δ) * dist p q := by ring
  set a_p := extendFrom (componentRegion g.G g.Y i) v (g.G p)
  set b_p := extendFrom (componentRegion g.G g.Y j) v (g.G p)
  set a_q := extendFrom (componentRegion g.G g.Y i) v (g.G q)
  set b_q := extendFrom (componentRegion g.G g.Y j) v (g.G q)
  have ha_diff : |a_p - a_q| ≤ (L_i : ℝ) * (L_G : ℝ) * dist p q := by
    have h1 : dist a_p a_q ≤ (L_i : ℝ) * dist (g.G p) (g.G q) :=
      hvi_lip.dist_le_mul (g.G p) hp.1.1 (g.G q) hq.1.1
    rw [Real.dist_eq] at h1
    calc |a_p - a_q|
        ≤ (L_i : ℝ) * dist (g.G p) (g.G q) := h1
      _ ≤ (L_i : ℝ) * ((L_G : ℝ) * dist p q) := by gcongr; exact hLG.dist_le_mul p q
      _ = (L_i : ℝ) * (L_G : ℝ) * dist p q := by ring
  have hb_diff : |b_p - b_q| ≤ (L_j : ℝ) * (L_G : ℝ) * dist p q := by
    have h1 : dist b_p b_q ≤ (L_j : ℝ) * dist (g.G p) (g.G q) :=
      hvj_lip.dist_le_mul (g.G p) hp.1.2 (g.G q) hq.1.2
    rw [Real.dist_eq] at h1
    calc |b_p - b_q|
        ≤ (L_j : ℝ) * dist (g.G p) (g.G q) := h1
      _ ≤ (L_j : ℝ) * ((L_G : ℝ) * dist p q) := by gcongr; exact hLG.dist_le_mul p q
      _ = (L_j : ℝ) * (L_G : ℝ) * dist p q := by ring
  have hba_bound : |b_q - a_q| ≤ B_j + B_i := by
    have hbq : |b_q| ≤ B_j := by simpa [Real.norm_eq_abs] using hB_j (g.G q) hq.1.2
    have haq : |a_q| ≤ B_i := by simpa [Real.norm_eq_abs] using hB_i (g.G q) hq.1.1
    calc |b_q - a_q| ≤ |b_q| + |a_q| := abs_sub _ _
      _ ≤ B_j + B_i := add_le_add hbq haq
  rw [Real.dist_eq, hp_form.2, hq_form.2]
  have hsplit :
      ((1 - t_p) * a_p + t_p * b_p) - ((1 - t_q) * a_q + t_q * b_q) =
        (1 - t_p) * (a_p - a_q) + t_p * (b_p - b_q) + (t_p - t_q) * (b_q - a_q) := by
    ring
  rw [hsplit]
  calc |(1 - t_p) * (a_p - a_q) + t_p * (b_p - b_q) + (t_p - t_q) * (b_q - a_q)|
      ≤ |(1 - t_p) * (a_p - a_q) + t_p * (b_p - b_q)| + |(t_p - t_q) * (b_q - a_q)| :=
        abs_add_le _ _
    _ ≤ |(1 - t_p) * (a_p - a_q)| + |t_p * (b_p - b_q)| + |(t_p - t_q) * (b_q - a_q)| := by
        gcongr
        exact abs_add_le _ _
    _ = (1 - t_p) * |a_p - a_q| + t_p * |b_p - b_q| + |t_p - t_q| * |b_q - a_q| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr htp.2),
          abs_of_nonneg htp.1]
    _ ≤ 1 * |a_p - a_q| + 1 * |b_p - b_q| + |t_p - t_q| * (B_j + B_i) := by
        have h1mp : 1 - t_p ≤ 1 := by linarith [htp.1]
        gcongr
        exact htp.2
    _ ≤ 1 * ((L_i : ℝ) * (L_G : ℝ) * dist p q) +
          1 * ((L_j : ℝ) * (L_G : ℝ) * dist p q) +
          (((1 + 3 * ((L_G : ℝ) / c)) / δ) * dist p q) * (B_j + B_i) := by
        gcongr
    _ = K_real * dist p q := by dsimp only [K_real]; ring

/-- **Lemma (`lem:jump-lift-lipschitz`)**: Lipschitz continuity of the affine lift
(`appendices/liftedHessians.tex`, lines 452--481).

Given the tear geometry `g` established by `(H1)`, `(J)`, and `lem:jump-structure` (a), (b), (d),
an open neighbourhood `O` of `J ∪ ∂Σ`, and a function `v` that is Lipschitz on each `Ω_l` and
vanishes on `O ∩ Ω_l`, the affine lift `ṽ = g.affineLift O v` of `eq:lift` is globally Lipschitz
on `ℝ^d`. -/
theorem jump_lift_lipschitz
    {d k : ℕ} (g : TearGeometry d k)
    {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO_open : IsOpen O)
    (hZO : junctions g.Ω g.G g.Y ∪ tearBoundary g.Ω g.G g.Y ⊆ O)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_lip : ∀ l, ∃ L : ℝ≥0, LipschitzOnWith L v (componentRegion g.G g.Y l))
    (hv_zero : ∀ l, ∀ x ∈ O ∩ componentRegion g.G g.Y l, v x = 0) :
    ∃ K : ℝ≥0, LipschitzWith K (g.affineLift O v) := by
  classical
  obtain ⟨O₀, hO₀_open, hZO₀, hclO₀⟩ :=
    normal_exists_closure_subset g.isClosed_junctions_union_tearBoundary hO_open hZO
  rcases g.lipschitz_G with ⟨L_G, hLG⟩
  choose L_v hL_v using hv_lip
  have hv_ext_lip : ∀ l,
      LipschitzOnWith (L_v l) (extendFrom (componentRegion g.G g.Y l) v)
        (closure (componentRegion g.G g.Y l)) :=
    fun l ↦ lipschitzOnWith_extendFrom_closure (hL_v l)
  let ι := Unit ⊕ Fin k ⊕ Fin k ⊕ (Fin k × Fin k)
  let C : ι → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦
    match idx with
    | Sum.inl () => g.G ⁻¹' closure O₀
    | Sum.inr (Sum.inl l) => g.Y l
    | Sum.inr (Sum.inr (Sum.inl l)) =>
        g.G ⁻¹' (frontier g.Ω ∩ closure (componentRegion g.G g.Y l))
    | Sum.inr (Sum.inr (Sum.inr (i, j))) =>
        if i < j then
          g.G ⁻¹' ((closure (componentRegion g.G g.Y i) ∩
            closure (componentRegion g.G g.Y j)) \ O₀)
        else ∅
  have hclosed : ∀ idx : ι, IsClosed (C idx) := by
    rintro (⟨⟩ | l | l | ⟨i, j⟩)
    · exact isClosed_closure.preimage g.continuous_G
    · exact (g.isCompact_Y l).isClosed
    · exact (isClosed_frontier.inter isClosed_closure).preimage g.continuous_G
    · dsimp only [C]
      split_ifs
      · exact ((isClosed_closure.inter isClosed_closure).sdiff hO₀_open).preimage g.continuous_G
      · exact isClosed_empty
  have hcover : Set.univ ⊆ ⋃ idx : ι, C idx := by
    intro p _
    by_cases hx_int : g.G p ∈ interior g.Ω
    · by_cases hx_reg : g.G p ∈ ⋃ l, componentRegion g.G g.Y l
      · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx_reg
        exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl l), g.preimage_componentRegion_subset l p hl⟩
      · have hx_tear : g.G p ∈ tear g.Ω g.G g.Y := ⟨hx_int, hx_reg⟩
        by_cases hxO₀ : g.G p ∈ O₀
        · exact Set.mem_iUnion.mpr ⟨Sum.inl (), subset_closure hxO₀⟩
        · have h2 : 2 ≤ (activeClosures g.G g.Y (g.G p)).card :=
            g.two_closures_of_mem_tear (g.G p) hx_tear
          obtain ⟨a, ha, b, hb, hab⟩ :=
            Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
          have ha_cl : g.G p ∈ closure (componentRegion g.G g.Y a) := by
            simpa [activeClosures] using ha
          have hb_cl : g.G p ∈ closure (componentRegion g.G g.Y b) := by
            simpa [activeClosures] using hb
          rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
          · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inr (a, b))), ?_⟩
            simp only [C, hab_lt, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff, Set.mem_inter_iff]
            exact ⟨⟨ha_cl, hb_cl⟩, hxO₀⟩
          · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inr (b, a))), ?_⟩
            simp only [C, hba_lt, ↓reduceIte, Set.mem_preimage, Set.mem_sdiff, Set.mem_inter_iff]
            exact ⟨⟨hb_cl, ha_cl⟩, hxO₀⟩
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (g.cover_Ω (g.mapsTo_G p))
      refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inl l)), ?_⟩
      exact ⟨⟨subset_closure (g.mapsTo_G p), hx_int⟩, hl⟩
  have hpiece_lip : ∀ idx : ι, ∃ K_idx : ℝ≥0, LipschitzOnWith K_idx (g.affineLift O v) (C idx) := by
    rintro (⟨⟩ | l | l | ⟨i, j⟩)
    · have hzero : ∀ p ∈ g.G ⁻¹' closure O₀, g.affineLift O v p = 0 := by
        intro p hp
        have hxO : g.G p ∈ O := hclO₀ hp
        have hnot_sdiff : g.G p ∉ tear g.Ω g.G g.Y \ O := fun h ↦ h.2 hxO
        obtain ⟨l, hlS⟩ := g.activeClosures_nonempty p
        have hl : g.G p ∈ closure (componentRegion g.G g.Y l) := by
          simpa [activeClosures] using hlS
        rw [g.affineLift_eq_of_not_mem_tear_sdiff hO_open hZO hv_zero hnot_sdiff hl,
          g.extendFrom_eq_zero_of_mem_open hO_open (hv_zero l) hl hxO]
      refine ⟨0, fun p hp q hq ↦ ?_⟩
      rw [hzero p hp, hzero q hq, edist_self]
      exact bot_le
    · refine ⟨L_v l * L_G, ?_⟩
      have hcomp :
          LipschitzOnWith (L_v l * L_G)
            (extendFrom (componentRegion g.G g.Y l) v ∘ g.G) (g.Y l) :=
        (hv_ext_lip l).comp (hLG.lipschitzOnWith (s := g.Y l)) fun p hp ↦ by
          rw [← g.image_Y_eq_closure_componentRegion l]
          exact ⟨p, hp, rfl⟩
      intro p hp q hq
      rw [g.affineLift_eq_on_Y hO_open hZO hv_zero hp,
        g.affineLift_eq_on_Y hO_open hZO hv_zero hq]
      exact hcomp hp hq
    · refine ⟨L_v l * L_G, ?_⟩
      have hcomp :
          LipschitzOnWith (L_v l * L_G)
            (extendFrom (componentRegion g.G g.Y l) v ∘ g.G)
            (g.G ⁻¹' (frontier g.Ω ∩ closure (componentRegion g.G g.Y l))) :=
        (hv_ext_lip l).comp (hLG.lipschitzOnWith) fun p hp ↦ hp.2
      intro p hp q hq
      rw [g.affineLift_eq_on_frontier hO_open hZO hv_zero hp,
        g.affineLift_eq_on_frontier hO_open hZO hv_zero hq]
      exact hcomp hp hq
    · dsimp only [C]
      split_ifs with hij
      · exact lipschitzOnWith_regular_tear_piece g hO_open hZO hZO₀ hv_zero hij
          (hv_ext_lip i) (hv_ext_lip j)
      · exact ⟨0, lipschitzOnWith_empty 0 _⟩
  choose K_fn hK_fn using hpiece_lip
  let K : ℝ≥0 := Finset.univ.sup K_fn
  refine ⟨K, lipschitzWith_of_finite_closed_cover hclosed hcover fun idx ↦ ?_⟩
  exact (hK_fn idx).weaken (Finset.le_sup (Finset.mem_univ idx))

end JumpLiftLipschitz

end LaguerreLaplacian

end
