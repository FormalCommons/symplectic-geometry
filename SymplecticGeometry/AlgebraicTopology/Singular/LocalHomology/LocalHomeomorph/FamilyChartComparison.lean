/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Affine.AddTorsor
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.Family

/-!
# Local homology isomorphisms of a family of local homeomorphisms

Let `M` and `N` be Hausdorff spaces charted on a finite-dimensional real normed space `E`, and let
`Φ : C(P × M, N)` be a continuous family of local homeomorphisms `Φ.curry t`. Each of them has a
local homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` at every point. This file
shows that these isomorphisms are locally constant in `t`, uniformly near a point `x`, once their
targets are identified through `TauCeti.localHomologyChartIso` in a chart of `N` at `Φ (t₀, x)`
(`ContinuousMap.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso`).

The proof is the usual argument for the local constancy of local degrees. Let `χ` be the chart of
`M` at `x` and `φ` the chart of `N` at `Φ (t₀, x)`. By
`ContinuousMap.exists_mem_nhds_eventually_injOn_curry`, the maps `Φ.curry t` for `t` near `t₀`
are injective on one neighbourhood of `x`. Inside it take the open set `U` of points whose chart
value lies in a ball `ball (χ x) (2ρ)`, and the compact set `C` of points whose chart value lies in
the closed ball `closedBall (χ x) ρ`. On `U ∖ C`, the chart values of `Φ (t₀, ·)` keep a distance
`δ > 0` from the centre `φ (Φ (t₀, x))`. By the tube lemma, for `t` near `t₀` the chart values of
`Φ (t, ·)` stay within `δ / 3` of those of `Φ (t₀, ·)` on that annulus. So the straight-line
homotopy in the chart between the two maps sends no point of `U ∖ C` into the image `S` of a
closed ball of radius at most `δ / 3`, and Tau Ceti's homotopy invariance
`TauCeti.localHomologyMap_eq_of_homotopy` makes the two maps `Hₖ(U, U ∖ C) ⟶ Hₖ(N, N ∖ S)` equal.
Restricting to points gives the claim: the restriction from `C` to a point `x'` is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_symm_image`, with excision
`TauCeti.isIso_localHomologyMap`), and the chart comparison is characterized by
`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`. Injectivity on `U` is what
makes the map from `Hₖ(U, U ∖ {x'})` the local homology isomorphism
(`TauCeti.localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom`). The part of
the argument after the choice of the homotopy holds for any two local homeomorphisms, and is
`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy`.

## Main results

* `TauCeti.localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom`: on an open
  set `S` on which a local homeomorphism `π` is injective, the local homology isomorphism of `π`
  at `x ∈ S` is induced by `π` on `S`, along any set of `S` that contains `x`.
* `TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy`: two
  local homeomorphisms that are injective on an open set `U` and homotopic there, through maps that
  keep the points of `U` outside a compact set of a chart of `M` away from a compact set `L` of a
  chart of `N`, have the same local homology isomorphisms once their targets are compared through
  `L`.
* `ContinuousMap.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso`:
  the local constancy of the local homology isomorphisms of a family.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the local constancy of local
  degrees, and Section 3.3, local homology and orientations.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] [T1Space N] {π : M → N}

/-- **The local homology isomorphism of a local homeomorphism on an injectivity set.** Let `π` be
injective on an open set `S` containing `x`, and let `C` be a set of points of `S` that contains
`x` and every point of `S` that `π` sends to `π x`. The map `Hₖ(S, S ∖ C) ⟶ Hₖ(M, M ∖ {x})`
induced by the inclusion, followed by the local homology isomorphism of `π` at `x`, is the map
`Hₖ(S, S ∖ C) ⟶ Hₖ(N, N ∖ {π x})` induced by `π` on `S`. -/
theorem localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom
    (hπ : IsLocalHomeomorph π) {S : Set M} (hS : IsOpen S) (hπS : InjOn π S) {x : M}
    (hx : x ∈ S) {C : Set S} (hxC : ⟨x, hx⟩ ∈ C)
    (h₁ : (ContinuousMap.subtypeVal S) ⁻¹' {x} ⊆ C)
    (h₂ : (⟨π ∘ Subtype.val, hπ.continuous.comp continuous_subtypeVal⟩ : C(S, N)) ⁻¹' {π x} ⊆ C)
    (k : ℕ) :
    localHomologyMap R (ContinuousMap.subtypeVal S) h₁ k ≫
        (localHomologyIsoOfIsLocalHomeomorph R hπ x k).hom =
      localHomologyMap R ⟨π ∘ Subtype.val, hπ.continuous.comp continuous_subtypeVal⟩ h₂ k := by
  have hemb : IsOpenEmbedding (π ∘ (Subtype.val : S → M)) :=
    (hπ.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun a b h ↦ Subtype.ext (hπS a.property b.property h)
  have hι : localHomologyMap R (ContinuousMap.subtypeVal S) h₁ k =
      localHomologyRestriction R (singleton_subset_iff.2 hxC) k ≫
        (localHomologyIsoOfIsOpenEmbedding R hS.isOpenEmbedding_subtypeVal ⟨x, hx⟩ k).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyRestriction_comp_localHomologyMap]
    exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k
  rw [localHomologyIsoOfIsLocalHomeomorph_eq_symm_trans R hπ hS hemb hx, Iso.trans_hom,
    Iso.symm_hom, hι, Category.assoc, Iso.hom_inv_id_assoc, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyRestriction_comp_localHomologyMap]


/-- **Local homology isomorphisms of homotopic local homeomorphisms, through a chart
comparison.** Let `π₀, π₁ : M → N` be local homeomorphisms that are injective on an open set `U`.
Let `χ` be a chart of `M` and `K ⊆ χ.target` a compact set, star-convex about `χ x'`, with
`χ.symm '' K ⊆ U`; let `φ` be a chart of `N` and `L ⊆ φ.target` a compact set, star-convex about
the chart values of `π₀ x'` and `π₁ x'`, which lie in `L`. If `π₀` and `π₁` are homotopic on `U`
through maps that send no point of `U` outside `χ.symm '' K` into `φ.symm '' L`, then the local
homology isomorphism of `π₀` at `x'`, followed by the comparison
`TauCeti.localHomologyChartIso` through `L` from `π₀ x'` to `π₁ x'`, is the local homology
isomorphism of `π₁` at `x'`. -/
theorem localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy
    [T2Space M] [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π₀ π₁ : M → N} (hπ₀ : IsLocalHomeomorph π₀) (hπ₁ : IsLocalHomeomorph π₁) {U : Set M}
    (hU : IsOpen U) (hπ₀U : InjOn π₀ U) (hπ₁U : InjOn π₁ U) (χ : OpenPartialHomeomorph M E)
    {K : Set E} (hKc : IsCompact K) (hKχ : K ⊆ χ.target) (hKU : χ.symm '' K ⊆ U) {x' : M}
    (hx' : x' ∈ χ.source) (hx'K : χ x' ∈ K) (hKx' : StarConvex ℝ (χ x') K)
    (φ : OpenPartialHomeomorph N E) {L : Set E} (hLc : IsCompact L) (hLφ : L ⊆ φ.target)
    (h₀ : π₀ x' ∈ φ.source) (h₀L : φ (π₀ x') ∈ L) (hL₀ : StarConvex ℝ (φ (π₀ x')) L)
    (h₁ : π₁ x' ∈ φ.source) (h₁L : φ (π₁ x') ∈ L) (hL₁ : StarConvex ℝ (φ (π₁ x')) L)
    (H : ContinuousMap.Homotopy
      (⟨π₀ ∘ Subtype.val, hπ₀.continuous.comp continuous_subtypeVal⟩ : C(U, N))
      ⟨π₁ ∘ Subtype.val, hπ₁.continuous.comp continuous_subtypeVal⟩)
    (hH : ∀ (τ : unitInterval) (m : U), (m : M) ∉ χ.symm '' K → H (τ, m) ∉ φ.symm '' L)
    (k : ℕ) :
    (localHomologyIsoOfIsLocalHomeomorph R hπ₀ x' k).hom ≫
        (localHomologyChartIso R φ hLc hLφ h₀ h₀L hL₀ h₁ h₁L hL₁ k).hom =
      (localHomologyIsoOfIsLocalHomeomorph R hπ₁ x' k).hom := by
  have hx'C : x' ∈ χ.symm '' K := ⟨χ x', hx'K, χ.left_inv hx'⟩
  have hx'U : x' ∈ U := hKU hx'C
  set CU : Set U := Subtype.val ⁻¹' (χ.symm '' K)
  -- The preimages of the points and of `φ.symm '' L` under the two maps on `U` lie in `CU`.
  have hpre {π : M → N} (hπ : IsLocalHomeomorph π) (hπU : InjOn π U) :
      (⟨π ∘ Subtype.val, hπ.continuous.comp continuous_subtypeVal⟩ : C(U, N)) ⁻¹' {π x'} ⊆
        CU := fun m hm ↦ by
    have : (m : M) = x' := hπU m.property hx'U hm
    simpa only [CU, mem_preimage, this] using hx'C
  have hpreS₀ : (⟨π₀ ∘ Subtype.val, hπ₀.continuous.comp continuous_subtypeVal⟩ :
      C(U, N)) ⁻¹' (φ.symm '' L) ⊆ CU := fun m hm ↦ by
    by_contra hmC
    exact hH 0 m hmC (by rwa [H.apply_zero])
  have hpreS₁ : (⟨π₁ ∘ Subtype.val, hπ₁.continuous.comp continuous_subtypeVal⟩ :
      C(U, N)) ⁻¹' (φ.symm '' L) ⊆ CU := fun m hm ↦ by
    by_contra hmC
    exact hH 1 m hmC (by rwa [H.apply_one])
  -- The map `Hₖ(U, U ∖ CU) ⟶ Hₖ(M, M ∖ {x'})` is an isomorphism, so it can be cancelled.
  have hι : (ContinuousMap.subtypeVal U) ⁻¹' {x'} ⊆ CU := fun m hm ↦ by
    have hm' : (m : M) = x' := hm
    simpa only [CU, mem_preimage, hm'] using hx'C
  have hιC : (ContinuousMap.subtypeVal U) ⁻¹' (χ.symm '' K) = CU := rfl
  have hexc := isIso_localHomologyMap R (ContinuousMap.subtypeVal U)
    hU.isOpenEmbedding_subtypeVal hιC (χ.isClosed_image_symm_of_isCompact hKc hKχ)
    (fun y hy ↦ ⟨⟨y, hKU hy⟩, rfl⟩) k
  have hres := isIso_localHomologyRestriction_symm_image R χ hKx' hKc hKχ hx' hx'K k
  have hepi : Epi (localHomologyMap R (ContinuousMap.subtypeVal U) hι k) := by
    rw [← localHomologyMap_comp_localHomologyRestriction R _ (singleton_subset_iff.2 hx'C)
      hιC.subset k]
    infer_instance
  rw [← cancel_epi (localHomologyMap R (ContinuousMap.subtypeVal U) hι k), ← Category.assoc,
    localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom R hπ₀ hU hπ₀U hx'U
      hx'C hι (hpre hπ₀ hπ₀U),
    localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom R hπ₁ hU hπ₁U hx'U
      hx'C hι (hpre hπ₁ hπ₁U),
    ← localHomologyMap_comp_localHomologyRestriction R _
      (singleton_subset_iff.2 (⟨_, h₀L, φ.left_inv h₀⟩ : π₀ x' ∈ φ.symm '' L)) hpreS₀ k,
    Category.assoc,
    localHomologyRestriction_comp_localHomologyChartIso_hom,
    localHomologyMap_eq_of_homotopy R H hH hpreS₀ hpreS₁ k,
    localHomologyMap_comp_localHomologyRestriction]

end TauCeti

namespace ContinuousMap

open Filter TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{0} A] [Abelian A] (R : A)
  {P : Type*} [TopologicalSpace P] {M N E : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [ChartedSpace E N]

/-- **The local homology isomorphisms of a family of local homeomorphisms are locally constant.**
Let `Φ : C(P × M, N)` be a continuous family of local homeomorphisms `Φ.curry t` between
Hausdorff spaces charted on a finite-dimensional real normed space `E`, and let `φ` be the chart
of `N` at `Φ (t₀, x)`. There are a closed ball `L = closedBall (φ (Φ (t₀, x))) r` in the target
of `φ`, a neighbourhood `W` of `x` and a neighbourhood `V` of `t₀` such that, for `x' ∈ W` and
`t ∈ V`, the points `Φ (t, x')` and `Φ (t₀, x')` lie in the source of `φ` with chart values in
`L`, and in every degree `k` the local homology isomorphism of `Φ.curry t` at `x'`, followed by
the comparison `TauCeti.localHomologyChartIso` through `L` from `Φ (t, x')` to `Φ (t₀, x')`, is
the local homology isomorphism of `Φ.curry t₀` at `x'`. -/
theorem exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso
    (Φ : C(P × M, N)) (hΦ : ∀ t, IsLocalHomeomorph (Φ.curry t)) (x : M) (t₀ : P) :
    ∃ r > 0, ∃ hr : closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r ⊆
        (chartAt E (Φ (t₀, x))).target,
      ∃ W ∈ 𝓝 x, ∃ V ∈ 𝓝 t₀, ∀ x' ∈ W, ∀ t ∈ V,
        ∃ (h : Φ.curry t x' ∈ (chartAt E (Φ (t₀, x))).source)
          (hL : chartAt E (Φ (t₀, x)) (Φ.curry t x') ∈
            closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r)
          (h₀ : Φ.curry t₀ x' ∈ (chartAt E (Φ (t₀, x))).source)
          (hL₀ : chartAt E (Φ (t₀, x)) (Φ.curry t₀ x') ∈
            closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r),
          ∀ k, (localHomologyIsoOfIsLocalHomeomorph R (hΦ t) x' k).hom ≫
              (localHomologyChartIso R (chartAt E (Φ (t₀, x))) (isCompact_closedBall _ r) hr
                h hL ((convex_closedBall _ r).starConvex hL) h₀ hL₀
                ((convex_closedBall _ r).starConvex hL₀) k).hom =
            (localHomologyIsoOfIsLocalHomeomorph R (hΦ t₀) x' k).hom := by
  set φ := chartAt E (Φ (t₀, x))
  set χ := chartAt E x
  have hxχ : x ∈ χ.source := mem_chart_source E x
  have hcφ : Φ (t₀, x) ∈ φ.source := mem_chart_source E _
  set c := φ (Φ (t₀, x))
  set a := χ x
  obtain ⟨W₀, hW₀, hinj⟩ := Φ.exists_mem_nhds_eventually_injOn_curry (E := E) hΦ x t₀
  obtain ⟨R', hR', hRφ⟩ := Metric.isOpen_iff.1 φ.open_target c (φ.map_source hcφ)
  -- A neighbourhood of `x` in the chart `χ` on which everything is controlled at `t₀`.
  set Q := χ.source ∩ interior W₀ ∩ (Φ.curry t₀ ⁻¹' (φ.source ∩ φ ⁻¹' ball c R'))
  have hQ : Q ∈ 𝓝 x := by
    refine inter_mem (inter_mem (χ.open_source.mem_nhds hxχ) (interior_mem_nhds.2 hW₀)) ?_
    refine (Φ.curry t₀).continuous.continuousAt.preimage_mem_nhds ?_
    exact (φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball).mem_nhds
      ⟨hcφ, mem_ball_self hR'⟩
  have hQa : χ.symm ⁻¹' Q ∩ χ.target ∈ 𝓝 a := by
    refine inter_mem ?_ (χ.open_target.mem_nhds (χ.map_source hxχ))
    refine (χ.continuousAt_symm (χ.map_source hxχ)).preimage_mem_nhds ?_
    rwa [χ.left_inv hxχ]
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhds_iff.1 hQa
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ > 0, 2 * ρ < ε := ⟨ε / 4, by positivity, by linarith⟩
  have hB : closedBall a (2 * ρ) ⊆ χ.symm ⁻¹' Q ∩ χ.target :=
    (closedBall_subset_ball hρε).trans hεQ
  -- The chart values of `Φ (t₀, ·)` on the annulus `K` keep a distance `δ` from `c`.
  set K := closedBall a (2 * ρ) \ ball a ρ
  have hg₀ : ContinuousOn (fun w ↦ φ (Φ (t₀, χ.symm w))) (closedBall a (2 * ρ)) :=
    φ.continuousOn.comp ((Φ.curry t₀).continuous.comp_continuousOn
      (χ.continuousOn_symm.mono fun w hw ↦ (hB hw).2)) fun w hw ↦ (hB hw).1.2.1
  have hcK : c ∉ (fun w ↦ φ (Φ (t₀, χ.symm w))) '' K := by
    rintro ⟨w, ⟨hw, hwρ⟩, hwc⟩
    have h1 := (hB hw).1
    have hW : χ.symm w = x :=
      hinj.self_of_nhds (interior_subset h1.1.2) (mem_of_mem_nhds hW₀) (φ.injOn h1.2.1 hcφ hwc)
    have hwa : w = a := by rw [← χ.right_inv (hB hw).2, hW]
    exact hwρ (hwa ▸ mem_ball_self hρ)
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1
    ((((isCompact_closedBall a _).diff isOpen_ball).image_of_continuousOn
      (hg₀.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds hcK)
  obtain ⟨r, hr, hrδ, hrR⟩ : ∃ r > 0, r ≤ δ / 3 ∧ r < R' :=
    ⟨min (δ / 3) (R' / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hrφ : closedBall c r ⊆ φ.target := (closedBall_subset_ball hrR).trans hRφ
  -- The tube lemma: for `t` near `t₀`, the chart values stay close on the closed ball.
  have htube : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ closedBall a (2 * ρ), Φ (t, χ.symm w) ∈ φ.source ∧
      φ (Φ (t, χ.symm w)) ∈ ball c R' ∧
      dist (φ (Φ (t, χ.symm w))) (φ (Φ (t₀, χ.symm w))) < δ / 3 := by
    refine (isCompact_closedBall a _).eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have h1 := hB hw
    have hcont : ContinuousAt (fun p : P × E ↦ Φ (p.1, χ.symm p.2)) (t₀, w) :=
      Φ.continuous.continuousAt.comp
        (continuousAt_fst.prodMk ((χ.continuousAt_symm h1.2).comp continuousAt_snd))
    have hcont' : ContinuousAt (fun p : P × E ↦ φ (Φ (p.1, χ.symm p.2))) (t₀, w) :=
      ContinuousAt.comp_of_eq (φ.continuousAt h1.1.2.1) hcont rfl
    have hcont₀ : ContinuousAt (fun p : P × E ↦ φ (Φ (t₀, χ.symm p.2))) (t₀, w) := by
      have := hcont'.comp_of_eq (f := fun p : P × E ↦ (t₀, p.2)) (x := (t₀, w))
        (continuousAt_const.prodMk continuousAt_snd) rfl
      exact this
    have hdist : ∀ᶠ p : P × E in 𝓝 (t₀, w),
        dist (φ (Φ (p.1, χ.symm p.2))) (φ (Φ (t₀, χ.symm p.2))) < δ / 3 :=
      (hcont'.dist hcont₀) (Iio_mem_nhds (by simpa using div_pos hδ three_pos))
    filter_upwards [hcont.preimage_mem_nhds (φ.open_source.mem_nhds h1.1.2.1),
      hcont'.preimage_mem_nhds (isOpen_ball.mem_nhds h1.1.2.2), hdist] with p h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  -- The neighbourhoods `W` and `V`.
  have hnear : {p : P × M | Φ p ∈ φ.source} ∩ {p | φ (Φ p) ∈ ball c r} ∈ 𝓝 (t₀, x) :=
    inter_mem (Φ.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hcφ))
      (((φ.continuousAt hcφ).comp Φ.continuous.continuousAt).preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self hr)))
  obtain ⟨V₁, hV₁, W₁, hW₁, hVW⟩ := mem_nhds_prod_iff.1 hnear
  set W := W₁ ∩ (χ.source ∩ χ ⁻¹' ball a ρ)
  have hWn : W ∈ 𝓝 x := inter_mem hW₁
    ((χ.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball).mem_nhds
      ⟨hxχ, mem_ball_self hρ⟩)
  set V := V₁ ∩ {t | InjOn (Φ.curry t) W₀} ∩ {t | ∀ w ∈ closedBall a (2 * ρ),
    Φ (t, χ.symm w) ∈ φ.source ∧ φ (Φ (t, χ.symm w)) ∈ ball c R' ∧
      dist (φ (Φ (t, χ.symm w))) (φ (Φ (t₀, χ.symm w))) < δ / 3}
  have hVn : V ∈ 𝓝 t₀ := inter_mem (inter_mem hV₁ hinj) htube
  refine ⟨r, hr, hrφ, W, hWn, V, hVn, fun x' hx' t ht ↦ ?_⟩
  have ht₀ : t₀ ∈ V := mem_of_mem_nhds hVn
  have hsrc (s : P) (hs : s ∈ V) :
      Φ.curry s x' ∈ φ.source ∧ φ (Φ.curry s x') ∈ closedBall c r :=
    have h := hVW ⟨hs.1.1, hx'.1⟩
    ⟨h.1, ball_subset_closedBall h.2⟩
  refine ⟨(hsrc t ht).1, (hsrc t ht).2, (hsrc t₀ ht₀).1, (hsrc t₀ ht₀).2, fun k ↦ ?_⟩
  -- The open set `U` and the compact set `C'` of the chart `χ`.
  set U := χ.source ∩ χ ⁻¹' ball a (2 * ρ)
  have hU : IsOpen U := χ.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball
  have hUB {m : M} (hm : m ∈ U) : χ m ∈ closedBall a (2 * ρ) := ball_subset_closedBall hm.2
  have hUW₀ : U ⊆ W₀ := fun m hm ↦ by
    simpa only [χ.left_inv hm.1] using interior_subset (hB (hUB hm)).1.1.2
  have hT (s : P) (hs : s ∈ V) {m : M} (hm : m ∈ U) : Φ (s, m) ∈ φ.source ∧
      φ (Φ (s, m)) ∈ ball c R' ∧ dist (φ (Φ (s, m))) (φ (Φ (t₀, m))) < δ / 3 := by
    simpa only [χ.left_inv hm.1] using hs.2 (χ m) (hUB hm)
  set C' := χ.symm '' closedBall a ρ
  have hρχ : closedBall a ρ ⊆ χ.target :=
    (closedBall_subset_closedBall (by linarith)).trans fun w hw ↦ (hB hw).2
  have hC'U : C' ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨χ.map_target (hρχ hw), ?_⟩
    rw [mem_preimage, χ.right_inv (hρχ hw)]
    exact closedBall_subset_ball (by linarith) hw
  have hx'a : χ x' ∈ closedBall a ρ := ball_subset_closedBall hx'.2.2
  set CU : Set U := Subtype.val ⁻¹' C'
  -- Off `C'`, the chart values of `Φ (t₀, ·)` are at distance at least `δ` from `c`.
  have hfar {m : M} (hm : m ∈ U) (hmC : m ∉ C') : δ ≤ dist (φ (Φ (t₀, m))) c := by
    have hK : χ m ∈ K := ⟨hUB hm, fun h ↦ hmC ⟨χ m, ball_subset_closedBall h, χ.left_inv hm.1⟩⟩
    by_contra hlt
    refine hδK (mem_ball.2 (not_le.1 hlt)) ⟨χ m, hK, ?_⟩
    simp only [χ.left_inv hm.1]
  -- The straight-line homotopy in the chart `φ`.
  have hline {m : M} (hm : m ∈ U) (τ : unitInterval) :
      AffineMap.lineMap (φ (Φ (t, m))) (φ (Φ (t₀, m))) (τ : ℝ) ∈ ball c R' :=
    (convex_ball c R').lineMap_mem (hT t ht hm).2.1 (hT t₀ ht₀ hm).2.1 τ.property
  let H : ContinuousMap.Homotopy
      (⟨Φ.curry t ∘ Subtype.val, (hΦ t).continuous.comp continuous_subtypeVal⟩ : C(U, N))
      ⟨Φ.curry t₀ ∘ Subtype.val, (hΦ t₀).continuous.comp continuous_subtypeVal⟩ :=
    { toFun := fun q ↦ φ.symm
        (AffineMap.lineMap (φ (Φ.curry t q.2)) (φ (Φ.curry t₀ q.2)) (q.1 : ℝ))
      continuous_toFun := by
        refine φ.continuousOn_symm.comp_continuous ?_ fun q ↦ hRφ (hline q.2.property q.1)
        have h₁ : Continuous fun q : unitInterval × U ↦ φ (Φ.curry t q.2) :=
          φ.continuousOn.comp_continuous ((hΦ t).continuous.comp
            (continuous_subtypeVal.comp continuous_snd)) fun q ↦ (hT t ht q.2.property).1
        have h₂ : Continuous fun q : unitInterval × U ↦ φ (Φ.curry t₀ q.2) :=
          φ.continuousOn.comp_continuous ((hΦ t₀).continuous.comp
            (continuous_subtypeVal.comp continuous_snd)) fun q ↦ (hT t₀ ht₀ q.2.property).1
        simp only [AffineMap.lineMap_apply_module']
        exact ((continuous_subtypeVal.comp continuous_fst).smul (h₂.sub h₁)).add h₁
      map_zero_left := fun m ↦ by
        simp only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
        exact φ.left_inv (hT t ht m.property).1
      map_one_left := fun m ↦ by
        simp only [Set.Icc.coe_one, AffineMap.lineMap_apply_one]
        exact φ.left_inv (hT t₀ ht₀ m.property).1 }
  have hHS : ∀ (τ : unitInterval) (m : U), m ∉ CU → H (τ, m) ∉ φ.symm '' closedBall c r := by
    rintro τ ⟨m, hm⟩ hmC ⟨l, hl, hHl⟩
    have hHl' : φ.symm l = φ.symm (AffineMap.lineMap (φ (Φ (t, m))) (φ (Φ (t₀, m))) (τ : ℝ)) :=
      hHl
    have hpl : l = AffineMap.lineMap (φ (Φ (t, m))) (φ (Φ (t₀, m))) (τ : ℝ) := by
      rw [← φ.right_inv (hrφ hl), hHl', φ.right_inv (hRφ (hline hm τ))]
    have h1 := hfar hm hmC
    have h2 : dist (AffineMap.lineMap (φ (Φ (t, m))) (φ (Φ (t₀, m))) (τ : ℝ))
        (φ (Φ (t₀, m))) < δ / 3 := by
      rw [dist_lineMap_right]
      refine lt_of_le_of_lt ?_ (hT t ht hm).2.2
      refine mul_le_of_le_one_left dist_nonneg ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [τ.property.1, τ.property.2]
    rw [← hpl] at h2
    have h3 := dist_triangle (φ (Φ (t₀, m))) l c
    rw [dist_comm (φ (Φ (t₀, m))) l] at h3
    have h4 : dist l c ≤ r := mem_closedBall.1 hl
    linarith
  exact localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy R
    (hΦ t) (hΦ t₀) hU (ht.1.2.mono hUW₀) (ht₀.1.2.mono hUW₀) χ (isCompact_closedBall a ρ) hρχ
    hC'U hx'.2.1 hx'a ((convex_closedBall a ρ).starConvex hx'a) φ (isCompact_closedBall c r) hrφ
    _ _ _ _ _ _ H hHS k

end ContinuousMap
