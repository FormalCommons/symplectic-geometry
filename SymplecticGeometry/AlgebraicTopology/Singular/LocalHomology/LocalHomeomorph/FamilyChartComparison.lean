/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
import SymplecticGeometry.Topology.Homotopy.Affine
import TauCeti.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.Family
import SymplecticGeometry.Topology.MetricSpace.Tube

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
are injective on one neighbourhood of `x`. Inside it take the chart ball `U = χ.chartBall x (2ρ)`
(Tau Ceti's `OpenPartialHomeomorph.chartBall`) and the compact set `C` of points whose chart value
lies in the closed ball `closedBall (χ x) ρ`. On `U ∖ C`, the chart values of `Φ (t₀, ·)` keep a
distance `δ > 0` from the centre `φ (Φ (t₀, x))`, and for `t` near `t₀` the chart values of
`Φ (t, ·)` stay within `δ / 3` of those of `Φ (t₀, ·)` on that annulus
(`IsCompact.exists_pos_le_dist_and_eventually_dist_lt`, applied to the compact annulus of the
chart `χ`). The straight-line
homotopy in the chart between the two maps, `OpenPartialHomeomorph.convexHomotopy`, stays as close
to `Φ (t₀, ·)`, so it sends no point of `U ∖ C` into the image `S` of a closed ball of radius at
most `δ / 3`, and Tau Ceti's homotopy invariance `TauCeti.localHomologyMap_eq_of_homotopy`
makes the two maps `Hₖ(U, U ∖ C) ⟶ Hₖ(N, N ∖ S)` equal.
Restricting to points gives the claim: the restriction from `C` to a point `x'` is an isomorphism
(`TauCeti.isIso_localHomologyRestriction_symm_image`, with excision
`TauCeti.isIso_localHomologyMap`), and the chart comparison is characterized by
`TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`. Injectivity on `U` is what
makes the map from `Hₖ(U, U ∖ {x'})` the local homology isomorphism
(`TauCeti.localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom`). The part of
the argument after the choice of the homotopy holds for any two local homeomorphisms, and is
`TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy`.

## Main results

* `TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy`: two
  local homeomorphisms that are injective on an open set `U` and homotopic there, through maps that
  keep the points of `U` outside a compact set of a chart of `M` away from a compact set `L` of a
  chart of `N`, have the same local homology isomorphisms once their targets are compared through
  `L`.
* `ContinuousMap.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso`:
  the local constancy of the local homology isomorphisms of a family.
* the variant at the point `x` itself, in the namespace `ContinuousMap`,
  `exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso_of_mem_nhds`,
  in which the closed ball of the comparison has its image inside any given neighbourhood of
  `Φ (t₀, x)`, by `TauCeti.localHomologyChartIso_eq_of_subset`.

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
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]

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
    {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {π₀ π₁ : M → N} (hπ₀ : IsLocalHomeomorph π₀) (hπ₁ : IsLocalHomeomorph π₁)
    {U : Set M} (hU : IsOpen U) (hπ₀U : InjOn π₀ U) (hπ₁U : InjOn π₁ U)
    (χ : OpenPartialHomeomorph M F) {K : Set F} (hKc : IsCompact K) (hKχ : K ⊆ χ.target)
    (hKU : χ.symm '' K ⊆ U) {x' : M} (hx' : x' ∈ χ.source) (hx'K : χ x' ∈ K)
    (hKx' : StarConvex ℝ (χ x') K)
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
  -- The preimage of `φ.symm '' L` under the homotopy at either end lies in `CU`.
  have hpreS {τ : unitInterval} {g : C(U, N)} (hg : ∀ m, H (τ, m) = g m) :
      g ⁻¹' (φ.symm '' L) ⊆ CU := fun m hm ↦
    by_contra fun hmC ↦ hH τ m hmC (by rwa [hg])
  have hpreS₀ := hpreS H.apply_zero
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
  rw [← cancel_epi (localHomologyMap R (ContinuousMap.subtypeVal U) hι k),
    localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom_assoc R hπ₀ hU hπ₀U
      hx'U hι,
    localHomologyMap_subtypeVal_comp_localHomologyIsoOfIsLocalHomeomorph_hom R hπ₁ hU hπ₁U hx'U
      hι,
    ← localHomologyMap_comp_localHomologyRestriction R _
      (singleton_subset_iff.2 (⟨_, h₀L, φ.left_inv h₀⟩ : π₀ x' ∈ φ.symm '' L)) hpreS₀ k,
    Category.assoc,
    localHomologyRestriction_comp_localHomologyChartIso_hom,
    localHomologyMap_eq_of_homotopy R H hH hpreS₀ (hpreS H.apply_one) k,
    localHomologyMap_comp_localHomologyRestriction]

end TauCeti

namespace ContinuousMap

open Filter TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {P : Type*} [TopologicalSpace P] {M N E : Type w} [TopologicalSpace M] [T2Space M]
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
  set B := φ.chartBall (Φ (t₀, x)) R'
  -- A neighbourhood of `x` in the chart `χ` on which everything is controlled at `t₀`.
  set Q := χ.source ∩ interior W₀ ∩ (Φ.curry t₀ ⁻¹' B)
  have hQ : Q ∈ 𝓝 x :=
    inter_mem (inter_mem (χ.open_source.mem_nhds hxχ) (interior_mem_nhds.2 hW₀))
      ((Φ.curry t₀).continuous.continuousAt.preimage_mem_nhds
        ((φ.isOpen_chartBall _ _).mem_nhds (φ.mem_chartBall_self hcφ hR')))
  have hQa : χ.symm ⁻¹' Q ∩ χ.target ∈ 𝓝 a := by
    refine inter_mem ?_ (χ.open_target.mem_nhds (χ.map_source hxχ))
    refine (χ.continuousAt_symm (χ.map_source hxχ)).preimage_mem_nhds ?_
    rwa [χ.left_inv hxχ]
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhds_iff.1 hQa
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ > 0, 2 * ρ < ε := ⟨ε / 4, by positivity, by linarith⟩
  have hB : closedBall a (2 * ρ) ⊆ χ.symm ⁻¹' Q ∩ χ.target :=
    (closedBall_subset_ball hρε).trans hεQ
  have hcont {w : E} (hw : w ∈ closedBall a (2 * ρ)) :
      ContinuousAt (fun p : P × E ↦ Φ (p.1, χ.symm p.2)) (t₀, w) :=
    Φ.continuous.continuousAt.comp
      (continuousAt_fst.prodMk ((χ.continuousAt_symm (hB hw).2).comp continuousAt_snd))
  -- The chart values of `Φ (t₀, ·)` on the annulus `K` keep a distance `δ` from `c`, and for
  -- `t` near `t₀` those of `Φ (t, ·)` stay within `δ / 3` of them there.
  set K := closedBall a (2 * ρ) \ ball a ρ
  have hcK : c ∉ (fun w ↦ φ (Φ (t₀, χ.symm w))) '' K := by
    rintro ⟨w, ⟨hw, hwρ⟩, hwc⟩
    have h1 := (hB hw).1
    have hW : χ.symm w = x :=
      hinj.self_of_nhds (interior_subset h1.1.2) (mem_of_mem_nhds hW₀)
        (φ.injOn (φ.mem_chartBall.1 h1.2).1 hcφ hwc)
    have hwa : w = a := by rw [← χ.right_inv (hB hw).2, hW]
    exact hwρ (hwa ▸ mem_ball_self hρ)
  obtain ⟨δ, hδ, hδK, hclose⟩ :=
    ((isCompact_closedBall a _).diff isOpen_ball).exists_pos_le_dist_and_eventually_dist_lt
      (G := fun t w ↦ φ (Φ (t, χ.symm w))) (fun w hw ↦
        (φ.continuousAt (φ.mem_chartBall.1 (hB hw.1).1.2).1).comp_of_eq (hcont hw.1) rfl) hcK
  obtain ⟨r, hr, hrδ, hrR⟩ : ∃ r > 0, r ≤ δ / 3 ∧ r < R' :=
    ⟨min (δ / 3) (R' / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hrφ : closedBall c r ⊆ φ.target := (closedBall_subset_ball hrR).trans hRφ
  -- The tube lemma: for `t` near `t₀`, the closed ball is sent into the chart ball `B`.
  have htube : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ closedBall a (2 * ρ), Φ (t, χ.symm w) ∈ B :=
    (isCompact_closedBall a _).eventually_forall_of_forall_eventually
      (P := fun t w ↦ Φ (t, χ.symm w) ∈ B) fun w hw ↦
      (hcont hw).preimage_mem_nhds ((φ.isOpen_chartBall _ _).mem_nhds (hB hw).1.2)
  -- The neighbourhoods `W` and `V`.
  have hnear : {p : P × M | Φ p ∈ φ.source} ∩ {p | φ (Φ p) ∈ ball c r} ∈ 𝓝 (t₀, x) :=
    inter_mem (Φ.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hcφ))
      (((φ.continuousAt hcφ).comp Φ.continuous.continuousAt).preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self hr)))
  obtain ⟨V₁, hV₁, W₁, hW₁, hVW⟩ := mem_nhds_prod_iff.1 hnear
  set W := W₁ ∩ χ.chartBall x ρ
  have hWn : W ∈ 𝓝 x :=
    inter_mem hW₁ ((χ.isOpen_chartBall _ _).mem_nhds (χ.mem_chartBall_self hxχ hρ))
  set V := V₁ ∩ {t | InjOn (Φ.curry t) W₀} ∩ {t | ∀ w ∈ closedBall a (2 * ρ),
    Φ (t, χ.symm w) ∈ B} ∩ {t | ∀ w ∈ K, dist (φ (Φ (t, χ.symm w))) (φ (Φ (t₀, χ.symm w))) < δ / 3}
  have hVn : V ∈ 𝓝 t₀ := inter_mem (inter_mem (inter_mem hV₁ hinj) htube) hclose
  refine ⟨r, hr, hrφ, W, hWn, V, hVn, fun x' hx' t ht ↦ ?_⟩
  have ht₀ : t₀ ∈ V := mem_of_mem_nhds hVn
  have hsrc (s : P) (hs : s ∈ V) :
      Φ.curry s x' ∈ φ.source ∧ φ (Φ.curry s x') ∈ closedBall c r :=
    have h := hVW ⟨hs.1.1.1, hx'.1⟩
    ⟨h.1, ball_subset_closedBall h.2⟩
  refine ⟨(hsrc t ht).1, (hsrc t ht).2, (hsrc t₀ ht₀).1, (hsrc t₀ ht₀).2, fun k ↦ ?_⟩
  -- The open set `U` and the compact set `C'` of the chart `χ`.
  set U := χ.chartBall x (2 * ρ)
  have hUχ {m : M} (hm : m ∈ U) : m ∈ χ.source := χ.chartBall_subset_source _ _ hm
  have hUB {m : M} (hm : m ∈ U) : χ m ∈ closedBall a (2 * ρ) :=
    ball_subset_closedBall (χ.mem_chartBall.1 hm).2
  have hUW₀ : U ⊆ W₀ := fun m hm ↦ by
    simpa only [χ.left_inv (hUχ hm)] using interior_subset (hB (hUB hm)).1.1.2
  have hT (s : P) (hs : s ∈ V) {m : M} (hm : m ∈ U) : Φ (s, m) ∈ B := by
    simpa only [χ.left_inv (hUχ hm)] using hs.1.2 (χ m) (hUB hm)
  set C' := χ.symm '' closedBall a ρ
  have hρχ : closedBall a ρ ⊆ χ.target :=
    (closedBall_subset_closedBall (by linarith)).trans fun w hw ↦ (hB hw).2
  have hC'U : C' ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    refine χ.mem_chartBall.2 ⟨χ.map_target (hρχ hw), ?_⟩
    rw [χ.right_inv (hρχ hw)]
    exact closedBall_subset_ball (by linarith) hw
  have hx'a : χ x' ∈ closedBall a ρ := ball_subset_closedBall (χ.mem_chartBall.1 hx'.2).2
  set CU : Set U := Subtype.val ⁻¹' C'
  -- Off `C'`, the chart values of `Φ (t₀, ·)` are at distance at least `δ` from `c`, and those
  -- of `Φ (t, ·)` within `δ / 3` of them.
  have hK {m : M} (hm : m ∈ U) (hmC : m ∉ C') : χ m ∈ K :=
    ⟨hUB hm, fun h ↦ hmC ⟨χ m, ball_subset_closedBall h, χ.left_inv (hUχ hm)⟩⟩
  have hfar {m : M} (hm : m ∈ U) (hmC : m ∉ C') : δ ≤ dist (φ (Φ (t₀, m))) c := by
    simpa only [χ.left_inv (hUχ hm)] using hδK (χ m) (hK hm hmC)
  have hcloseU {m : M} (hm : m ∈ U) (hmC : m ∉ C') :
      dist (φ (Φ (t, m))) (φ (Φ (t₀, m))) < δ / 3 := by
    simpa only [χ.left_inv (hUχ hm)] using ht.2 (χ m) (hK hm hmC)
  -- The straight-line homotopy in the chart `φ`, which stays within `δ / 3` of `Φ (t₀, ·)`.
  set f : C(U, N) := ⟨Φ.curry t ∘ Subtype.val, (hΦ t).continuous.comp continuous_subtypeVal⟩
  set g : C(U, N) := ⟨Φ.curry t₀ ∘ Subtype.val, (hΦ t₀).continuous.comp continuous_subtypeVal⟩
  have hf (m : U) : f m ∈ φ.source ∧ φ (f m) ∈ ball c R' :=
    φ.mem_chartBall.1 (hT t ht m.property)
  have hg (m : U) : g m ∈ φ.source ∧ φ (g m) ∈ ball c R' :=
    φ.mem_chartBall.1 (hT t₀ ht₀ m.property)
  let H := φ.convexHomotopy (convex_ball c R') hRφ hf hg
  have hHS : ∀ (τ : unitInterval) (m : U), m ∉ CU → H (τ, m) ∉ φ.symm '' closedBall c r := by
    rintro τ ⟨m, hm⟩ hmC ⟨l, hl, hHl⟩
    have h2 : dist l (φ (Φ (t₀, m))) < δ / 3 := by
      rw [← φ.right_inv (hrφ hl), hHl]
      exact (φ.dist_apply_convexHomotopy_apply_le _ hRφ hf hg (τ, ⟨m, hm⟩)).trans_lt
        (hcloseU hm hmC)
    have h3 := dist_triangle (φ (Φ (t₀, m))) l c
    rw [dist_comm (φ (Φ (t₀, m))) l] at h3
    linarith [hfar hm hmC, mem_closedBall.1 hl]
  exact localHomologyIsoOfIsLocalHomeomorph_hom_comp_localHomologyChartIso_hom_of_homotopy R
    (hΦ t) (hΦ t₀) (χ.isOpen_chartBall _ _) (ht.1.1.2.mono hUW₀) (ht₀.1.1.2.mono hUW₀) χ
    (isCompact_closedBall a ρ) hρχ hC'U
    (χ.mem_chartBall.1 hx'.2).1 hx'a ((convex_closedBall a ρ).starConvex hx'a) φ
    (isCompact_closedBall c r) hrφ _ _ _ _ _ _ H hHS k

/-- **The local homology isomorphisms of a family, compared inside a given neighbourhood.** Let
`Φ : C(P × M, N)` be a continuous family of local homeomorphisms `Φ.curry t` between Hausdorff
spaces charted on a finite-dimensional real normed space `E`, let `U` be a neighbourhood of
`Φ (t₀, x)` and `φ` the chart of `N` at `Φ (t₀, x)`. There is a closed ball
`L = closedBall (φ (Φ (t₀, x))) r` in the target of `φ` with `φ.symm '' L ⊆ U` such that, for `t`
near `t₀`, the points `Φ (t, x)` and `Φ (t₀, x)` lie in the source of `φ` with chart values in
`L`, and in every degree `k` the local homology isomorphism of `Φ.curry t` at `x`, followed by the
comparison `TauCeti.localHomologyChartIso` through `L` from `Φ (t, x)` to `Φ (t₀, x)`, is the
local homology isomorphism of `Φ.curry t₀` at `x`. -/
theorem exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso_of_mem_nhds
    (Φ : C(P × M, N)) (hΦ : ∀ t, IsLocalHomeomorph (Φ.curry t)) (x : M) (t₀ : P) {U : Set N}
    (hU : U ∈ 𝓝 (Φ (t₀, x))) :
    ∃ r > 0, ∃ hr : closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r ⊆
        (chartAt E (Φ (t₀, x))).target,
      (chartAt E (Φ (t₀, x))).symm '' closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r ⊆ U ∧
      ∀ᶠ t in 𝓝 t₀,
        ∃ (h : Φ.curry t x ∈ (chartAt E (Φ (t₀, x))).source)
          (hL : chartAt E (Φ (t₀, x)) (Φ.curry t x) ∈
            closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r)
          (h₀ : Φ.curry t₀ x ∈ (chartAt E (Φ (t₀, x))).source)
          (hL₀ : chartAt E (Φ (t₀, x)) (Φ.curry t₀ x) ∈
            closedBall (chartAt E (Φ (t₀, x)) (Φ (t₀, x))) r),
          ∀ k, (localHomologyIsoOfIsLocalHomeomorph R (hΦ t) x k).hom ≫
              (localHomologyChartIso R (chartAt E (Φ (t₀, x))) (isCompact_closedBall _ r) hr
                h hL ((convex_closedBall _ r).starConvex hL) h₀ hL₀
                ((convex_closedBall _ r).starConvex hL₀) k).hom =
            (localHomologyIsoOfIsLocalHomeomorph R (hΦ t₀) x k).hom := by
  obtain ⟨r, hr, hrφ, W, hW, V, hV, hkey⟩ :=
    Φ.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso (E := E) R hΦ
      x t₀
  set φ := chartAt E (Φ (t₀, x))
  set c := φ (Φ (t₀, x))
  have hc : Φ (t₀, x) ∈ φ.source := mem_chart_source E _
  -- a smaller closed ball around `c` whose image lies in `U`
  have hUc : φ.symm ⁻¹' U ∈ 𝓝 c := by
    refine (φ.continuousAt_symm (φ.map_source hc)).preimage_mem_nhds ?_
    rwa [φ.left_inv hc]
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hUc
  set r' := min r (ε / 2)
  have hr' : 0 < r' := lt_min hr (half_pos hε)
  have hr'r : closedBall c r' ⊆ closedBall c r := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨r', hr', hr'r.trans hrφ, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hεU (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) hy)
  -- for `t` near `t₀`, the chart value of `Φ (t, x)` lies in that ball
  have hnear : ∀ᶠ t in 𝓝 t₀, φ (Φ (t, x)) ∈ ball c r' :=
    ((φ.continuousAt hc).comp (f := fun t ↦ Φ (t, x))
      (Φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hr'))
  filter_upwards [hV, hnear] with t ht htb
  obtain ⟨h1, hL1, h0, hL0, heq⟩ := hkey x (mem_of_mem_nhds hW) t ht
  have hL1' : φ (Φ.curry t x) ∈ closedBall c r' := ball_subset_closedBall htb
  have hL0' : φ (Φ.curry t₀ x) ∈ closedBall c r' := mem_closedBall_self hr'.le
  refine ⟨h1, hL1', h0, hL0', fun k ↦ ?_⟩
  -- the chart comparison through the smaller ball is that through `closedBall c r`
  rw [localHomologyChartIso_eq_of_subset R φ _ hrφ h1 hL1 _ h0 hL0 _ (isCompact_closedBall c r')
    hr'r hL1' _ hL0' _]
  exact heq k

end ContinuousMap
