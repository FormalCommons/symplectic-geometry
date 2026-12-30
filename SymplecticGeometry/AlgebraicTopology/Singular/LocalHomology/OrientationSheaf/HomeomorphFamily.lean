/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.FamilyChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Transport of orientation sheaves along a continuous family of homeomorphisms

Let `M` be a Hausdorff space charted with corners on a finite-dimensional real normed space `E`,
with model `I`, let `P` be a topological space and `h : P → (M ≃ₜ M)` a family of homeomorphisms
with `(t, y) ↦ h t y` continuous. A section `s` of the orientation sheaf of `M` over an open set
`U` is transported along `h t` to a section over `(h t)⁻¹ U`, by the inverse of
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`. This file shows that at a point
`x` of the interior `M°` with `h t₀ x ∈ U`, the germ at `x` of the transported section does not
change for `t` near `t₀`
(`SymplecticGeometry.eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq`).

The proof reads everything in the local homology of the interior `M°`, which is charted on `E`
without boundary, through `SymplecticGeometry.orientationSheafInteriorStalkIso`:

* the germ of `s` at `φ x` is the germ at `x` of the section transported along a homeomorphism
  `φ`, followed by the map of local homology of the restriction `φ°` of `φ` to the interiors
  (`SymplecticGeometry.germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp`);
* the germs of `s` at two points of a compact star-convex set of a chart of `M°` inside `U`
  correspond under `TauCeti.localHomologyChartIso`
  (`SymplecticGeometry.germ_orientationSheafInteriorStalkIso_hom_comp_localHomologyChartIso_hom`);
* the restrictions `(h t)°` form a continuous family of homeomorphisms of `M°`, whose local
  homology isomorphisms at `x` are locally constant once compared through a closed ball of a
  chart whose image lies in `U` (in the namespace `ContinuousMap`,
  `exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso_of_mem_nhds`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 8.3.1,
  which uses this fact.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the local constancy of local
  degrees, and Section 3.3, local homology and orientations.
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti Filter Metric Set

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  {P : Type*} [TopologicalSpace P]

/-- **The germs of the transport along a continuous family of homeomorphisms are locally
constant in the parameter at interior points.** Let `h : P → (M ≃ₜ M)` be a family of
homeomorphisms with `(t, y) ↦ h t y` continuous, `U` an open set of `M`, `x` a point of the
interior `M°` and `t₀ : P` with `h t₀ x ∈ U`. For `t` near `t₀`, `h t x` lies in `U`, and the map
that sends a section of the orientation sheaf over `U` to the germ at `x` of its transport along
`h t` (the inverse of `orientationSheafPushforwardIsoOfHomeomorph`) is the same as for `t₀`. -/
theorem eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq
    (h : P → (M ≃ₜ M)) (hh : Continuous fun q : P × M ↦ h q.1 q.2) (U : Opens M)
    (x : I.interior M) (t₀ : P) (hx : h t₀ x.val ∈ U) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : h t x.val ∈ U,
      (orientationSheafPushforwardIsoOfHomeomorph k I I (h t)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x.val hxt =
        (orientationSheafPushforwardIsoOfHomeomorph k I I (h t₀)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x.val hx := by
  -- the family of the restrictions of `h t` to the interior `M°`
  let ho : P → (I.interior M ≃ₜ I.interior M) := fun t ↦
    (h t).restrictModelWithCornersInterior I I rfl
  let Φ : C(P × I.interior M, I.interior M) :=
    ⟨fun q ↦ ho q.1 q.2, (hh.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _⟩
  have hΦ : ∀ t, IsLocalHomeomorph (Φ.curry t) := fun t ↦ (ho t).isLocalHomeomorph
  obtain ⟨r, -, hrφ, hLU, hev⟩ :=
    Φ.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso_of_mem_nhds
      (E := E) (ModuleCat.of k k) hΦ x t₀
      ((U.isOpen.preimage continuous_subtypeVal).mem_nhds hx)
  set φ := chartAt E (Φ (t₀, x))
  set c := φ (Φ (t₀, x))
  have hLU' : Subtype.val '' (φ.symm '' closedBall c r) ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hLU hy
  filter_upwards [hev] with t ⟨h1, hL1, h0, hL0, heq⟩
  have hxt : h t x.val ∈ U := hLU ⟨_, hL1, φ.left_inv h1⟩
  refine ⟨hxt, ?_⟩
  -- the local homology isomorphisms of the homeomorphisms `ho s` are their maps of local homology
  have hloc (s : P) : (localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) (hΦ s) x
      (finrank ℝ E)).hom = localHomologyMap (ModuleCat.of k k) (ho s).toContinuousMap
        (S := {x}) (T := {ho s x}) (fun _ h ↦ (ho s).injective (mem_singleton_iff.1 h))
        (finrank ℝ E) :=
    localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap (ModuleCat.of k k)
      (ho s).toContinuousMap (ho s).isOpenEmbedding x _
  have hm := heq (finrank ℝ E)
  rw [hloc t, hloc t₀] at hm
  have hB := germ_orientationSheafInteriorStalkIso_hom_comp_localHomologyChartIso_hom k I φ
    (isCompact_closedBall c r) hrφ h1 hL1 ((convex_closedBall c r).starConvex hL1)
    h0 hL0 ((convex_closedBall c r).starConvex hL0) U hLU'
  have hAt := germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp_assoc k I I (h t) U x
    hxt (localHomologyChartIso (ModuleCat.of k k) φ (isCompact_closedBall c r) hrφ h1 hL1
      ((convex_closedBall c r).starConvex hL1) h0 hL0 ((convex_closedBall c r).starConvex hL0)
      (finrank ℝ E)).hom
  have hA₀ := germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp k I I (h t₀) U x hx
  have : IsIso (localHomologyMap (ModuleCat.of k k) (ho t₀).toContinuousMap
      (S := {x}) (T := {ho t₀ x}) (fun _ h ↦ (ho t₀).injective (mem_singleton_iff.1 h))
      (finrank ℝ E)) := by
    rw [← hloc t₀]
    exact Iso.isIso_hom _
  -- a term: the composites are well typed only up to unfolding the pushforward and the
  -- restriction of `h t` to `M°`, so `rw` cannot rewrite or reassociate them
  refine (cancel_mono ((orientationSheafInteriorStalkIso k M I x).hom ≫
    localHomologyMap (ModuleCat.of k k) (ho t₀).toContinuousMap
      (S := {x}) (T := {ho t₀ x}) (fun _ h ↦ (ho t₀).injective (mem_singleton_iff.1 h))
      (finrank ℝ E))).1 ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  exact (whisker_eq _ (whisker_eq _ (whisker_eq _ hm.symm))).trans (hAt.symm.trans (hB.trans hA₀))

end SymplecticGeometry

end
