/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.FamilyChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.SectionExt

/-!
# Transport of orientation sheaves along a continuous family of homeomorphisms

Let `M` be a Hausdorff space charted with corners on a finite-dimensional real normed space `E`,
with model `I`, let `P` be a topological space and `h : P → (M ≃ₜ M)` a family of homeomorphisms
with `(t, y) ↦ h t y` continuous. A section `s` of the orientation sheaf of `M` over an open set
`U` is transported along `h t` to a section over `(h t)⁻¹ U`, by the inverse of
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`. This file shows that at every
point `x` of `M`, on the boundary or not, with `h t₀ x ∈ U`, the germ at `x` of the transported
section does not change for `t` near `t₀`
(`SymplecticGeometry.eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq`).
For a preconnected parameter space and a section over all of `M`, the germ at `x` of the
transport is then independent of the parameter
(`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph_inv_app_top_germ_eq`).

The same holds for the comparison
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` of the pullback along `h t`,
read after the unit of the adjunction between pullback and pushforward along `h t`
(`SymplecticGeometry.eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ_eq`),
and for its form `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` on spaces charted on
`HalfSpaceOrSelf m`. For a homeomorphism, that composite is the inverse of the transport of the
underlying continuous map
(`pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app`),
which has the same germs as the inverse of the transport
(`orientationSheafPushforwardIsoOfHomeomorph_inv_hom_app_comp_germ`), so the statement is the one
above, for the family `h` itself.

The first step is the case of a point `x` of the interior `M°`
(`eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq_of_mem_interior`). Its
proof reads everything in the local homology of `M°`, which is charted on `E` without boundary,
through `SymplecticGeometry.orientationSheafInteriorStalkIso`:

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

At an arbitrary point `x`, take a neighbourhood `T × O` of `(t₀, x)` that `(t, y) ↦ h t y` sends
into `U`, with `O` open and `O ∩ M°` preconnected
(`ModelWithCorners.exists_isOpen_isPreconnected_inter_interior_of_chart`). Since `M°` is dense,
`O` is preconnected and contains an interior point `x'`. For `t` near `t₀` the two transported
sections, restricted to `O`, have the same germ at `x'` by the interior case, so the same germ at
`x`, since the orientation sheaf is locally constant
(`SymplecticGeometry.orientationSheaf_isLocallyConstant`,
`TopCat.Sheaf.germ_eq_of_isPreconnected`).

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
theorem eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq_of_mem_interior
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

/-- **The germs of the transport along a continuous family of homeomorphisms are locally
constant in the parameter.** Let `h : P → (M ≃ₜ M)` be a family of homeomorphisms with
`(t, y) ↦ h t y` continuous, `U` an open set of `M`, `x` a point of `M`, on the boundary or not,
and `t₀ : P` with `h t₀ x ∈ U`. For `t` near `t₀`, `h t x` lies in `U`, and the map that sends a
section of the orientation sheaf over `U` to the germ at `x` of its transport along `h t` (the
inverse of `orientationSheafPushforwardIsoOfHomeomorph`) is the same as for `t₀`. -/
theorem eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq
    (h : P → (M ≃ₜ M)) (hh : Continuous fun q : P × M ↦ h q.1 q.2) (U : Opens M)
    (x : M) (t₀ : P) (hx : h t₀ x ∈ U) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : h t x ∈ U,
      (orientationSheafPushforwardIsoOfHomeomorph k I I (h t)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x hxt =
        (orientationSheafPushforwardIsoOfHomeomorph k I I (h t₀)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x hx := by
  -- a neighbourhood `T × N` of `(t₀, x)` that `(t, y) ↦ h t y` sends into `U`
  obtain ⟨T, hT, N, hN, hTN⟩ := mem_nhds_prod_iff.1 <|
    (U.isOpen.preimage hh).mem_nhds (show (t₀, x) ∈ _ from hx)
  -- an open `O ⊆ N` around `x` whose interior points form a preconnected dense subset
  obtain ⟨O, hON, hO, hxO, hOc⟩ := I.exists_isOpen_isPreconnected_inter_interior_of_chart x
    (fun _ hz ↦ I.mem_interior_iff_extChartAt_mem_interior_range_of_finiteDimensional hz) hN
  have hd := I.dense_interior_of_finiteDimensional (M := M)
  have hOp : IsPreconnected O := hOc.subset_closure inter_subset_left
    (hd.open_subset_closure_inter hO)
  obtain ⟨x', hx'O, hx'I⟩ := hd.inter_open_nonempty O hO ⟨x, hxO⟩
  have hmem {t : P} (ht : t ∈ T) {y : M} (hy : y ∈ O) : h t y ∈ U :=
    hTN (mk_mem_prod ht (hON hy))
  have hev :=
    eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq_of_mem_interior k I h hh
      U ⟨x', hx'I⟩ t₀ (hmem (mem_of_mem_nhds hT) hx'O)
  filter_upwards [hev, hT] with t ⟨_, hgerm⟩ ht
  refine ⟨hmem ht hxO, ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)⟩
  let O' : Opens M := ⟨O, hO⟩
  -- the transport of `s` along `h τ`, restricted to `O`, has the germs of the transport
  have hres {τ : P} (hτ : τ ∈ T) (y : M) (hy : y ∈ O') :
      (orientationSheaf k M I).presheaf.germ O' y hy
        ((orientationSheaf k M I).presheaf.map (homOfLE (show O' ≤ _ from fun _ hz ↦ hmem hτ hz)).op
          ((orientationSheafPushforwardIsoOfHomeomorph k I I (h τ)).inv.hom.app
            (Opposite.op U) s)) =
        ((orientationSheafPushforwardIsoOfHomeomorph k I I (h τ)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ y (hmem hτ hy)) s :=
    (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans (ConcreteCategory.comp_apply _ _ _).symm
  have hT₀ := mem_of_mem_nhds hT
  have key := TopCat.Sheaf.germ_eq_of_isPreconnected (orientationSheaf_isLocallyConstant k M I)
    (O := O') hOp hx'O ((hres ht x' hx'O).trans
      ((ConcreteCategory.congr_hom hgerm s).trans (hres hT₀ x' hx'O).symm)) x hxO
  exact (hres ht x hxO).symm.trans (key.trans (hres hT₀ x hxO))

/-- **The germs of the transport of a global section along a continuous family of homeomorphisms
do not depend on the parameter, for a preconnected parameter space.** Let `P` be preconnected and
`h : P → (M ≃ₜ M)` a family of homeomorphisms with `(t, y) ↦ h t y` continuous. For every point
`x` of `M`, the map that sends a section of the orientation sheaf over all of `M` to the germ at
`x` of its transport along `h t` is the same for all `t : P`. -/
theorem orientationSheafPushforwardIsoOfHomeomorph_inv_app_top_germ_eq [PreconnectedSpace P]
    (h : P → (M ≃ₜ M)) (hh : Continuous fun q : P × M ↦ h q.1 q.2) (x : M) (t t' : P) :
    (orientationSheafPushforwardIsoOfHomeomorph k I I (h t)).inv.hom.app (Opposite.op ⊤) ≫
        (orientationSheaf k M I).presheaf.germ _ x (Opens.mem_top (h t x)) =
      (orientationSheafPushforwardIsoOfHomeomorph k I I (h t')).inv.hom.app (Opposite.op ⊤) ≫
        (orientationSheaf k M I).presheaf.germ _ x (Opens.mem_top (h t' x)) := by
  refine ((IsLocallyConstant.iff_eventually_eq fun t ↦
    (orientationSheafPushforwardIsoOfHomeomorph k I I (h t)).inv.hom.app (Opposite.op ⊤) ≫
      (orientationSheaf k M I).presheaf.germ _ x (Opens.mem_top (h t x))).2
    fun t₀ ↦ ?_).apply_eq_of_preconnectedSpace t t'
  filter_upwards [eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq k I h hh
    ⊤ x t₀ (Opens.mem_top _)] with t ⟨_, hgerm⟩ using hgerm


/-- **The germs of the pullback comparison along a continuous family of homeomorphisms are locally
constant in the parameter.** Let `h : P → (M ≃ₜ M)` be a family of homeomorphisms with
`(t, y) ↦ h t y` continuous, `V` an open set of `M`, `x` a point of `M`, on the boundary or not,
and `t₀ : P` with `h t₀ x ∈ V`. For `t` near `t₀`, `h t x` lies in `V`, and the map that sends a
section of the orientation sheaf over `V` to the germ at `x` of its image under the unit of the
adjunction between pullback and pushforward along `h t`, followed by
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for `h t`, is the same as for `t₀`. -/
theorem eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ_eq
    (h : P → (M ≃ₜ M)) (hh : Continuous fun q : P × M ↦ h q.1 q.2) (V : Opens M)
    (x : M) (t₀ : P) (hx : h t₀ x ∈ V) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : h t x ∈ V,
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (h t).toContinuousMap)
          (orientationSheaf k M I)).app (Opposite.op V) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I (h t).toContinuousMap
          ((h t).isHomeomorph.isOpenEmbedding
            (f := (h t).toContinuousMap)).isLocalHomeomorph).hom.hom.app _ ≫
        (orientationSheaf k M I).presheaf.germ _ x hxt =
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (h t₀).toContinuousMap)
          (orientationSheaf k M I)).app (Opposite.op V) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I (h t₀).toContinuousMap
          ((h t₀).isHomeomorph.isOpenEmbedding
            (f := (h t₀).toContinuousMap)).isLocalHomeomorph).hom.hom.app _ ≫
        (orientationSheaf k M I).presheaf.germ _ x hx := by
  filter_upwards [eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq k I h hh V
    x t₀ hx] with t ⟨hxt, hgerm⟩
  refine ⟨hxt, ?_⟩
  rw [orientationSheafPushforwardIsoOfHomeomorph_inv_hom_app_comp_germ,
    orientationSheafPushforwardIsoOfHomeomorph_inv_hom_app_comp_germ,
    ← pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app k I I
      (h t) V,
    ← pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app k I I
      (h t₀) V] at hgerm
  -- not `simpa [Category.assoc]`: the goal's morphisms start at `(orientationSheaf k M I).presheaf`
  -- and those of `hgerm` at `(orientationSheaf k M I).obj`, the same presheaf, so `simp` does not
  -- reassociate both alike
  exact (Category.assoc _ _ _).symm.trans (hgerm.trans (Category.assoc _ _ _))

section HalfSpaceOrSelf

variable {m : ℕ} {N : Type w} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (HalfSpaceOrSelf.{w} m) N]

/-- `eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ_eq` for a space `N`
charted on `HalfSpaceOrSelf m` and the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` for a proof `hm` of `m = m`, as it arises
when the dimension of `N` is an expression that the comparison receives with a proof that it is
equal to itself. -/
theorem eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_germ_eq
    (hm : m = m) (h : P → (N ≃ₜ N)) (hh : Continuous fun q : P × N ↦ h q.1 q.2) (V : Opens N)
    (x : N) (t₀ : P) (hx : h t₀ x ∈ V) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : h t x ∈ V,
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (h t).toContinuousMap)
          (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf m))).app (Opposite.op V) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hm (h t).toContinuousMap
          ((h t).isHomeomorph.isOpenEmbedding
            (f := (h t).toContinuousMap)).isLocalHomeomorph).hom.hom.app _ ≫
        (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf m)).presheaf.germ _ x hxt =
      (TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (h t₀).toContinuousMap)
          (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf m))).app (Opposite.op V) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hm (h t₀).toContinuousMap
          ((h t₀).isHomeomorph.isOpenEmbedding
            (f := (h t₀).toContinuousMap)).isLocalHomeomorph).hom.hom.app _ ≫
        (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf m)).presheaf.germ _ x hx := by
  filter_upwards [eventually_unit_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_germ_eq k
    (modelWithCornersHalfSpaceOrSelf m) h hh V x t₀ hx] with t ⟨hxt, hgerm⟩
  refine ⟨hxt, ?_⟩
  rwa [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl,
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]

end HalfSpaceOrSelf

end SymplecticGeometry

end
