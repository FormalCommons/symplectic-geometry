/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# The cohomology sheaf of the relative cone on the interior of a manifold

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`k` a ring. The sheaf `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` on `M` is the sheaf of
the K-sheaf `K ↦ H⁰(cone(C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)))`. This file
identifies its restriction to the interior `M°` of `M` with the restriction of the orientation
sheaf `orientationSheaf k M I`. Here `I : ModelWithCorners ℝ E H` is any model with
`[ChartedSpace H M]`, `finrank ℝ E = n + 1` and `N ⊆ I.boundary M`, and `M°` is
`I.interiorOpens M`; the model `𝓡∂ (n + 1)` is the case `I = 𝓡∂ (n + 1)`.

A compact set `K ⊆ M°` does not meet `N`, which lies in the boundary, so the relative chains
`C(N, N ∖ K) = C(N, N)` vanish (`SymplecticGeometry.relativeConeSupportOf_eq_empty_iff`). The
inclusion `C_(n + 1 - •)(M, M ∖ K) ⟶ cone` of the target into the mapping cone
(`CategoryTheory.NatTrans.mappingConeInr`) is then an isomorphism
(`SymplecticGeometry.isIso_inr_relativeConeInclusion_app_of_disjoint`), and the cohomology in
degree `0` of the relative chains is `H_(n+1)(M, M ∖ K)` (`TauCeti.localChainKPresheafHomologyIso`).
Excision along `M° → M` (`TauCeti.localHomologyKPresheafPullbackIso`) identifies this with
`H_(n+1)(M°, M° ∖ K)`. So:

* `SymplecticGeometry.relativeConeHomologyZeroKPresheafPullbackIso`: the pullback to `M°` of the
  K-sheaf `relativeConeHomologyZeroKSheaf S hN`, for coefficients in any module `S`, is the local
  homology K-presheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)`. The lemma
  `SymplecticGeometry.inr_comp_relativeConeHomologyZeroKPresheafPullbackIso_hom_app`
  computes it along a compact `K ⊆ M°`: after the inclusion into the cone
  (`SymplecticGeometry.relativeConeHomologyZeroInteriorInr`), it is the identification of the
  cohomology in degree `0` of `C_(n + 1 - •)(M, M ∖ K)` with `H_(n+1)(M, M ∖ K)`, followed by
  excision.
  Followed by the map `H_(n+1)(M°, M° ∖ K) ⟶ H_(n+1)(M, M ∖ K)` that the inclusion induces, its
  component at `K` is the identification of the cohomology of the cone at `K`, a compact set that
  misses `N`, with `H_(n+1)(M, M ∖ K)`
  (`SymplecticGeometry.relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap`,
  through `SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`).
  At a point `x` of `M°`, with `{x}` read as a compact subset of `M`, this is
  `relativeConeHomologyZeroKPresheafPullbackIso_hom_app_singleton_comp_localHomologyMap`.
* `SymplecticGeometry.relativeConeHomologyZeroKSheafPullbackIso`: the same, for coefficients in
  any module `S`, as an isomorphism of K-sheaves with the orientation K-sheaf
  `TauCeti.orientationKSheaf S` of `M°`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`: the restrictions to `M°` of
  `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` and of `orientationSheaf k M I`
  are isomorphic. The lemma
  `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict` computes it on
  sections: the component on a compact `L` of the image of a section over an open `V ⊇ L` of `M°`
  is the component of the section on `L` followed by the K-sheaf isomorphism at `L`.

Since the orientation sheaf is the pushforward from `M°` of its restriction there, the last
isomorphism extends to a morphism on all of `M`:

* `SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf`: the morphism from
  `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` to `orientationSheaf k M I`
  that corresponds to `relativeConeHomologyZeroSheafRestrictIso` under the adjunction between
  restriction to `M°` and pushforward along `M° → M`
  (`IsOpen.sheafRestrictPushforwardAdjunction`): the unit of the adjunction
  followed by the pushforward of the isomorphism. Its restriction to `M°` is that isomorphism
  (`SymplecticGeometry.sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
  On sections, the component of the image of a section on a compact subset of `M°` is the component
  of the section followed by the K-sheaf isomorphism
  (`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_kRestrict`). So at a
  point `x` of `M°`, the germ of the image of a section, read in `H_(n+1)(M°, M° ∖ x)` and sent to
  `H_(n+1)(M, M ∖ x)` by the inclusion, is the germ of the section read in `H_(n+1)(M, M ∖ x)`
  through `SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`
  (`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ`).
* Over an open set `W` that contains `M°`, such as the set `M° ∪ int N` of the points of `M°`
  and of the interior of `N` in `∂M` (outside of which the stalks of the cohomology sheaf vanish,
  `SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`): the restriction of the
  comparison map to `W`, read through the identification
  `SymplecticGeometry.orientationSheafRestrictIsoPushforward` of the restriction of the
  orientation sheaf to `W` with its pushforward from `M°`, is the unit along
  `M° → W` followed by the pushforward of `relativeConeHomologyZeroSheafRestrictIso`
  (`sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso`, for any
  open set containing `M°`).

For `N = ∅` the sheaf is the orientation sheaf of `M` relative to its boundary. Like
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso`, the last isomorphism is an instance
of `SymplecticGeometry.orientationSheafInteriorRestrictIsoOf`.

`orientationSheaf` asks that `M`, the coefficients and the model space `E` lie in one universe
`w`; the K-presheaf comparison `relativeConeHomologyZeroKPresheafPullbackIso` takes `E` in any
universe.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2 and Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

section Interior

variable {n : ℕ} {M : Type w} [TopologicalSpace M]
  {N : Set M}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- For a model `I` of `M`, a compact subset of the interior of `M`, seen in `M`, does not meet a
subset `N` of the boundary. -/
lemma disjoint_map_subtypeVal_interiorOpens (hN : N ⊆ I.boundary M)
    (K : Compacts (TopCat.of (I.interiorOpens M))) :
    Disjoint N (Compacts.coeOrderHom (TopCat.of M) (K.map Subtype.val continuous_subtypeVal)) := by
  rw [Compacts.coeOrderHom_apply, Compacts.coe_map]
  refine (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).symm.mono
    hN ?_
  rintro _ ⟨x, -, rfl⟩
  exact x.property

omit [FiniteDimensional ℝ E] in
/-- For a model `I` of `M`, a point of the interior of `M`, seen in `M`, does not lie in a subset
`N` of the boundary. -/
lemma disjoint_singleton_interior (hN : N ⊆ I.boundary M) (x : I.interior M) :
    Disjoint N (Compacts.coeOrderHom (TopCat.of M) {x.val}) := by
  rw [Compacts.coeOrderHom_apply, Compacts.coe_singleton, Set.disjoint_singleton_right]
  exact fun h ↦ Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := I))
    x.property (hN h)

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

variable (n N I) in
/-- The inclusion of `C_(n + 1 - •)(M, M ∖ K)` into the relative cone on `M`, on cohomology in
degree `0`, along the compact subsets `K` of the interior `M°`. -/
def relativeConeHomologyZeroInteriorInr :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (I.interiorOpens M).subtypeVal)).obj
        (localChainKPresheaf S (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (I.interiorOpens M).subtypeVal)).obj
        (relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) :=
  Functor.whiskerRight (Functor.whiskerLeft
    (Compacts.map_mono (TopCat.ofHom (I.interiorOpens M).subtypeVal)
      continuous_subtypeVal).functor.op
    (NatTrans.mappingConeInr
      (relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1))))
    (homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0)

/-- At a compact `K ⊆ M°`, `relativeConeHomologyZeroInteriorInr` is the map on cohomology in
degree `0` of the inclusion `mappingCone.inr` of the target into the mapping cone at `K`. -/
lemma relativeConeHomologyZeroInteriorInr_app
    (K : (Compacts (TopCat.of (I.interiorOpens M)))ᵒᵖ) :
    (relativeConeHomologyZeroInteriorInr n N I S).app K =
      homologyMap (CochainComplex.mappingCone.inr
        ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
          (op (K.unop.map Subtype.val continuous_subtypeVal)))) 0 :=
  (rfl)

/-- On the interior of `M`, the inclusion of the relative chains of `M` into the relative cone
is an isomorphism on cohomology in degree `0`. -/
theorem isIso_relativeConeHomologyZeroInteriorInr (hN : N ⊆ I.boundary M) :
    IsIso (relativeConeHomologyZeroInteriorInr n N I S) := by
  have : ∀ K, IsIso ((relativeConeHomologyZeroInteriorInr n N I S).app K) := fun K ↦ by
    rw [relativeConeHomologyZeroInteriorInr_app]
    have := isIso_inr_relativeConeInclusion_app_of_disjoint S (n + 1)
      (disjoint_map_subtypeVal_interiorOpens hN K.unop)
    exact Functor.map_isIso (homologyFunctor _ _ 0) _
  exact NatIso.isIso_of_isIso_app _

variable [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [T2Space M]

/-- **The cohomology K-sheaf of the relative cone on the interior.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a model `I` of `M` with
`N ⊆ I.boundary M` and coefficients in a module `S`, the pullback to the interior
`M° = I.interiorOpens M` of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` is
the local homology K-presheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)` of `M°`. On a compact `K ⊆ M°`, the
relative chains of `N` along `K` vanish, so the cohomology in degree `0` of the cone is that of
`C_(n + 1 - •)(M, M ∖ K)`, which is `H_(n+1)(M, M ∖ K)`, and excision along `M° → M` identifies
it with `H_(n+1)(M°, M° ∖ K)`. -/
def relativeConeHomologyZeroKPresheafPullbackIso
    (hNI : N ⊆ I.boundary M) (hN : IsTameBoundarySubset n N) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (I.interiorOpens M).subtypeVal)).obj
        (relativeConeHomologyZeroKSheaf S hN).obj ≅
      localHomologyKPresheaf S (I.interiorOpens M) (n + 1) :=
  haveI := isIso_relativeConeHomologyZeroInteriorInr (n := n) S hNI
  eqToIso (congrArg (TopCat.KPresheaf.pullback _).obj (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
    (asIso (relativeConeHomologyZeroInteriorInr n N I S)).symm ≪≫
    (TopCat.KPresheaf.pullback _).mapIso
      (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)) ≪≫
    localHomologyKPresheafPullbackIso S
      (I.interiorOpens M : Opens M).isOpenEmbedding' (n + 1)

lemma relativeConeHomologyZeroKPresheafPullbackIso_def
    (hNI : N ⊆ I.boundary M) (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroKPresheafPullbackIso S hNI hN =
      haveI := isIso_relativeConeHomologyZeroInteriorInr (n := n) S hNI
      eqToIso (congrArg (TopCat.KPresheaf.pullback _).obj
          (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
        (asIso (relativeConeHomologyZeroInteriorInr n N I S)).symm ≪≫
        (TopCat.KPresheaf.pullback _).mapIso
          (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)) ≪≫
        localHomologyKPresheafPullbackIso S
          (I.interiorOpens M : Opens M).isOpenEmbedding' (n + 1) :=
  (rfl)

/-- **`relativeConeHomologyZeroKPresheafPullbackIso` along a compact set.** For a compact
`K ⊆ M°`, the inclusion of `C_(n + 1 - •)(M, M ∖ K)` into the relative cone, on cohomology in
degree `0`, followed by the component of the isomorphism at `K`, is the identification of the
cohomology in degree `0` of `C_(n + 1 - •)(M, M ∖ K)` with `H_(n+1)(M, M ∖ K)`
(`TauCeti.localChainKPresheafHomologyIso`, by `HomologicalComplex.extendHomologyIso`) followed by
the excision isomorphism
`H_(n+1)(M, M ∖ K) ≅ H_(n+1)(M°, M° ∖ K)`, the inverse of the map that the inclusion `M° → M`
induces (`TauCeti.localHomologyKPresheafPullbackIso_inv_app`). -/
theorem inr_comp_relativeConeHomologyZeroKPresheafPullbackIso_hom_app
    (hNI : N ⊆ I.boundary M) (hN : IsTameBoundarySubset n N)
    (K : Compacts (TopCat.of (I.interiorOpens M))) :
    (relativeConeHomologyZeroInteriorInr n N I S).app (op K) ≫
      eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback
          (TopCat.ofHom (I.interiorOpens M).subtypeVal)).obj P).obj (op K))
        (relativeConeHomologyZeroKSheaf_obj S hN).symm) ≫
      (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN).hom.app (op K) =
      ((TopCat.KPresheaf.pullback _).map
          (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)).hom).app
          (op K) ≫
        (localHomologyKPresheafPullbackIso S
          (I.interiorOpens M : Opens M).isOpenEmbedding' (n + 1)).hom.app (op K) := by
  have := isIso_relativeConeHomologyZeroInteriorInr (n := n) S hNI
  simp only [relativeConeHomologyZeroKPresheafPullbackIso_def, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.symm_hom, Functor.mapIso_hom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact (asIso (relativeConeHomologyZeroInteriorInr n N I S)).hom_inv_id_app_assoc (op K) _

/-- **`relativeConeHomologyZeroKPresheafPullbackIso` and the cone at a compact set of `M°`.** For a
compact `K ⊆ M°`, the component at `K` of the isomorphism, followed by the map
`H_(n+1)(M°, M° ∖ K) ⟶ H_(n+1)(M, M ∖ K)` that the inclusion `M° → M` induces, is the
identification `relativeConeHomologyZeroIsoOfDisjoint` of the cohomology in degree `0` of the
cone at `K`, a compact set that misses `N`, with `H_(n+1)(M, M ∖ K)`. -/
theorem relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap
    (hNI : N ⊆ I.boundary M) (hN : IsTameBoundarySubset n N)
    (K : Compacts (TopCat.of (I.interiorOpens M))) :
    eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback
          (TopCat.ofHom (I.interiorOpens M).subtypeVal)).obj P).obj (op K))
        (relativeConeHomologyZeroKSheaf_obj S hN).symm) ≫
      (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN).hom.app (op K) ≫
      localHomologyMap S (I.interiorOpens M).subtypeVal
        (T := Subtype.val '' (K : Set (I.interiorOpens M)))
        (Subtype.val_injective.preimage_image _).subset (n + 1) =
      (relativeConeHomologyZeroIsoOfDisjoint S n
        (disjoint_map_subtypeVal_interiorOpens hNI K)).hom := by
  have := isIso_relativeConeHomologyZeroInteriorInr (n := n) S hNI
  refine (cancel_epi ((relativeConeHomologyZeroInteriorInr n N I S).app (op K))).1 ?_
  have h := congrArg (· ≫ localHomologyMap S (I.interiorOpens M).subtypeVal
        (T := Subtype.val '' (K : Set (I.interiorOpens M)))
        (Subtype.val_injective.preimage_image _).subset (n + 1))
    (inr_comp_relativeConeHomologyZeroKPresheafPullbackIso_hom_app S hNI hN K)
  refine ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans h)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine ((whisker_eq _ (localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap S
    _ (n + 1) (op K))).trans (Category.comp_id _)).trans ?_
  rw [relativeConeHomologyZeroInteriorInr_app]
  -- `erw`: the values of the cone pulled back to `M°` are mapping cones only once
  -- `relativeConeKPresheafOf` and the pullback are unfolded
  erw [homologyMap_inr_comp_relativeConeHomologyZeroIsoOfDisjoint_hom]
  exact localChainKPresheafHomologyIso_hom_app S M (n + 1) (n + 1) _ _

/-- **`relativeConeHomologyZeroKPresheafPullbackIso` at a point of `M°`.** For a point `x` of the
interior, the component at `{x}` of the isomorphism, followed by the map
`H_(n+1)(M°, M° ∖ x) ⟶ H_(n+1)(M, M ∖ x)` that the inclusion `M° → M` induces, is the
restriction of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` from the image of `{x}` to
`{x.val}`, which is the same compact set, followed by the identification
`relativeConeHomologyZeroIsoOfDisjoint` of the cohomology in degree `0` of the cone at `{x.val}`
with `H_(n+1)(M, M ∖ x)`. -/
theorem relativeConeHomologyZeroKPresheafPullbackIso_hom_app_singleton_comp_localHomologyMap
    (hNI : N ⊆ I.boundary M) (hN : IsTameBoundarySubset n N) (x : I.interiorOpens M) :
    (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN).hom.app
        (op ({x} : Compacts (TopCat.of (I.interiorOpens M)))) ≫
      localHomologyMap S (I.interiorOpens M).subtypeVal (S := {x}) (T := {x.val})
        (Subtype.val_injective.preimage_singleton x).subset (n + 1) =
      (relativeConeHomologyZeroKSheaf S hN).obj.map
          (homOfLE (Compacts.map_singleton continuous_subtypeVal x).ge).op ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {x.val})) (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        (relativeConeHomologyZeroIsoOfDisjoint S n (disjoint_singleton_interior hNI x)).hom := by
  have hx : {x.val} ⊆ Subtype.val '' (({x} : Compacts (TopCat.of (I.interiorOpens M))) : Set _) :=
    Set.singleton_subset_iff.2 (Set.mem_image_of_mem Subtype.val (Set.mem_singleton x))
  -- term steps: the values of the pulled-back K-presheaf and those of the cone, and the local
  -- homology K-presheaf and local homology, agree only by unfolding, so `rw` does not find the
  -- composites
  refine (whisker_eq _ (localHomologyMap_comp_localHomologyRestriction S _ hx
    (Subtype.val_injective.preimage_image _).subset (n + 1))).symm.trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((eqToHom_comp_iff _ _ _).1
    (relativeConeHomologyZeroKPresheafPullbackIso_hom_app_comp_localHomologyMap S hNI hN {x}) =≫
    localHomologyRestriction S hx (n + 1))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  -- `erw`, for the same reason
  erw [← relativeConeHomologyZeroIsoOfDisjoint_hom_naturality S n
    (Compacts.map_singleton continuous_subtypeVal x).ge
    (disjoint_map_subtypeVal_interiorOpens hNI {x})]
  rw [Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj S hN)]
  simp only [Functor.comp_map, homologyFunctor_map, eqToHom_trans_assoc, Category.assoc]
  -- the remaining `eqToHom`s compose to an identity: their ends differ only by `TopCat.of M`
  -- against `M`, the space of the K-sheaf against that of the cone, which agree by definition
  exact (Category.id_comp _).symm

end Interior

section Orientation

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M}
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

section KSheaf

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

/-- The pullback to the interior `M°` of the cohomology K-sheaf of the relative cone on `M`, with
coefficients in a module `S`, is the orientation K-sheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)` of `M°`:
this is `relativeConeHomologyZeroKPresheafPullbackIso`, as an isomorphism of K-sheaves. -/
def relativeConeHomologyZeroKSheafPullbackIso
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    (TopCat.KSheaf.pullback (TopCat.ofHom (I.interiorOpens M).subtypeVal)
        Subtype.val_injective).obj
        (relativeConeHomologyZeroKSheaf S hN) ≅
      orientationKSheaf S (I.interior M) E :=
  ObjectProperty.isoMk _ (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN ≪≫
    eqToIso (by rw [orientationKSheaf_obj, hE]; rfl))

/-- The isomorphism of K-sheaves `relativeConeHomologyZeroKSheafPullbackIso` is
`relativeConeHomologyZeroKPresheafPullbackIso`, followed by the identification of the dimension
`n + 1` with that of `E`. -/
lemma relativeConeHomologyZeroKSheafPullbackIso_hom_hom
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroKSheafPullbackIso S hE hNI hN).hom.hom =
      (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN).hom ≫
        eqToHom (by rw [orientationKSheaf_obj, hE]; rfl) :=
  (rfl)

/-- **Components of a section of the cohomology sheaf of the cone, restricted to an open set.** Let
`W` be an open subset of `M`, `V` an open subset of `W` whose image in `M` lies in an open `U`, and
`L ⊆ V` a compact set. Restrict a section of `relativeConeHomologyZeroSheaf S hN` from `U` to the
image of `V`, read it as a section of the restriction of the sheaf to `W` over `V`, and take its
component on `L`, seen in `M`: the result is the component on `L` of the section over `U`. -/
lemma relativeConeHomologyZeroSheaf_map_comp_sheafRestrict_map_comp_kRestrict
    (hN : IsTameBoundarySubset n N) (W : Opens (TopCat.of M)) (V : Opens W) (U : Opens M)
    (hVU : W.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V ≤ U) (L : Compacts W)
    (hL : (L : Set W) ⊆ V) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    (relativeConeHomologyZeroSheaf S hN).obj.map (homOfLE hVU).op ≫
      (W.sheafRestrict.map (eqToHom
        ((relativeConeHomologyZeroSheaf_def S hN).trans <|
          (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheaf_def.trans <|
            congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
              (relativeConeHomologyZeroKSheaf_def S hN).symm))).hom.app (op V) ≫
      (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict
        (W.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V)
        (L.map _ continuous_subtypeVal) (Set.image_mono hL) =
    eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
      (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U (L.map _ continuous_subtypeVal)
        ((Set.image_mono hL).trans hVU) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  -- `relativeConeHomologyZeroSheaf` is the sheaf of its K-sheaf by definition: generalize it, so
  -- that the `eqToHom`s become identities
  suffices ∀ (F : TopCat.Sheaf (ModuleCat.{w} Λ) (TopCat.of M))
      (hF : F = (TopCat.sheafEquivKSheaf (ModuleCat.{w} Λ) (TopCat.of M)).inverse.obj
        (relativeConeHomologyZeroKSheaf S hN)),
      F.obj.map (homOfLE hVU).op ≫ (W.sheafRestrict.map (eqToHom hF)).hom.app (op V) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict
          (W.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) =
      eqToHom (by rw [hF]; rfl) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U (L.map _ continuous_subtypeVal)
          ((Set.image_mono hL).trans hVU) from
    this _ ((relativeConeHomologyZeroSheaf_def S hN).trans <|
      (isPure_relativeConeKPresheafOf_coeOrderHom S hN).homologyZeroSheaf_def.trans <|
        congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
          (relativeConeHomologyZeroKSheaf_def S hN).symm)
  rintro _ rfl
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom,
    NatTrans.id_app]
  exact (relativeConeHomologyZeroKSheaf S hN).obj.toPresheaf_map_kRestrict (homOfLE hVU) _ _

end KSheaf

variable (k : Type w) [Ring k]

/-- **The cohomology sheaf of the relative cone is the orientation sheaf on the interior.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a ring `k` and a model
`I` of `M` on a space of dimension `n + 1` with `N ⊆ I.boundary M`, the restrictions to the
interior `M° = I.interiorOpens M` of the sheaf `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN`
of the cohomology in degree `0` of the relative cone and of the orientation sheaf
`orientationSheaf k M I` are isomorphic. The restriction of the first is the sheaf of
the pullback of its K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), which is the
orientation K-sheaf of `M°` (`relativeConeHomologyZeroKSheafPullbackIso`), whose sheaf is the
restriction of the second (`IsOpen.sheafRestrictPushforwardIso`). -/
def relativeConeHomologyZeroSheafRestrictIso
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≅
      (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M I) :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
      (eqToIso ((relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN).trans <|
        (TopCat.KPresheaf.IsPure.homologyZeroSheaf_def
          (isPure_relativeConeKPresheafOf_coeOrderHom (ModuleCat.of k k) hN)).trans <|
          congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
            (relativeConeHomologyZeroKSheaf_def (ModuleCat.of k k) hN).symm)) ≪≫
    orientationSheafInteriorRestrictIsoOf k M I
      (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN)
      (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN)

/-- The isomorphism `relativeConeHomologyZeroSheafRestrictIso` unfolds the cohomology sheaf of the
relative cone and applies `orientationSheafInteriorRestrictIsoOf` to the K-sheaf isomorphism
`relativeConeHomologyZeroKSheafPullbackIso`. -/
lemma relativeConeHomologyZeroSheafRestrictIso_def
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafRestrictIso k hE hNI hN =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
          (eqToIso ((relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN).trans <|
            (TopCat.KPresheaf.IsPure.homologyZeroSheaf_def
              (isPure_relativeConeKPresheafOf_coeOrderHom (ModuleCat.of k k) hN)).trans <|
              congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
                (relativeConeHomologyZeroKSheaf_def (ModuleCat.of k k) hN).symm)) ≪≫
        orientationSheafInteriorRestrictIsoOf k M I
          (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN)
          (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN) :=
  (rfl)

/-- On sections over an open `V` of the interior `M°`: send a section of the restriction of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `V` by
`relativeConeHomologyZeroSheafRestrictIso`, read the result, through
`orientationSheaf_def` and `IsOpen.sheafRestrictPushforwardIso`, as a section of the sheaf of the
orientation K-sheaf of `M°`, and take its component on a compact `L ⊆ V`. The result is the
component of the given section, read as a section of the sheaf of
`relativeConeHomologyZeroKSheaf`, on `L` seen as a compact subset of `M`, followed by the K-sheaf
isomorphism `relativeConeHomologyZeroKSheafPullbackIso` at `L`. -/
theorem relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N)
    (V : Opens (I.interiorOpens M : Opens (TopCat.of M)))
    (L : Compacts (I.interiorOpens M : Opens (TopCat.of M)))
    (hL : (L : Set (I.interiorOpens M)) ⊆ V) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    haveI := ChartedSpace.locallyCompactSpace (E)
      (I.interior M)
    let U : Opens (TopCat.of M) := I.interiorOpens M
    (relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom.hom.app (op V) ≫
        (U.sheafRestrict.map
          (eqToHom (orientationSheaf_def k M I))).hom.app (op V) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
            (TopCat.of (I.interior M))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior M)
              (E)))).hom.hom.app (op V) ≫
        (orientationKSheaf (ModuleCat.of k k) (I.interior M)
          (E)).obj.kRestrict V L hL =
      (U.sheafRestrict.map
          (eqToHom ((relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN).trans <|
            (TopCat.KPresheaf.IsPure.homologyZeroSheaf_def
              (isPure_relativeConeKPresheafOf_coeOrderHom (ModuleCat.of k k) hN)).trans <|
              congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
                (relativeConeHomologyZeroKSheaf_def (ModuleCat.of k k) hN).symm))).hom.app (op V) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict
          (U.isOpenEmbedding_ofHom_val.isOpenMap.functor.obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫
        (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN).hom.hom.app
          (op L) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  intro U
  rw [relativeConeHomologyZeroSheafRestrictIso_def]
  -- `erw`: the isomorphism is stated on `I.interiorOpens M`, and its factor
  -- `orientationSheafInteriorRestrictIsoOf` on `⟨I.interior M, _⟩`, which agree only by unfolding
  erw [Iso.trans_hom]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    Functor.mapIso_hom, eqToIso.hom]
  exact whisker_eq _ (orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict k M I
    _ _ V L hL)

/-! ### The comparison map with the orientation sheaf on `M` -/

/-- **The comparison map from the cohomology sheaf of the relative cone to the orientation
sheaf.** For a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a
ring `k` and a model `I` of `M` on a space of dimension `n + 1` with `N ⊆ I.boundary M`, the
morphism of sheaves on `M` from `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN`
to `orientationSheaf k M I` that corresponds, under the adjunction between
restriction to the interior `M°` and pushforward along `M° → M`
(`IsOpen.sheafRestrictPushforwardAdjunction`), to the isomorphism
`relativeConeHomologyZeroSheafRestrictIso` of their restrictions to `M°`, the orientation sheaf
being the pushforward from `M°` of its restriction there. It is the unit
`𝒢 ⟶ ι_* (𝒢|_M°)` of the adjunction followed by the pushforward of that isomorphism. -/
def relativeConeHomologyZeroSheafToOrientationSheaf
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN ⟶ orientationSheaf k M I :=
  haveI := ChartedSpace.locallyCompactSpace (E)
    (I.interior M)
  let U : Opens (TopCat.of M) := I.interiorOpens M
  ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardAdjunction (X := TopCat.of M)
      _).homEquiv _ _
      (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I))) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso
          (X := TopCat.of M) _).hom) ≫
    eqToHom (orientationSheaf_def k M I).symm

/-- The morphism `relativeConeHomologyZeroSheafToOrientationSheaf` is the adjoint transpose of
`relativeConeHomologyZeroSheafRestrictIso`, read through `orientationSheaf_def`. -/
lemma relativeConeHomologyZeroSheafToOrientationSheaf_def
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN =
      haveI := ChartedSpace.locallyCompactSpace (E)
        (I.interior M)
      let U : Opens (TopCat.of M) := I.interiorOpens M
      ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardAdjunction
          (X := TopCat.of M) _).homEquiv _ _
          (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
            U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I))) ≫
            ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso
              (X := TopCat.of M) _).hom) ≫
        eqToHom (orientationSheaf_def k M I).symm :=
  (rfl)

/-- **The comparison map restricts to the isomorphism on the interior.** The restriction to the
interior `M°` of `relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN` is
`relativeConeHomologyZeroSheafRestrictIso`. -/
theorem sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN) =
      (relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom := by
  have := ChartedSpace.locallyCompactSpace (E)
    (I.interior M)
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_def, Functor.map_comp]
  -- `erw`: the lemma is stated for the restriction to the open `⟨I.interior M, _⟩`, the goal
  -- for the restriction to `I.interiorOpens M`, which agree only by unfolding `interiorOpens`
  erw [IsOpen.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom]
  -- term steps, for the same reason: `rw` does not see the composite as type-correct
  exact (Category.assoc _ _ _).trans ((whisker_eq _
    ((I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
      (eqToIso (orientationSheaf_def k M I))).hom_inv_id).trans (Category.comp_id _))

/-- **The comparison map on components over compact subsets of the interior.** Let `U` be an open
subset of `M` and `L` a compact subset of `M°` that lies in `U`. Send a section of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `U` by the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`, read the result as a section of the sheaf of the
orientation K-sheaf of `M°` over `U ∩ M°` (`orientationSheaf_def`), and take
its component on `L`. The result is the component of the given section on `L`, seen as a compact
subset of `M`, followed by the K-sheaf isomorphism `relativeConeHomologyZeroKSheafPullbackIso` at
`L`. -/
theorem relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_kRestrict
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) (U : Opens M)
    (L : Compacts (I.interiorOpens M : Opens (TopCat.of M))) (hL : ∀ y ∈ L, (y : M) ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN).hom.app (op U) ≫
        eqToHom (congrArg (fun F ↦ F.presheaf.obj (op U)) (orientationSheaf_def k M I)) ≫
        (orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj U) L hL =
      eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U
          (L.map _ continuous_subtypeVal) (Set.image_subset_iff.2 hL) ≫
        (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN).hom.hom.app
          (op L) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  let V : Opens (I.interiorOpens M : Opens (TopCat.of M)) :=
    (Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj U
  have hVU : (Opens.isOpenEmbedding_ofHom_val (X := TopCat.of M)
      (I.interiorOpens M)).isOpenMap.functor.obj V ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [Adjunction.homEquiv_unit]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [IsOpen.sheafRestrictPushforwardAdjunction_unit_app_hom_app, TopCat.Sheaf.pushforward_map,
    TopCat.Presheaf.pushforward_map_app']
  -- `erw`: the goal mentions sections over opens of `TopCat.of M°` and of
  -- `TopCat.of (interiorOpens M)`, which agree only by unfolding `interiorOpens`, so `rw` cannot
  -- abstract its subterms
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  have hX : (eqToHom (orientationSheaf_def k M I).symm).hom.app (op U) ≫
      eqToHom (congrArg (fun F ↦ F.presheaf.obj (op U)) (orientationSheaf_def k M I)) ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL =
      (orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL := by
    rw [ObjectProperty.eqToHom_hom, eqToHom_app]
    -- the composite `eqToHom` relates the sections of the pushforward of the sheaf of the
    -- orientation K-sheaf of `M°` over `U` with those of its presheaf over `V`, which agree by
    -- definition; `exact` and not `rw [eqToHom_trans_assoc]`, since `V` is an open of
    -- `TopCat.of (interiorOpens M)`, the composite is type-correct only up to unfolding
    -- `interiorOpens`
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  have h1 := relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict k hE hNI hN V L hL
  rw [← hX] at h1
  -- `h1` meets the goal and the next lemma only up to the association of composites and to
  -- `V = (Opens.map _).obj (unop (op U))`, which the two `rfl` goals check: `simp` and `rw`
  -- cannot reassociate them, for the reason above
  refine Eq.trans ?_ ((whisker_eq ((relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN).obj.map
    (homOfLE hVU).op) h1).trans (Eq.trans ?_
    ((relativeConeHomologyZeroSheaf_map_comp_sheafRestrict_map_comp_kRestrict
      (ModuleCat.of k k) hN _ V U hVU L hL =≫ _).trans (Category.assoc _ _ _))))
  · rfl
  · rfl

/-- **The comparison map at a point of the interior.** Let `x` be a point of the interior `M°` and
`s` a section of `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over an open `U ∋ x`. The
germ at `x` of the image of `s` under the comparison map
`relativeConeHomologyZeroSheafToOrientationSheaf`, read in `H_(n+1)(M, M ∖ x)` through
`orientationSheafStalkIsoOfMemInterior` (the stalk iso to `H_(n+1)(M°, M° ∖ x)` followed by the
map that the inclusion `M° → M` induces), is the germ of `s` at `x`, read in the cohomology in
degree `0` of the cone at `{x}` (`relativeConeHomologyZeroSheafStalkIso`), which is
`H_(n+1)(M, M ∖ x)` since `{x}` misses `N` (`relativeConeHomologyZeroIsoOfDisjoint`). -/
theorem relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_comp_germ
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) (U : Opens M) (x : I.interior M) (hx : x.val ∈ U) :
    (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN).hom.app (op U) ≫
        (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) hE) =
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN).presheaf.germ U x.val hx ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k) hN x.val).hom ≫
        (relativeConeHomologyZeroIsoOfDisjoint (ModuleCat.of k k) n
          (disjoint_singleton_interior hNI x)).hom := by
  -- move the degree cast before the map of local homology that the inclusion `M° → M` induces
  refine (whisker_eq _ (whisker_eq _
    (orientationSheafStalkIsoOfMemInterior_hom_comp_eqToHom k M I x hE))).trans ?_
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  have hL : ∀ y ∈ ({x} : Compacts (I.interiorOpens M : Opens (TopCat.of M))), (y : M) ∈ U := by
    rintro _ rfl
    exact hx
  rw [germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    germ_orientationSheafInteriorStalkIso_hom_assoc]
  -- the composites differ only in their association, which the `rfl` goal checks
  refine Eq.trans ?_ ((relativeConeHomologyZeroSheafToOrientationSheaf_hom_app_kRestrict k hE hNI hN
    U {x} hL =≫ (eqToHom (congrArg (fun P ↦ P.obj (op ({x} : Compacts (TopCat.of (I.interior M)))))
      (orientationKSheaf_obj (ModuleCat.of k k) (I.interior M) E)) ≫ eqToHom (by rw [hE]; rfl) ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _) (S := {x})
        (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset (n + 1))).trans ?_)
  · rfl
  rw [relativeConeHomologyZeroKSheafPullbackIso_hom_hom, NatTrans.comp_app, eqToHom_app,
    ← (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict_map_assoc U
      (homOfLE (Compacts.map_singleton continuous_subtypeVal (x : I.interiorOpens M)).ge).op
      (Set.image_subset_iff.2 hL)]
  -- term steps, for the reason above
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _
    (Eq.trans ?_
      (relativeConeHomologyZeroKPresheafPullbackIso_hom_app_singleton_comp_localHomologyMap
        (ModuleCat.of k k) hNI hN x)))))
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((eqToHom_trans_assoc _ _ _).trans
    ((eqToHom_trans_assoc _ _ _).trans ?_)))
  -- the composite `eqToHom` identifies the value at `{x}` of the local homology K-presheaf of
  -- `M°` with `H_(n+1)(M°, M° ∖ x)`, which agree by definition
  exact Category.id_comp _

/-! ### The comparison map over `M° ∪ int N` -/

/-- **The comparison map over an open set containing `M°` is the adjoint transpose of the
isomorphism on `M°`.** For an open `V ⊆ M` that contains `M°`, let `κ : M° → V` be the inclusion.
The restriction to `V` of `relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN`, followed by
the
identification `orientationSheafRestrictIsoPushforward` of the restriction of the orientation
sheaf to `V` with the pushforward along `κ` of its restriction to `M°`, is the restriction to `V`
of the unit of `IsOpen.sheafRestrictPushforwardAdjunction` at the cohomology sheaf,
read as a morphism to the pushforward along `κ` of the restriction of that sheaf to `M°`
(`IsOpen.sheafRestrictPushforwardIsoPushforwardInclusion`), followed by the
pushforward along `κ` of `relativeConeHomologyZeroSheafRestrictIso`. For `V = M° ∪ int N` it
describes the comparison map over `M° ∪ int N` by the unit along `κ`. -/
theorem sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) (V : Opens (TopCat.of M))
    (hV : I.interior M ⊆ V) :
    V.sheafRestrict.map (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN) ≫
        (orientationSheafRestrictIsoPushforward k M I V hV).hom =
      V.sheafRestrict.map
          (((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardAdjunction
            (X := TopCat.of M) _).unit.app
              (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN)) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIsoPushforwardInclusion
          hV _).hom ≫
        (TopCat.Sheaf.pushforward _
          (TopCat.ofHom (ContinuousMap.inclusion hV) :
            TopCat.of (I.interior M) ⟶ TopCat.of V)).map
          (relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom := by
  have := ChartedSpace.locallyCompactSpace (E)
    (I.interior M)
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_def,
    orientationSheafRestrictIsoPushforward_def, Functor.map_comp]
  have hB := orientationSheaf_def k M I
  -- the lemma is applied to explicit arguments: `rw` with it alone does not unify sheaves on
  -- `TopCat.of (interiorOpens M)` with those on `TopCat.of (interior M)`, which agree only by
  -- unfolding `interiorOpens`
  have key :=
    IsOpen.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
      (A := ModuleCat.{w} k) (I.isOpen_interior_of_finiteDimensional M) hV
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) _
      (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
        (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map (eqToHom hB)) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
          _).hom)
  -- term steps, for the same reason: `rw` and `simp` do not see the composites as type-correct.
  -- First the two restrictions of `eqToHom` of `orientationSheaf_def` cancel, then `key` applies
  refine (Category.assoc _ _ _).trans ((whisker_eq _
    (Iso.inv_hom_id_assoc (V.sheafRestrict.mapIso (eqToIso hB)) _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((key =≫ _).trans ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Functor.map_comp _ _ _).symm.trans
      (congrArg (CategoryTheory.Functor.map _) ?_)))))
  -- the identification of the restriction of the orientation sheaf to `M°` with the sheaf of the
  -- orientation K-sheaf of `M°` cancels against its inverse
  refine (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg _ ?_).trans (Category.comp_id _))))
  exact ((I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso (eqToIso hB)).hom_inv_id

end Orientation

end SymplecticGeometry

end
