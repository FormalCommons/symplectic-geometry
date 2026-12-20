/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import Mathlib.Analysis.InnerProductSpace.PiL2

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
inclusion `C_(n + 1 - •)(M, M ∖ K) ⟶ cone` of the target into the mapping cone (Tau Ceti's
`CategoryTheory.NatTrans.mappingConeInrShortComplex`) is then an isomorphism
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
  (`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`): the unit of the adjunction
  followed by the pushforward of the isomorphism. Its restriction to `M°` is that isomorphism
  (`SymplecticGeometry.sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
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
    (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(I.interiorOpens M, M)))).obj
        (localChainKPresheaf S (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(I.interiorOpens M, M)))).obj
        (relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) :=
  Functor.whiskerRight (Functor.whiskerLeft
    (Compacts.map_mono (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(I.interiorOpens M, M))) continuous_subtypeVal).functor.op
    (NatTrans.mappingConeInrShortComplex
    (relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1))).f)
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
    (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(I.interiorOpens M, M)))).obj (relativeConeHomologyZeroKSheaf S hN).obj ≅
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
          (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(I.interiorOpens M, M)))).obj P).obj (op K))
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
          (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(I.interiorOpens M, M)))).obj P).obj (op K))
        (relativeConeHomologyZeroKSheaf_obj S hN).symm) ≫
      (relativeConeHomologyZeroKPresheafPullbackIso S hNI hN).hom.app (op K) ≫
      localHomologyMap S ⟨Subtype.val, continuous_subtypeVal⟩
        (T := Subtype.val '' (K : Set (I.interiorOpens M)))
        (Subtype.val_injective.preimage_image _).subset (n + 1) =
      (relativeConeHomologyZeroIsoOfDisjoint S n
        (disjoint_map_subtypeVal_interiorOpens hNI K)).hom := by
  have := isIso_relativeConeHomologyZeroInteriorInr (n := n) S hNI
  refine (cancel_epi ((relativeConeHomologyZeroInteriorInr n N I S).app (op K))).1 ?_
  have h := congrArg (· ≫ localHomologyMap S ⟨Subtype.val, continuous_subtypeVal⟩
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
    (TopCat.KSheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(I.interiorOpens M, M))) Subtype.val_injective).obj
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
restriction of the second (`TopologicalSpace.Opens.sheafRestrictPushforwardIso`). -/
def relativeConeHomologyZeroSheafRestrictIso
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≅
      (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M I) :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
      (eqToIso (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN)) ≪≫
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
          (eqToIso (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN)) ≪≫
        orientationSheafInteriorRestrictIsoOf k M I
          (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN)
          (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN) :=
  (rfl)

/-- On sections over an open `V` of the interior `M°`: send a section of the restriction of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `V` by
`relativeConeHomologyZeroSheafRestrictIso`, read the result, through `orientationSheaf_def` and
`TopologicalSpace.Opens.sheafRestrictPushforwardIso`, as a section of the sheaf of the orientation
K-sheaf of `M°`, and take its component on a compact `L ⊆ V`. The result is the component of the
given section, read through `relativeConeHomologyZeroSheaf_def`, on `L` seen as a compact subset
of `M`, followed by the K-sheaf isomorphism
`relativeConeHomologyZeroKSheafPullbackIso` at `L`. -/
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
        (U.sheafRestrictPushforwardIso
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
            (TopCat.of (I.interior M))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) (I.interior M)
              (E)))).hom.hom.app (op V) ≫
        (orientationKSheaf (ModuleCat.of k k) (I.interior M)
          (E)).obj.kRestrict V L hL =
      (U.sheafRestrict.map
          (eqToHom (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN))).hom.app (op V) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict
          ((IsOpenMap.functor (f := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C(I.interiorOpens M, M)))
            U.isOpenEmbedding'.isOpenMap).obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫
        (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hE hNI hN).hom.hom.app
          (op L) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  intro U
  rw [relativeConeHomologyZeroSheafRestrictIso_def, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc, Functor.mapIso_hom,
    eqToIso.hom]
  exact whisker_eq _ (orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict k M I
    _ _ V L hL)

/-! ### The comparison map with the orientation sheaf on `M` -/

/-- **The comparison map from the cohomology sheaf of the relative cone to the orientation
sheaf.** For a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, a
ring `k` and a model `I` of `M` on a space of dimension `n + 1` with `N ⊆ I.boundary M`, the
morphism of sheaves on `M` from `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN`
to `orientationSheaf k M I` that corresponds, under the adjunction between
restriction to the interior `M°` and pushforward along `M° → M`
(`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`), to the isomorphism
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
  (U.sheafRestrictPushforwardAdjunction _).homEquiv _ _
      (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I))) ≫
        (U.sheafRestrictPushforwardIso _).hom) ≫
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
      (U.sheafRestrictPushforwardAdjunction _).homEquiv _ _
          (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
            U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I))) ≫
            (U.sheafRestrictPushforwardIso _).hom) ≫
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
  -- `erw`: the lemma is stated for sheaves on `TopCat.of U`, the orientation sheaf is pushed
  -- forward from sheaves on `TopCat.of (interior M)`, which agree only by unfolding
  -- `interiorOpens`
  erw [Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom]
  rw [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-! ### The comparison map over `M° ∪ int N` -/

/-- **The comparison map over an open set containing `M°` is the adjoint transpose of the
isomorphism on `M°`.** For an open `V ⊆ M` that contains `M°`, let `κ : M° → V` be the inclusion.
The restriction to `V` of `relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN`, followed by
the
identification `orientationSheafRestrictIsoPushforward` of the restriction of the orientation
sheaf to `V` with the pushforward along `κ` of its restriction to `M°`, is the restriction to `V`
of the unit of `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` at the cohomology sheaf,
read as a morphism to the pushforward along `κ` of the restriction of that sheaf to `M°`
(`TopologicalSpace.Opens.sheafRestrictPushforwardIsoPushforwardInclusion`), followed by the
pushforward along `κ` of `relativeConeHomologyZeroSheafRestrictIso`. For `V = M° ∪ int N` it
describes the comparison map over `M° ∪ int N` by the unit along `κ`. -/
theorem sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso
    (hE : Module.finrank ℝ E = n + 1) (hNI : N ⊆ I.boundary M)
    (hN : IsTameBoundarySubset n N) (V : Opens (TopCat.of M))
    (hV : I.interiorOpens M ≤ V) :
    V.sheafRestrict.map (relativeConeHomologyZeroSheafToOrientationSheaf k hE hNI hN) ≫
        (orientationSheafRestrictIsoPushforward k M I V hV).hom =
      V.sheafRestrict.map ((Opens.sheafRestrictPushforwardAdjunction (X := TopCat.of M)
          (I.interiorOpens M) _).unit.app
            (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN)) ≫
        (Opens.sheafRestrictPushforwardIsoPushforwardInclusion hV _).hom ≫
        (TopCat.Sheaf.pushforward _
          (TopCat.ofHom ⟨Set.inclusion hV, continuous_inclusion hV⟩ :
            TopCat.of (I.interiorOpens M) ⟶ TopCat.of V)).map
          (relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom := by
  have := ChartedSpace.locallyCompactSpace (E)
    (I.interior M)
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_def,
    orientationSheafRestrictIsoPushforward_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp,
    Category.assoc]
  rw [← Functor.map_comp_assoc V.sheafRestrict (eqToHom _), eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  -- the lemma is applied to explicit arguments: `rw` with it alone does not unify sheaves on
  -- `TopCat.of (interiorOpens M)` with those on `TopCat.of (interior M)`, which agree only by
  -- unfolding `interiorOpens`
  have key :=
    Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIsoPushforwardInclusion_hom
      (A := ModuleCat.{w} k) hV (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) _
      (((relativeConeHomologyZeroSheafRestrictIso k hE hNI hN).hom ≫
        (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
          (eqToHom (orientationSheaf_def k M I))) ≫
        (Opens.sheafRestrictPushforwardIso (X := TopCat.of M) (I.interiorOpens M) _).hom)
  rw [← Category.assoc, key, Category.assoc, Category.assoc]
  refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
    ((Functor.map_comp _ _ _).symm.trans (congrArg (CategoryTheory.Functor.map _) ?_)))
  -- term steps: the isomorphisms are stated for sheaves on `TopCat.of (interior M)`, the goal for
  -- sheaves on `TopCat.of (interiorOpens M)`, which agree only by unfolding `interiorOpens`, so
  -- `rw` and `simp` do not find them
  refine (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg _ ?_).trans (Category.comp_id _))))
  exact ((I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
    (eqToIso (orientationSheaf_def k M I))).hom_inv_id

end Orientation

end SymplecticGeometry

end
