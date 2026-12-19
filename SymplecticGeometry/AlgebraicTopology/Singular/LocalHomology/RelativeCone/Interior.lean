/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cohomology sheaf of the relative cone on the interior of a manifold

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`k` a ring. The sheaf `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` on `M` is the sheaf of
the K-sheaf `K ↦ H⁰(cone(C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)))`. This file
identifies its restriction to the interior `M°` of `M` with the restriction of the orientation
sheaf `orientationSheaf k M (𝓡∂ (n + 1))`.

A compact set `K ⊆ M°` does not meet `N`, which lies in the boundary, so the relative chains
`C(N, N ∖ K) = C(N, N)` vanish (`SymplecticGeometry.relativeConeSupportOf_eq_empty`). The
inclusion `C_(n + 1 - •)(M, M ∖ K) ⟶ cone` of the target into the mapping cone (Tau Ceti's
`CategoryTheory.NatTrans.mappingConeInrShortComplex`) is then an isomorphism
(`CochainComplex.mappingCone.isIso_inr_of_isZero`), and the cohomology in degree `0` of the
relative chains is `H_(n+1)(M, M ∖ K)` (`TauCeti.localChainKPresheafHomologyIso`). Excision
along `M° → M` (`TauCeti.localHomologyKPresheafPullbackIso`) identifies this with
`H_(n+1)(M°, M° ∖ K)`. So:

* `SymplecticGeometry.relativeConeHomologyZeroKPresheafPullbackIso`: the pullback to `M°` of the
  K-sheaf `relativeConeHomologyZeroKSheaf S hN`, for coefficients in any module `S`, is the local
  homology K-presheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)`. The lemma
  `SymplecticGeometry.inr_comp_relativeConeHomologyZeroKPresheafPullbackIso_hom_app`
  computes it along a compact `K ⊆ M°`: after the inclusion into the cone
  (`SymplecticGeometry.relativeConeHomologyZeroInteriorInr`), it is the identification of the
  cohomology in degree `0` of `C_(n + 1 - •)(M, M ∖ K)` with `H_(n+1)(M, M ∖ K)`, followed by
  excision.
* `SymplecticGeometry.relativeConeHomologyZeroKSheafPullbackIso`: the same, for coefficients in
  any module `S`, as an isomorphism of K-sheaves with the orientation K-sheaf
  `TauCeti.orientationKSheaf S` of `M°`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`: the restrictions to `M°` of
  `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` and of `orientationSheaf k M (𝓡∂ (n + 1))`
  are isomorphic. The lemma
  `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict` computes it on
  sections: the component on a compact `L` of the image of a section over an open `V ⊇ L` of `M°`
  is the component of the section on `L` followed by the K-sheaf isomorphism at `L`.

Since the orientation sheaf is the pushforward from `M°` of its restriction there, the last
isomorphism extends to a morphism on all of `M`:

* `SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf`: the morphism from
  `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` to `orientationSheaf k M (𝓡∂ (n + 1))`
  that corresponds to `relativeConeHomologyZeroSheafRestrictIso` under the adjunction between
  restriction to `M°` and pushforward along `M° → M`
  (`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`): the unit of the adjunction
  followed by the pushforward of the isomorphism. Its restriction to `M°` is that isomorphism
  (`SymplecticGeometry.sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf`), so it
  is an isomorphism on the stalks at the points of `M°`
  (`SymplecticGeometry.isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf`).
* Over the open set `W = (𝓡∂ (n + 1)).interiorUnionInteriorOpens M N` of the points of `M°` and
  of `int N`, the image in `M` of the interior of `N` in `∂M`: outside `W` the stalks of the
  cohomology sheaf vanish (`SymplecticGeometry.isZero_stalk_relativeConeHomologyZeroSheaf`), and
  on `W` the comparison map is the restriction of the one above. Read through the identification
  `SymplecticGeometry.orientationSheafRestrictIsoPushforward` of the restriction of the
  orientation sheaf to `W` with its pushforward from `M°`, this restriction is the unit along
  `M° → W` followed by the pushforward of `relativeConeHomologyZeroSheafRestrictIso`
  (`sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso`, for any
  open set containing `M°`). Restricting it further to `M°` gives back that isomorphism
  (`restrictAlongInclusion_map_relativeConeHomologyZeroSheafToOrientationSheaf`).

For `N = ∅` the sheaf is the orientation sheaf of `M` relative to its boundary, and the
construction follows that of `SymplecticGeometry.orientationRelBoundarySheafRestrictIso`.

`orientationSheaf` asks that `M`, the coefficients and the model space lie in one universe, and
`EuclideanSpace ℝ (Fin (n + 1))` lies in `Type`; so the last two isomorphisms are stated for
`M : Type`.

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

section SupportMap

variable {M : Type w} {N : Set M} {Y : TopCat.{w}}

/-- The subset `N ∩ Z K` of `N` is empty when `N` does not meet `Z K`. -/
lemma relativeConeSupportOf_eq_empty {Z : Compacts Y →o Set M} {K : Compacts Y}
    (h : Disjoint N (Z K)) : relativeConeSupportOf N Z K = ∅ := by
  rw [relativeConeSupportOf_apply]
  exact eq_empty_of_forall_notMem fun x hx ↦ h.notMem_of_mem_left x.property hx

end SupportMap

section Interior

variable {n : ℕ} {M : Type w} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M}

/-- A compact subset of the interior of `M`, seen in `M`, does not meet a subset `N` of the
boundary. -/
lemma disjoint_map_subtypeVal_interiorOpens (hN : N ⊆ (𝓡∂ (n + 1)).boundary M)
    (K : Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M))) :
    Disjoint N (Compacts.coeOrderHom (TopCat.of M) (K.map Subtype.val continuous_subtypeVal)) := by
  rw [Compacts.coeOrderHom_apply, Compacts.coe_map]
  refine (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1)) (M := M)).symm.mono
    hN ?_
  rintro _ ⟨x, -, rfl⟩
  exact x.property

variable {Λ : Type w} [Ring Λ] (S : ModuleCat.{w} Λ)

variable (n N) in
/-- The inclusion of `C_(n + 1 - •)(M, M ∖ K)` into the relative cone on `M`, on cohomology in
degree `0`, along the compact subsets `K` of the interior `M°`. -/
def relativeConeHomologyZeroInteriorInr :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((𝓡∂ (n + 1)).interiorOpens M, M)))).obj
        (localChainKPresheaf S (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) ⟶
      (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((𝓡∂ (n + 1)).interiorOpens M, M)))).obj
        (relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1) ⋙
          homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0) :=
  Functor.whiskerRight (Functor.whiskerLeft
    (Compacts.map_mono (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C((𝓡∂ (n + 1)).interiorOpens M, M))) continuous_subtypeVal).functor.op
    (NatTrans.mappingConeInrShortComplex
    (relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1))).f)
    (homologyFunctor (ModuleCat.{w} Λ) (ComplexShape.up ℤ) 0)

/-- At a compact `K ⊆ M°`, `relativeConeHomologyZeroInteriorInr` is the map on cohomology in
degree `0` of the inclusion `mappingCone.inr` of the target into the mapping cone at `K`. -/
lemma relativeConeHomologyZeroInteriorInr_app
    (K : (Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M)))ᵒᵖ) :
    (relativeConeHomologyZeroInteriorInr n N S).app K =
      homologyMap (CochainComplex.mappingCone.inr
        ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
          (op (K.unop.map Subtype.val continuous_subtypeVal)))) 0 :=
  (rfl)

/-- Along a compact subset of the interior of `M`, the relative chains of a subset `N` of the
boundary vanish. -/
lemma isZero_localChainKPresheaf_obj_map_subtypeVal
    (hN : N ⊆ (𝓡∂ (n + 1)).boundary M)
    (K : Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M))) :
    IsZero ((localChainKPresheaf S (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)))
      (n + 1)).obj (op (K.map Subtype.val continuous_subtypeVal))) := by
  rw [localChainKPresheaf_obj, unop_op,
    relativeConeSupportOf_eq_empty (disjoint_map_subtypeVal_interiorOpens hN K)]
  exact ((ComplexShape.embeddingUpIntLE _).extendFunctor _).map_isZero
    (isZero_localChainComplex_empty S)

/-- On the interior of `M`, the inclusion of the relative chains of `M` into the relative cone
is an isomorphism on cohomology in degree `0`. -/
theorem isIso_relativeConeHomologyZeroInteriorInr (hN : N ⊆ (𝓡∂ (n + 1)).boundary M) :
    IsIso (relativeConeHomologyZeroInteriorInr n N S) := by
  have : ∀ K, IsIso ((relativeConeHomologyZeroInteriorInr n N S).app K) := fun K ↦ by
    rw [relativeConeHomologyZeroInteriorInr_app]
    have := CochainComplex.mappingCone.isIso_inr_of_isZero
      ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
        (op (K.unop.map Subtype.val continuous_subtypeVal)))
      (isZero_localChainKPresheaf_obj_map_subtypeVal S hN K.unop)
    exact Functor.map_isIso (homologyFunctor _ _ 0) _
  exact NatIso.isIso_of_isIso_app _

variable [T2Space M]

/-- **The cohomology K-sheaf of the relative cone on the interior.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and coefficients in a module
`S`, the pullback to the interior `M°` of the K-sheaf `relativeConeHomologyZeroKSheaf S hN` is
the local homology K-presheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)` of `M°`. On a compact `K ⊆ M°`, the
relative chains of `N` along `K` vanish, so the cohomology in degree `0` of the cone is that of
`C_(n + 1 - •)(M, M ∖ K)`, which is `H_(n+1)(M, M ∖ K)`, and excision along `M° → M` identifies
it with `H_(n+1)(M°, M° ∖ K)`. -/
def relativeConeHomologyZeroKPresheafPullbackIso (hN : IsTameBoundarySubset n N) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((𝓡∂ (n + 1)).interiorOpens M, M)))).obj (relativeConeHomologyZeroKSheaf S hN).obj ≅
      localHomologyKPresheaf S ((𝓡∂ (n + 1)).interiorOpens M) (n + 1) :=
  haveI := isIso_relativeConeHomologyZeroInteriorInr S hN.subset_boundary
  eqToIso (congrArg (TopCat.KPresheaf.pullback _).obj (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
    (asIso (relativeConeHomologyZeroInteriorInr n N S)).symm ≪≫
    (TopCat.KPresheaf.pullback _).mapIso
      (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)) ≪≫
    localHomologyKPresheafPullbackIso S
      ((𝓡∂ (n + 1)).interiorOpens M : Opens M).isOpenEmbedding' (n + 1)

lemma relativeConeHomologyZeroKPresheafPullbackIso_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroKPresheafPullbackIso S hN =
      haveI := isIso_relativeConeHomologyZeroInteriorInr S hN.subset_boundary
      eqToIso (congrArg (TopCat.KPresheaf.pullback _).obj
          (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
        (asIso (relativeConeHomologyZeroInteriorInr n N S)).symm ≪≫
        (TopCat.KPresheaf.pullback _).mapIso
          (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)) ≪≫
        localHomologyKPresheafPullbackIso S
          ((𝓡∂ (n + 1)).interiorOpens M : Opens M).isOpenEmbedding' (n + 1) :=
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
    (hN : IsTameBoundarySubset n N) (K : Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M))) :
    (relativeConeHomologyZeroInteriorInr n N S).app (op K) ≫
      eqToHom (congrArg (fun P ↦ ((TopCat.KPresheaf.pullback
          (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C((𝓡∂ (n + 1)).interiorOpens M, M)))).obj P).obj (op K))
        (relativeConeHomologyZeroKSheaf_obj S hN).symm) ≫
      (relativeConeHomologyZeroKPresheafPullbackIso S hN).hom.app (op K) =
      ((TopCat.KPresheaf.pullback _).map
          (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)).hom).app
          (op K) ≫
        (localHomologyKPresheafPullbackIso S
          ((𝓡∂ (n + 1)).interiorOpens M : Opens M).isOpenEmbedding' (n + 1)).hom.app (op K) := by
  have := isIso_relativeConeHomologyZeroInteriorInr S hN.subset_boundary
  simp only [relativeConeHomologyZeroKPresheafPullbackIso_def, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.symm_hom, Functor.mapIso_hom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact (asIso (relativeConeHomologyZeroInteriorInr n N S)).hom_inv_id_app_assoc (op K) _

end Interior

section Orientation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M}

section KSheaf

variable {Λ : Type} [Ring Λ] (S : ModuleCat.{0} Λ)

/-- The pullback to the interior `M°` of the cohomology K-sheaf of the relative cone on `M`, with
coefficients in a module `S`, is the orientation K-sheaf `K ↦ H_(n+1)(M°, M° ∖ K; S)` of `M°`:
this is `relativeConeHomologyZeroKPresheafPullbackIso`, as an isomorphism of K-sheaves. -/
def relativeConeHomologyZeroKSheafPullbackIso (hN : IsTameBoundarySubset n N) :
    (TopCat.KSheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((𝓡∂ (n + 1)).interiorOpens M, M))) Subtype.val_injective).obj
        (relativeConeHomologyZeroKSheaf S hN) ≅
      orientationKSheaf S ((𝓡∂ (n + 1)).interior M) (EuclideanSpace ℝ (Fin (n + 1))) :=
  ObjectProperty.isoMk _ (relativeConeHomologyZeroKPresheafPullbackIso S hN ≪≫
    eqToIso (by rw [orientationKSheaf_obj, finrank_euclideanSpace_fin]; rfl))

/-- The isomorphism of K-sheaves `relativeConeHomologyZeroKSheafPullbackIso` is
`relativeConeHomologyZeroKPresheafPullbackIso`, followed by the identification of the dimension
`n + 1` with that of `EuclideanSpace ℝ (Fin (n + 1))`. -/
lemma relativeConeHomologyZeroKSheafPullbackIso_hom_hom (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroKSheafPullbackIso S hN).hom.hom =
      (relativeConeHomologyZeroKPresheafPullbackIso S hN).hom ≫
        eqToHom (by rw [orientationKSheaf_obj, finrank_euclideanSpace_fin]; rfl) :=
  (rfl)

end KSheaf

variable (k : Type) [Ring k]

/-- **The cohomology sheaf of the relative cone is the orientation sheaf on the interior.** For a
Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and a ring `k`, the
restrictions to the interior `M°` of the sheaf `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN`
of the cohomology in degree `0` of the relative cone and of the orientation sheaf
`orientationSheaf k M (𝓡∂ (n + 1))` are isomorphic. The restriction of the first is the sheaf of
the pullback of its K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), which is the
orientation K-sheaf of `M°` (`relativeConeHomologyZeroKSheafPullbackIso`), whose sheaf is the
restriction of the second (`TopologicalSpace.Opens.sheafRestrictPushforwardIso`). -/
def relativeConeHomologyZeroSheafRestrictIso (hN : IsTameBoundarySubset n N) :
    ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≅
      ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M (𝓡∂ (n + 1))) :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
    ((𝓡∂ (n + 1)).interior M)
  let U : Opens (TopCat.of M) := (𝓡∂ (n + 1)).interiorOpens M
  U.sheafRestrict.mapIso (eqToIso (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN)) ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{0} k)
      (TopCat.of ((𝓡∂ (n + 1)).interior M))).inverse.mapIso
      (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hN) ≪≫
    (U.sheafRestrictPushforwardIso _).symm ≪≫
    U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M _)).symm

/-- The isomorphism `relativeConeHomologyZeroSheafRestrictIso` unfolds the cohomology sheaf of the
relative cone, compares its restriction with the sheaf of the pullback of its K-sheaf, applies
`relativeConeHomologyZeroKSheafPullbackIso`, and identifies the restriction of the orientation
sheaf, unfolded by `orientationSheaf_def`, with the sheaf of the orientation K-sheaf of the
interior. -/
lemma relativeConeHomologyZeroSheafRestrictIso_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafRestrictIso k hN =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
        ((𝓡∂ (n + 1)).interior M)
      let U : Opens (TopCat.of M) := (𝓡∂ (n + 1)).interiorOpens M
      U.sheafRestrict.mapIso (eqToIso (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN)) ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{0} k)
          (TopCat.of ((𝓡∂ (n + 1)).interior M))).inverse.mapIso
          (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hN) ≪≫
        (U.sheafRestrictPushforwardIso _).symm ≪≫
        U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M _)).symm :=
  (rfl)

/-- On sections over an open `V` of the interior `M°`: send a section of the restriction of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `V` by
`relativeConeHomologyZeroSheafRestrictIso`, read the result, through `orientationSheaf_def` and
`TopologicalSpace.Opens.sheafRestrictPushforwardIso`, as a section of the sheaf of the orientation
K-sheaf of `M°`, and take its component on a compact `L ⊆ V`. The result is the component of the
given section, read through `relativeConeHomologyZeroSheaf_def`, on `L` seen as a compact subset
of `M`, followed by the K-sheaf isomorphism
`relativeConeHomologyZeroKSheafPullbackIso` at `L`. -/
theorem relativeConeHomologyZeroSheafRestrictIso_hom_app_kRestrict (hN : IsTameBoundarySubset n N)
    (V : Opens ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)))
    (L : Compacts ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)))
    (hL : (L : Set ((𝓡∂ (n + 1)).interiorOpens M)) ⊆ V) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
      ((𝓡∂ (n + 1)).interior M)
    let U : Opens (TopCat.of M) := (𝓡∂ (n + 1)).interiorOpens M
    (relativeConeHomologyZeroSheafRestrictIso k hN).hom.hom.app (op V) ≫
        (U.sheafRestrict.map
          (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))))).hom.app (op V) ≫
        (U.sheafRestrictPushforwardIso
          ((TopCat.sheafEquivKSheaf (ModuleCat.{0} k)
            (TopCat.of ((𝓡∂ (n + 1)).interior M))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) ((𝓡∂ (n + 1)).interior M)
              (EuclideanSpace ℝ (Fin (n + 1)))))).hom.hom.app (op V) ≫
        (orientationKSheaf (ModuleCat.of k k) ((𝓡∂ (n + 1)).interior M)
          (EuclideanSpace ℝ (Fin (n + 1)))).obj.kRestrict V L hL =
      (U.sheafRestrict.map
          (eqToHom (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN))).hom.app (op V) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict
          ((IsOpenMap.functor (f := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
            C((𝓡∂ (n + 1)).interiorOpens M, M)))
            U.isOpenEmbedding'.isOpenMap).obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫
        (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hN).hom.hom.app (op L) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
    ((𝓡∂ (n + 1)).interior M)
  intro U
  -- first as morphisms of sheaves: the last two factors of the isomorphism cancel against the
  -- two maps after it
  have key : (relativeConeHomologyZeroSheafRestrictIso k hN).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1)))) ≫
        (U.sheafRestrictPushforwardIso
          ((TopCat.sheafEquivKSheaf (ModuleCat.{0} k)
            (TopCat.of ((𝓡∂ (n + 1)).interior M))).inverse.obj
            (orientationKSheaf (ModuleCat.of k k) ((𝓡∂ (n + 1)).interior M)
              (EuclideanSpace ℝ (Fin (n + 1)))))).hom =
      U.sheafRestrict.map
          (eqToHom (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN)) ≫
        ((TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso _).hom.app _ ≫
          (TopCat.sheafEquivKSheaf (ModuleCat.{0} k)
            (TopCat.of ((𝓡∂ (n + 1)).interior M))).inverse.map
            (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hN).hom) := by
    rw [relativeConeHomologyZeroSheafRestrictIso_def]
    -- `erw`: the factors of the isomorphism are sheaves on `TopCat.of (interiorOpens M)` or on
    -- `TopCat.of (interior M)`, which agree only by unfolding `interiorOpens`
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    have hE : (U.sheafRestrict.mapIso
          (eqToIso (orientationSheaf_def k M (𝓡∂ (n + 1)))).symm).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1)))) = 𝟙 _ := by
      rw [Functor.mapIso_hom, ← Functor.map_comp, Iso.symm_hom, eqToIso.inv, eqToHom_trans,
        eqToHom_refl, CategoryTheory.Functor.map_id]
    erw [reassoc_of% hE, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id,
      Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom]
  -- the components of the composites of sheaf morphisms are taken apart by definition, as `simp`
  -- cannot split them for the same reason
  have h := congrArg (fun φ ↦ φ.hom.app (op V) ≫
      (orientationKSheaf (ModuleCat.of k k) ((𝓡∂ (n + 1)).interior M)
        (EuclideanSpace ℝ (Fin (n + 1)))).obj.kRestrict V L hL) key
  have h' := whisker_eq ((U.sheafRestrict.map
      (eqToHom (relativeConeHomologyZeroSheaf_def (ModuleCat.of k k) hN))).hom.app (op V))
    (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict U V L hL
      (relativeConeHomologyZeroKSheafPullbackIso (ModuleCat.of k k) hN).hom)
  exact h.trans h'

/-! ### The comparison map with the orientation sheaf on `M` -/

/-- **The comparison map from the cohomology sheaf of the relative cone to the orientation
sheaf.** For a Hausdorff `(n + 1)`-manifold with boundary `M`, a tame boundary subset `N` and a
ring `k`, the morphism of sheaves on `M` from `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN`
to `orientationSheaf k M (𝓡∂ (n + 1))` that corresponds, under the adjunction between
restriction to the interior `M°` and pushforward along `M° → M`
(`TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction`), to the isomorphism
`relativeConeHomologyZeroSheafRestrictIso` of their restrictions to `M°`, the orientation sheaf
being the pushforward from `M°` of its restriction there. It is the unit
`𝒢 ⟶ ι_* (𝒢|_M°)` of the adjunction followed by the pushforward of that isomorphism. -/
def relativeConeHomologyZeroSheafToOrientationSheaf (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN ⟶ orientationSheaf k M (𝓡∂ (n + 1)) :=
  haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
    ((𝓡∂ (n + 1)).interior M)
  let U : Opens (TopCat.of M) := (𝓡∂ (n + 1)).interiorOpens M
  (U.sheafRestrictPushforwardAdjunction _).homEquiv _ _
      (((relativeConeHomologyZeroSheafRestrictIso k hN).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))))) ≫
        (U.sheafRestrictPushforwardIso _).hom) ≫
    eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))).symm

/-- The morphism `relativeConeHomologyZeroSheafToOrientationSheaf` is the adjoint transpose of
`relativeConeHomologyZeroSheafRestrictIso`, read through `orientationSheaf_def`. -/
lemma relativeConeHomologyZeroSheafToOrientationSheaf_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroSheafToOrientationSheaf k hN =
      haveI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
        ((𝓡∂ (n + 1)).interior M)
      let U : Opens (TopCat.of M) := (𝓡∂ (n + 1)).interiorOpens M
      (U.sheafRestrictPushforwardAdjunction _).homEquiv _ _
          (((relativeConeHomologyZeroSheafRestrictIso k hN).hom ≫
            U.sheafRestrict.map (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))))) ≫
            (U.sheafRestrictPushforwardIso _).hom) ≫
        eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))).symm :=
  (rfl)

/-- **The comparison map restricts to the isomorphism on the interior.** The restriction to the
interior `M°` of `relativeConeHomologyZeroSheafToOrientationSheaf k hN` is
`relativeConeHomologyZeroSheafRestrictIso`. -/
theorem sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) :
    ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        (relativeConeHomologyZeroSheafToOrientationSheaf k hN) =
      (relativeConeHomologyZeroSheafRestrictIso k hN).hom := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
    ((𝓡∂ (n + 1)).interior M)
  rw [relativeConeHomologyZeroSheafToOrientationSheaf_def, Functor.map_comp]
  -- `erw`: the lemma is stated for sheaves on `TopCat.of U`, the orientation sheaf is pushed
  -- forward from sheaves on `TopCat.of (interior M)`, which agree only by unfolding
  -- `interiorOpens`
  erw [Opens.sheafRestrict_map_homEquiv_comp_sheafRestrictPushforwardIso_hom]
  rw [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The comparison map `relativeConeHomologyZeroSheafToOrientationSheaf` is an isomorphism on the
stalks at the points of the interior of `M`. -/
theorem isIso_stalkFunctor_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) {x : M} (hx : x ∈ (𝓡∂ (n + 1)).interior M) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hN).hom) := by
  have : IsIso (((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
      (relativeConeHomologyZeroSheafToOrientationSheaf k hN)) := by
    rw [sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf]
    infer_instance
  exact Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map ((𝓡∂ (n + 1)).interiorOpens M) _
    (ModelWithCorners.mem_interiorOpens_iff_mem_interior.2 hx)

/-! ### The comparison map over `M° ∪ int N` -/

/-- **The comparison map over an open set containing `M°` is the adjoint transpose of the
isomorphism on `M°`.** For an open `V ⊆ M` that contains `M°`, let `κ : M° → V` be the inclusion.
The restriction to `V` of `relativeConeHomologyZeroSheafToOrientationSheaf k hN`, followed by the
identification `orientationSheafRestrictIsoPushforward` of the restriction of the orientation
sheaf to `V` with the pushforward along `κ` of its restriction to `M°`, is the restriction to `V`
of the unit of `TopologicalSpace.Opens.sheafRestrictPushforwardAdjunction` at the cohomology sheaf,
read as a morphism to the pushforward along `κ` of the restriction of that sheaf to `M°`
(`TopologicalSpace.Opens.sheafRestrictPushforwardIsoPushforwardInclusion`), followed by the
pushforward along `κ` of `relativeConeHomologyZeroSheafRestrictIso`. For `V = M° ∪ int N` it
describes the comparison map over `M° ∪ int N` by the unit along `κ`. -/
theorem sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf_comp_restrictIso
    (hN : IsTameBoundarySubset n N) (V : Opens (TopCat.of M))
    (hV : (𝓡∂ (n + 1)).interiorOpens M ≤ V) :
    V.sheafRestrict.map (relativeConeHomologyZeroSheafToOrientationSheaf k hN) ≫
        (orientationSheafRestrictIsoPushforward k M (𝓡∂ (n + 1)) V hV).hom =
      V.sheafRestrict.map ((Opens.sheafRestrictPushforwardAdjunction (X := TopCat.of M)
          ((𝓡∂ (n + 1)).interiorOpens M) _).unit.app
            (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN)) ≫
        (Opens.sheafRestrictPushforwardIsoPushforwardInclusion hV _).hom ≫
        (TopCat.Sheaf.pushforward _
          (TopCat.ofHom ⟨Set.inclusion hV, continuous_inclusion hV⟩ :
            TopCat.of ((𝓡∂ (n + 1)).interiorOpens M) ⟶ TopCat.of V)).map
          (relativeConeHomologyZeroSheafRestrictIso k hN).hom := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1)))
    ((𝓡∂ (n + 1)).interior M)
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
      (A := ModuleCat.{0} k) hV (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) _
      (((relativeConeHomologyZeroSheafRestrictIso k hN).hom ≫
        ((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
          (eqToHom (orientationSheaf_def k M (𝓡∂ (n + 1))))) ≫
        (Opens.sheafRestrictPushforwardIso (X := TopCat.of M) ((𝓡∂ (n + 1)).interiorOpens M) _).hom)
  rw [← Category.assoc, key, Category.assoc, Category.assoc]
  refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _)
    ((Functor.map_comp _ _ _).symm.trans (congrArg (CategoryTheory.Functor.map _) ?_)))
  -- term steps: the isomorphisms are stated for sheaves on `TopCat.of (interior M)`, the goal for
  -- sheaves on `TopCat.of (interiorOpens M)`, which agree only by unfolding `interiorOpens`, so
  -- `rw` and `simp` do not find them
  refine (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg _ ?_).trans (Category.comp_id _))))
  exact (((𝓡∂ (n + 1)).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
    (eqToIso (orientationSheaf_def k M (𝓡∂ (n + 1))))).hom_inv_id

/-- **The comparison map over `M° ∪ int N` restricts to the isomorphism on the interior.**
Restricting the comparison map `relativeConeHomologyZeroSheafToOrientationSheaf k hN` to the open
set `W = M° ∪ int N` and then to `M°`, the sheaves on `M°` being identified with the restrictions
from `M` by Tau Ceti's `TopologicalSpace.Opens.sheafRestrictionCompositionIso`, gives
`relativeConeHomologyZeroSheafRestrictIso`. -/
theorem restrictAlongInclusion_map_relativeConeHomologyZeroSheafToOrientationSheaf
    (hN : IsTameBoundarySubset n N) :
    (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).inv.app
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN) ≫
        (Opens.restrictAlongInclusion
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).map
          (((𝓡∂ (n + 1)).interiorUnionInteriorOpens M N : Opens (TopCat.of M)).sheafRestrict.map
            (relativeConeHomologyZeroSheafToOrientationSheaf k hN)) ≫
        (Opens.sheafRestrictionCompositionIso
          ((𝓡∂ (n + 1)).interiorOpens_le_interiorUnionInteriorOpens M N)).hom.app
          (orientationSheaf k M (𝓡∂ (n + 1))) =
      (relativeConeHomologyZeroSheafRestrictIso k hN).hom := by
  rw [← sheafRestrict_map_relativeConeHomologyZeroSheafToOrientationSheaf]
  exact NatIso.naturality_1 (Opens.sheafRestrictionCompositionIso _) _

end Orientation

end SymplecticGeometry

end
