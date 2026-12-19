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
* `SymplecticGeometry.relativeConeHomologyZeroKSheafPullbackIso`: with coefficients `k`, the same
  as an isomorphism of K-sheaves with the orientation K-sheaf `TauCeti.orientationKSheaf` of `M°`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafRestrictIso`: the restrictions to `M°` of
  `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` and of `orientationSheaf k M (𝓡∂ (n + 1))`
  are isomorphic.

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

/-- A compact subset of the interior of `M`, seen in `M`, does not meet a tame boundary subset. -/
lemma IsTameBoundarySubset.disjoint_map_subtypeVal_interiorOpens (hN : IsTameBoundarySubset n N)
    (K : Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M))) :
    Disjoint N (Compacts.coeOrderHom (TopCat.of M) (K.map Subtype.val continuous_subtypeVal)) := by
  rw [Compacts.coeOrderHom_apply, Compacts.coe_map]
  refine (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1)) (M := M)).symm.mono
    hN.subset_boundary ?_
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

/-- Along a compact subset of the interior of `M`, the relative chains of a tame boundary
subset `N` vanish, since `N` lies in the boundary. -/
lemma IsTameBoundarySubset.isZero_localChainKPresheaf_obj_map_subtypeVal
    (hN : IsTameBoundarySubset n N) (K : Compacts (TopCat.of ((𝓡∂ (n + 1)).interiorOpens M))) :
    IsZero ((localChainKPresheaf S (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)))
      (n + 1)).obj (op (K.map Subtype.val continuous_subtypeVal))) := by
  rw [localChainKPresheaf_obj, unop_op,
    relativeConeSupportOf_eq_empty (hN.disjoint_map_subtypeVal_interiorOpens K)]
  exact ((ComplexShape.embeddingUpIntLE _).extendFunctor _).map_isZero
    (isZero_localChainComplex_empty S)

/-- On the interior of `M`, the inclusion of the relative chains of `M` into the relative cone
is an isomorphism on cohomology in degree `0`. -/
theorem isIso_relativeConeHomologyZeroInteriorInr (hN : IsTameBoundarySubset n N) :
    IsIso (relativeConeHomologyZeroInteriorInr n N S) := by
  have : ∀ K, IsIso ((relativeConeHomologyZeroInteriorInr n N S).app K) := fun K ↦ by
    rw [relativeConeHomologyZeroInteriorInr_app]
    have := CochainComplex.mappingCone.isIso_inr_of_isZero
      ((relativeConeInclusion S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).app
        (op (K.unop.map Subtype.val continuous_subtypeVal)))
      (hN.isZero_localChainKPresheaf_obj_map_subtypeVal S K.unop)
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
  haveI := isIso_relativeConeHomologyZeroInteriorInr S hN
  eqToIso (congrArg (TopCat.KPresheaf.pullback _).obj (relativeConeHomologyZeroKSheaf_obj S hN)) ≪≫
    (asIso (relativeConeHomologyZeroInteriorInr n N S)).symm ≪≫
    (TopCat.KPresheaf.pullback _).mapIso
      (localChainKPresheafHomologyIso S M (n + 1) (n + 1) (by push_cast; ring)) ≪≫
    localHomologyKPresheafPullbackIso S
      ((𝓡∂ (n + 1)).interiorOpens M : Opens M).isOpenEmbedding' (n + 1)

lemma relativeConeHomologyZeroKPresheafPullbackIso_def (hN : IsTameBoundarySubset n N) :
    relativeConeHomologyZeroKPresheafPullbackIso S hN =
      haveI := isIso_relativeConeHomologyZeroInteriorInr S hN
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
  have := isIso_relativeConeHomologyZeroInteriorInr S hN
  simp only [relativeConeHomologyZeroKPresheafPullbackIso_def, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.symm_hom, Functor.mapIso_hom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact (asIso (relativeConeHomologyZeroInteriorInr n N S)).hom_inv_id_app_assoc (op K) _

end Interior

section Orientation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} (k : Type) [Ring k]

/-- The pullback to the interior `M°` of the cohomology K-sheaf of the relative cone on `M`, with
coefficients `k`, is the orientation K-sheaf `K ↦ H_(n+1)(M°, M° ∖ K; k)` of `M°`: this is
`relativeConeHomologyZeroKPresheafPullbackIso`, as an isomorphism of K-sheaves. -/
def relativeConeHomologyZeroKSheafPullbackIso (hN : IsTameBoundarySubset n N) :
    (TopCat.KSheaf.pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C((𝓡∂ (n + 1)).interiorOpens M, M))) Subtype.val_injective).obj
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN) ≅
      orientationKSheaf (ModuleCat.of k k) ((𝓡∂ (n + 1)).interior M)
        (EuclideanSpace ℝ (Fin (n + 1))) :=
  ObjectProperty.isoMk _ (relativeConeHomologyZeroKPresheafPullbackIso (ModuleCat.of k k) hN ≪≫
    eqToIso (by rw [orientationKSheaf_obj, finrank_euclideanSpace_fin]; rfl))

/-- The isomorphism of K-sheaves `relativeConeHomologyZeroKSheafPullbackIso` is
`relativeConeHomologyZeroKPresheafPullbackIso`, followed by the identification of the dimension
`n + 1` with that of `EuclideanSpace ℝ (Fin (n + 1))`. -/
lemma relativeConeHomologyZeroKSheafPullbackIso_hom_hom (hN : IsTameBoundarySubset n N) :
    (relativeConeHomologyZeroKSheafPullbackIso k hN).hom.hom =
      (relativeConeHomologyZeroKPresheafPullbackIso (ModuleCat.of k k) hN).hom ≫
        eqToHom (by rw [orientationKSheaf_obj, finrank_euclideanSpace_fin]; rfl) :=
  (rfl)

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
      (relativeConeHomologyZeroKSheafPullbackIso k hN) ≪≫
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
          (relativeConeHomologyZeroKSheafPullbackIso k hN) ≪≫
        (U.sheafRestrictPushforwardIso _).symm ≪≫
        U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M _)).symm :=
  (rfl)

end Orientation

end SymplecticGeometry

end
