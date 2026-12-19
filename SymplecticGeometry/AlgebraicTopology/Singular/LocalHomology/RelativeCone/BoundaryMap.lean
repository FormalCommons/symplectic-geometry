/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The map from the cohomology sheaf of the relative cone to the orientation sheaf of `N`

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, `N` a tame boundary subset of `M`, and
`k` a ring, and suppose that `N` is itself a manifold without boundary, charted on a real normed
space `E` of dimension `n`; this is the case of `N = ∂M`. Write `𝒢` for the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` on `M`, the sheaf of the K-sheaf
`K ↦ H⁰(cone(C_(n + 1 - •)(N, N ∖ K) ⟶ C_(n + 1 - •)(M, M ∖ K)))`, and `i : N → M` for the
inclusion, a closed embedding and so a proper map. This file builds the morphism of sheaves
`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryMap : 𝒢 ⟶ i_* 𝔬_N`, `𝔬_N` the
orientation sheaf `orientationSheaf k N 𝓘(ℝ, E)` of `N`.

* The connecting morphism of the relative cone `relativeConeHomologyZeroδ` goes from the
  K-sheaf of `𝒢` to `K ↦ H_n(N, N ∖ K)`, which is the pushforward along `i` of the local homology
  K-presheaf of `N` (`relativeConeSupportOf_coeOrderHom_functor_op_comp_localHomologyFunctor`),
  and so of Tau Ceti's orientation K-sheaf `TauCeti.orientationKSheaf` of `N`. This gives the
  morphism of K-sheaves `SymplecticGeometry.relativeConeHomologyZeroKSheafBoundaryMap`.
* Its sheaf is followed by the comparison of the pushforward of the sheaf of a K-sheaf with the
  sheaf of the pushforward K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`) and by
  `i_*` of the identification `SymplecticGeometry.orientationSheafIso` of the sheaf of the
  orientation K-sheaf of `N` with `𝔬_N`.

At a point of `N` the map is an isomorphism on stalks
(`SymplecticGeometry.isIso_stalkFunctor_map_relativeConeHomologyZeroSheafBoundaryMap`): the
stalks of a sheaf of a K-sheaf are its values on points (`TopCat.KSheaf.stalkIso`), and the
connecting morphism is an isomorphism on a boundary point, where the local homology of `M`
vanishes (`SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app_singleton`). At a point off
`N`, such as an interior point of `M`, the stalk of `i_* 𝔬_N` vanishes, since `N` is closed
(`SymplecticGeometry.isZero_stalk_pushforward_orientationSheaf_of_notMem`).

The statement is for any such `N`, with any charted space structure on it, and not only for
`(𝓡∂ (n + 1)).boundary M`: for `M` charted on a half-space `{x | 0 ≤ f x}` of a space `E'`, the
boundary for the model `ContinuousLinearMap.halfSpaceModelWithCorners` is the same set under
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`, but another subtype of `M`, charted on
`LinearMap.ker f` (`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6: Definition A.6.2 and the short exact
  sequence (A.6.3) of orientation sheaves, whose last map is defined there by the connecting
  morphism of the pair `(M, ∂M)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

section Pushforward

variable {M : Type w} [TopologicalSpace M] {N : Set M} {A : Type*} [Category A]
  [HasCoproducts.{w} A] [Abelian A] (R : A)

variable (N) in
/-- For a closed subset `N` of a space `M`, the K-presheaf `K ↦ H_k(N, N ∖ K)` on `M` that is the
target of `relativeConeHomologyZeroδ` is the pushforward along the inclusion `N → M`, a proper
map, of the local homology K-presheaf of `N`. -/
theorem relativeConeSupportOf_coeOrderHom_functor_op_comp_localHomologyFunctor (hN : IsClosed N)
    (k : ℕ) :
    (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))).monotone.functor.op ⋙
        localHomologyFunctor R N k =
      (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal N))
        hN.isProperMap_subtypeVal).obj (localHomologyKPresheaf R N k) := by
  have h : relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) =
      ⟨fun K ↦ (Compacts.properPreimage hN.isProperMap_subtypeVal K : Set N),
        fun _ _ h ↦ Compacts.properPreimage_mono hN.isProperMap_subtypeVal h⟩ := by
    ext K : 2
    rw [relativeConeSupportOf_apply, Compacts.coeOrderHom_apply]
    -- both sides are the preimage of `K` under the inclusion, written as `Subtype.val` and as the
    -- coercion of `TopCat.ofHom (ContinuousMap.subtypeVal N)`
    rfl
  rw [h]
  -- the values are `H_k(N, N ∖ i⁻¹ K)` on both sides, and the restriction maps are those of local
  -- homology, by the definitions of `localHomologyKPresheaf` and of the pushforward
  rfl

end Pushforward

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Set M} (k : Type w) [Ring k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E N]

/-- **The boundary map of the relative cone, on K-sheaves.** For a Hausdorff `(n + 1)`-manifold
with boundary `M` and a tame boundary subset `N` that is a manifold without boundary charted on a
space `E` of dimension `n`, the morphism of K-sheaves on `M` from the cohomology in degree `0` of
the relative cone to the pushforward along the inclusion `N → M` of the orientation K-sheaf
`K ↦ H_n(N, N ∖ K; k)` of `N`: the connecting morphism `relativeConeHomologyZeroδ`. -/
def relativeConeHomologyZeroKSheafBoundaryMap (hN : IsTameBoundarySubset n N)
    (hE : Module.finrank ℝ E = n) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    haveI := ChartedSpace.locallyCompactSpace E N
    relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN ⟶
      (TopCat.KSheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal N))
        hN.isClosed.isProperMap_subtypeVal).obj
        (orientationKSheaf (ModuleCat.of k k) N E) :=
  ObjectProperty.homMk (eqToHom (relativeConeHomologyZeroKSheaf_obj _ hN) ≫
    relativeConeHomologyZeroδ (ModuleCat.of k k) N (Compacts.coeOrderHom (TopCat.of M)) n ≫
    eqToHom (by
      subst hE
      exact relativeConeSupportOf_coeOrderHom_functor_op_comp_localHomologyFunctor N
        (ModuleCat.of k k) hN.isClosed _ |>.trans
          (congrArg (TopCat.KPresheaf.pushforward _ _).obj (orientationKSheaf_obj _ N E).symm)))

/-- The morphism of K-presheaves underlying `relativeConeHomologyZeroKSheafBoundaryMap` is the
connecting morphism of the relative cone, read in the pushforward of the orientation K-sheaf. -/
lemma relativeConeHomologyZeroKSheafBoundaryMap_hom (hN : IsTameBoundarySubset n N)
    (hE : Module.finrank ℝ E = n) :
    (relativeConeHomologyZeroKSheafBoundaryMap k hN hE).hom =
      eqToHom (relativeConeHomologyZeroKSheaf_obj _ hN) ≫
        relativeConeHomologyZeroδ (ModuleCat.of k k) N (Compacts.coeOrderHom (TopCat.of M)) n ≫
        eqToHom (by
          subst hE
          exact relativeConeSupportOf_coeOrderHom_functor_op_comp_localHomologyFunctor N
            (ModuleCat.of k k) hN.isClosed _ |>.trans (congrArg
              (TopCat.KPresheaf.pushforward _ _).obj (orientationKSheaf_obj _ N E).symm)) :=
  (rfl)

/-- At a point `p ∈ N`, the component on `{p}` of `relativeConeHomologyZeroKSheafBoundaryMap` is
an isomorphism. -/
theorem isIso_relativeConeHomologyZeroKSheafBoundaryMap_hom_app_singleton
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) {p : M} (hp : p ∈ N) :
    IsIso ((relativeConeHomologyZeroKSheafBoundaryMap k hN hE).hom.app (op {p})) := by
  have := isIso_relativeConeHomologyZeroδ_app_singleton N (ModuleCat.of k k)
    (hN.subset_boundary hp)
  rw [relativeConeHomologyZeroKSheafBoundaryMap_hom, NatTrans.comp_app, NatTrans.comp_app,
    eqToHom_app, eqToHom_app]
  infer_instance

/-- **The boundary map of the relative cone.** For a Hausdorff `(n + 1)`-manifold with boundary
`M`, a tame boundary subset `N` that is a manifold without boundary charted on a space `E` of
dimension `n`, and a ring `k`, the morphism of sheaves on `M` from the sheaf
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` of the cohomology in degree `0` of the
relative cone to the pushforward along the inclusion `N → M` of the orientation sheaf of `N`.
It is the sheaf of `relativeConeHomologyZeroKSheafBoundaryMap`, followed by the comparison
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` of the two ways to push forward and by the
pushforward of the inverse of `orientationSheafIso`. -/
def relativeConeHomologyZeroSheafBoundaryMap (hN : IsTameBoundarySubset n N)
    (hE : Module.finrank ℝ E = n) :
    relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj
        (orientationSheaf k N 𝓘(ℝ, E)) :=
  haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  haveI := ChartedSpace.locallyCompactSpace E N
  eqToHom (relativeConeHomologyZeroSheaf_def _ hN) ≫
  (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.map
      (relativeConeHomologyZeroKSheafBoundaryMap k hN hE) ≫
    ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _
      hN.isClosed.isProperMap_subtypeVal).app
        (orientationKSheaf (ModuleCat.of k k) N E)).inv ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) _).map (orientationSheafIso k N).inv

lemma relativeConeHomologyZeroSheafBoundaryMap_def (hN : IsTameBoundarySubset n N)
    (hE : Module.finrank ℝ E = n) :
    relativeConeHomologyZeroSheafBoundaryMap k hN hE =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      haveI := ChartedSpace.locallyCompactSpace E N
      eqToHom (relativeConeHomologyZeroSheaf_def _ hN) ≫
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.map
          (relativeConeHomologyZeroKSheafBoundaryMap k hN hE) ≫
        ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _
          hN.isClosed.isProperMap_subtypeVal).app
            (orientationKSheaf (ModuleCat.of k k) N E)).inv ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) _).map (orientationSheafIso k N).inv :=
  (rfl)

/-- **The boundary map of the relative cone is an isomorphism on stalks at the points of `N`.**
At `p ∈ N`, the stalk of the cohomology sheaf of the relative cone is its value on `{p}`, where
the connecting morphism is an isomorphism, since the local homology of `M` at a boundary point
vanishes. -/
theorem isIso_stalkFunctor_map_relativeConeHomologyZeroSheafBoundaryMap
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) {p : M} (hp : p ∈ N) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) p).map
      (relativeConeHomologyZeroSheafBoundaryMap k hN hE).hom) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := ChartedSpace.locallyCompactSpace E N
  have : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) p).map
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.map
        (relativeConeHomologyZeroKSheafBoundaryMap k hN hE)).hom) :=
    (TopCat.KSheaf.isIso_stalkFunctor_map_sheafEquivKSheaf_inverse_map_iff _ p).2
      (isIso_relativeConeHomologyZeroKSheafBoundaryMap_hom_app_singleton k hN hE hp)
  rw [relativeConeHomologyZeroSheafBoundaryMap_def, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- **The stalks of the pushforward of the orientation sheaf of `N` vanish off `N`.** For a
closed subset `N` of `M` that is a manifold without boundary, at a point `x ∉ N`, for instance
at an interior point of `M` when `N` is a tame boundary subset, the stalk of the pushforward of
the orientation sheaf of `N` along the inclusion `N → M` is zero. -/
theorem isZero_stalk_pushforward_orientationSheaf_of_notMem (hN : IsClosed N) {x : M}
    (hx : x ∉ N) :
    IsZero (((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj
        (orientationSheaf k N 𝓘(ℝ, E))).presheaf.stalk x) :=
  TopCat.Sheaf.isZero_stalk_pushforward_of_notMem_closure_range _ _ <| by
    simpa [funext (ContinuousMap.subtypeVal_apply N), hN.closure_eq] using hx

end SymplecticGeometry

end
