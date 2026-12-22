/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import SymplecticGeometry.Topology.Category.TopCat.Proper
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
import SymplecticGeometry.Topology.Sheaves.KSheaf.ToPresheaf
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
vanishes (`SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app_singleton`). On a section over
an open set `U`, read through `orientationSheafIso`, the component of its image on `K ∩ N`, for a
compact `K ⊆ U`, is the boundary map of K-sheaves applied to its component on `K`
(`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict`). On germs at
`p ∈ N`, read in `H_n(N, N ∖ {p})` through `orientationSheafIso`, the map is the connecting
morphism on `{p}` applied to the germ read through
`SymplecticGeometry.relativeConeHomologyZeroSheafStalkBoundaryIso`
(`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton`), or, for
a compact `K ∋ p` inside the open set, the connecting morphism on `K` followed by the restriction
`H_n(N, N ∖ K) → H_n(N, N ∖ {p})`
(`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_of_mem`).
Along a collar `c` of `D ⊆ N`, with `p = c (z, 1 / 2)` and the segment
`σ = c ({z} × [0, 1 / 2])` meeting `N` only in `z`, the component on `{z}` of the image, sent to
`H_n(M ∖ p, M ∖ σ)` by the inclusion `TauCeti.IsCollar.boundaryCollarSegmentMap`, is the germ of
the section at `p`, in `H_(n+1)(M, M ∖ p)`, followed by the connecting morphism of the triple
`TauCeti.IsCollar.collarSegmentTriple c z`
(`relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_collarSegment`), by the
collar lemma `SymplecticGeometry.relativeConeHomologyZeroδ_collarSegment`.
At a point off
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
        hN.isProperMap_ofHom_subtypeVal).obj (localHomologyKPresheaf R N k) := by
  have h : relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) =
      ⟨fun K ↦ (Compacts.properPreimage hN.isProperMap_ofHom_subtypeVal K : Set N),
        fun _ _ h ↦ Compacts.properPreimage_mono hN.isProperMap_ofHom_subtypeVal h⟩ := by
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
        hN.isClosed.isProperMap_ofHom_subtypeVal).obj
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
  eqToHom ((relativeConeHomologyZeroSheaf_def _ hN).trans <|
    (isPure_relativeConeKPresheafOf_coeOrderHom _ hN).homologyZeroSheaf_def.trans <|
      congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
        (relativeConeHomologyZeroKSheaf_def _ hN).symm) ≫
  (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.map
      (relativeConeHomologyZeroKSheafBoundaryMap k hN hE) ≫
    ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _
      hN.isClosed.isProperMap_ofHom_subtypeVal).app
        (orientationKSheaf (ModuleCat.of k k) N E)).inv ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) _).map (orientationSheafIso k N).inv

lemma relativeConeHomologyZeroSheafBoundaryMap_def (hN : IsTameBoundarySubset n N)
    (hE : Module.finrank ℝ E = n) :
    relativeConeHomologyZeroSheafBoundaryMap k hN hE =
      haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
      haveI := ChartedSpace.locallyCompactSpace E N
      eqToHom ((relativeConeHomologyZeroSheaf_def _ hN).trans <|
        (isPure_relativeConeKPresheafOf_coeOrderHom _ hN).homologyZeroSheaf_def.trans <|
          congrArg (TopCat.sheafEquivKSheaf _ _).inverse.obj
            (relativeConeHomologyZeroKSheaf_def _ hN).symm) ≫
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.map
          (relativeConeHomologyZeroKSheafBoundaryMap k hN hE) ≫
        ((TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso _
          hN.isClosed.isProperMap_ofHom_subtypeVal).app
            (orientationKSheaf (ModuleCat.of k k) N E)).inv ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{w} k) _).map (orientationSheafIso k N).inv :=
  (rfl)

/-- **The boundary map of the relative cone on components.** Let `U` be an open subset of `M` and
`K ⊆ U` compact. Take a section of `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `U`
and its image under `relativeConeHomologyZeroSheafBoundaryMap`, a section of the orientation
sheaf of `N` over `U ∩ N`. Read through `orientationSheafIso` as a section of the sheaf of the
orientation K-sheaf of `N`, its component on `K ∩ N` is the image under the boundary map of
K-sheaves `relativeConeHomologyZeroKSheafBoundaryMap` of the component of the given section
on `K`. -/
theorem relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) (U : Opens M) (K : Compacts M)
    (hKU : (K : Set M) ⊆ U) :
    haveI := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
    haveI := ChartedSpace.locallyCompactSpace E N
    (relativeConeHomologyZeroSheafBoundaryMap k hN hE).hom.app (op U) ≫
        (orientationSheafIso k N).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj U)) ≫
        (orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict _
          (Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal K)
          (Set.preimage_mono hKU) =
      eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U K hKU ≫
        (relativeConeHomologyZeroKSheafBoundaryMap k hN hE).hom.app (op K) := by
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1)) (M := M)
  have := ChartedSpace.locallyCompactSpace E N
  set i := TopCat.ofHom (ContinuousMap.subtypeVal N)
  rw [relativeConeHomologyZeroSheafBoundaryMap_def]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [Iso.app_inv]
  -- the composites below are well typed only up to unfolding the pushforward and the sheaf of a
  -- K-sheaf, which `rw` and `simp` do not do, so each step is chained by hand: first `ι⁻¹ ≫ ι`
  -- cancels, `ι` the isomorphism `orientationSheafIso`
  have hι : ((TopCat.Sheaf.pushforward (ModuleCat k) i).map
      (orientationSheafIso k N (E := E)).inv).hom.app (op U) ≫
        (orientationSheafIso k N (E := E)).hom.hom.app (op ((Opens.map i).obj U)) = 𝟙 _ :=
    ((ObjectProperty.ι _).mapIso (orientationSheafIso k N (E := E))).inv_hom_id_app _
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((eq_whisker hι _).trans (Category.id_comp _)))))).trans ?_
  -- the comparison of the two pushforwards matches the components on `K` and on `i⁻¹ K`, both read
  -- through the `eqToHom` of `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`; the lemma also has
  -- that of `TopCat.Sheaf.pushforward_obj_obj_obj`, so the two identity `eqToHom`s of its left
  -- side are put in first
  rw [← TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp _ _
      ((orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict _
        (Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal K)
        (Set.preimage_mono hKU)),
    ← TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp _ _ _ (eqToHom _ ≫ _),
    TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_inv_app_app_kRestrict]
  rw [TopCat.sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict, ObjectProperty.eqToHom_hom,
    eqToHom_app, eqToHom_trans_assoc]

/-- **The boundary map of the relative cone on germs at a point of `N`.** Let `p ∈ N` and let `U`
be an open neighbourhood of `p` in `M`. Take a section of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `U` and its image under
`relativeConeHomologyZeroSheafBoundaryMap`, a section of the orientation sheaf of `N` over
`U ∩ N`. Read through `orientationSheafIso` as a section of the sheaf of the orientation K-sheaf
of `N`, its component on `{p}`, which is its germ at `p` (`TopCat.KSheaf.germ_stalkIso_hom`), lies
in `H_n(N, N ∖ {p}; k)`. It is the germ at `p` of the given section, read in
`H_n(N, N ∖ {p}; k)` through `relativeConeHomologyZeroSheafStalkBoundaryIso`: the connecting
morphism `relativeConeHomologyZeroδ` on `{p}` applied to the component of the section on `{p}`. -/
theorem relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) {p : M} (hp : p ∈ N)
    (U : Opens M) (hpU : p ∈ U) :
    haveI := ChartedSpace.locallyCompactSpace E N
    (relativeConeHomologyZeroSheafBoundaryMap k hN hE).hom.app (op U) ≫
        (orientationSheafIso k N).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj U)) ≫
        orientationKSheafKRestrictSingleton k N ⟨p, hp⟩ _ (Opens.mem_map.2 hpU) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) {(⟨p, hp⟩ : N)}) hE) =
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN).presheaf.germ U p hpU ≫
        (relativeConeHomologyZeroSheafStalkBoundaryIso (ModuleCat.of k k) hN hp).hom := by
  have := ChartedSpace.locallyCompactSpace E N
  -- the component on `{⟨p, hp⟩}` is `kRestrict` of the orientation K-sheaf between `eqToHom`s,
  -- the first an identity, the others joined into one
  rw [orientationKSheafKRestrictSingleton_def,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp, eqToHom_trans]
  refine (whisker_eq _ (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (eqToHom_trans _ _))))).trans ?_
  have hpU' : (({p} : Compacts M) : Set M) ⊆ U := by
    rw [Compacts.coe_singleton]
    exact singleton_subset_iff.2 hpU
  -- the preimage of `{p}` under the inclusion is `{⟨p, hp⟩}`
  have hK :
      Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal ({p} : Compacts M) =
        {(⟨p, hp⟩ : N)} := by
    ext x
    simp [Compacts.properPreimage, Subtype.ext_iff]
  rw [← TopCat.KPresheaf.kRestrict_comp_eqToHom _
    ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj U) hK (Set.preimage_mono hpU')]
  -- the composites are well typed only up to unfolding the pushforward, which `rw` and `simp` do
  -- not do, so they are reassociated by hand
  refine ((whisker_eq _ ((whisker_eq _ (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm).trans ?_
  refine (eq_whisker (relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict k hN hE U _ hpU')
    _).trans ?_
  rw [germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom,
    relativeConeHomologyZeroKSheafBoundaryMap_hom,
    NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    relativeConeHomologyZeroBoundaryIso_def, Iso.trans_hom, asIso_hom]
  have a := @Category.assoc (ModuleCat.{w} k) _
  refine (a _ _ _).trans (whisker_eq _ ((a _ _ _).trans (whisker_eq _ ((a _ _ _).trans
    (whisker_eq _ ((a _ _ _).trans (whisker_eq _ ?_)))))))
  rw [eqToHom_trans]
  -- `erw`: the middle object is written through the pushforward of the orientation K-sheaf
  erw [eqToHom_trans, eqToIso.hom]

/-- **The boundary map of the relative cone on germs at a point of `N`, through a compact set.**
Let `p ∈ N`, let `U` be an open subset of `M`, and let `K ⊆ U` be compact with `p ∈ K`. For a
section of `relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `U`, the component on `{p}`
in `H_n(N, N ∖ {p}; k)` of its image under `relativeConeHomologyZeroSheafBoundaryMap`, read
through `orientationSheafIso` as in
`relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton`, is obtained from the component
of the section on `K`: apply the connecting morphism `relativeConeHomologyZeroδ` on `K`, then the
restriction `H_n(N, N ∖ K; k) → H_n(N, N ∖ {p}; k)`. -/
theorem relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_of_mem
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) {p : M} (hp : p ∈ N)
    (U : Opens M) (K : Compacts M) (hKU : (K : Set M) ⊆ U) (hpK : p ∈ K) :
    haveI := ChartedSpace.locallyCompactSpace E N
    (relativeConeHomologyZeroSheafBoundaryMap k hN hE).hom.app (op U) ≫
        (orientationSheafIso k N).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj U)) ≫
        orientationKSheafKRestrictSingleton k N ⟨p, hp⟩ _ (Opens.mem_map.2 (hKU hpK)) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) {(⟨p, hp⟩ : N)}) hE) =
      eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict U K hKU ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k) hN)) ≫
        (relativeConeHomologyZeroδ (ModuleCat.of k k) N (Compacts.coeOrderHom (TopCat.of M)) n).app
          (op K) ≫
        localHomologyRestriction (ModuleCat.of k k)
          (show {(⟨p, hp⟩ : N)} ⊆ relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) K
            by rw [singleton_subset_iff, relativeConeSupportOf_apply, mem_preimage,
              Compacts.coeOrderHom_apply]; exact hpK) n := by
  have := ChartedSpace.locallyCompactSpace E N
  -- the component on `{⟨p, hp⟩}` is `kRestrict` of the orientation K-sheaf between `eqToHom`s,
  -- the first an identity, the others joined into one
  rw [orientationKSheafKRestrictSingleton_def,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp, eqToHom_trans]
  refine (whisker_eq _ (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (eqToHom_trans _ _))))).trans ?_
  have hpK' : ({(⟨p, hp⟩ : N)} : Compacts N) ≤
      Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal K := by
    rw [← SetLike.coe_subset_coe, Compacts.coe_singleton, singleton_subset_iff]
    exact hpK
  -- the component on `{⟨p, hp⟩}` is the component on `K ∩ N` followed by the restriction
  rw [← (orientationKSheaf (ModuleCat.of k k) N E).obj.kRestrict_map _ (homOfLE hpK').op
    (Set.preimage_mono hKU)]
  have a := @Category.assoc (ModuleCat.{w} k) _
  -- the composites are well typed only up to unfolding the pushforward, which `rw` and `simp` do
  -- not do, so they are reassociated by hand
  refine ((whisker_eq _ ((whisker_eq _ (a _ _ _)).trans (a _ _ _).symm)).trans
    (a _ _ _).symm).trans ?_
  refine (eq_whisker (relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict k hN hE U K hKU)
    _).trans ?_
  rw [relativeConeHomologyZeroKSheafBoundaryMap_hom, NatTrans.comp_app, NatTrans.comp_app,
    eqToHom_app, eqToHom_app]
  refine (a _ _ _).trans (whisker_eq _ ((a _ _ _).trans (whisker_eq _ ((a _ _ _).trans
    (whisker_eq _ ((a _ _ _).trans (whisker_eq _ ?_)))))))
  subst hE
  -- the restriction map of the orientation K-sheaf of `N` is that of local homology, read on
  -- `K ∩ N`, which is the support of `K`, and on `{⟨p, hp⟩}`
  have hS : relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) K =
      Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal K := by
    ext x
    rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply]
    simp [Compacts.properPreimage]
  have key : ∀ (S S' T T' : Set N) (_ : S = S') (_ : T' = T) (h : T' ⊆ S') (h' : T ⊆ S)
      (e : localHomology (ModuleCat.of k k) S (Module.finrank ℝ E) =
        localHomology (ModuleCat.of k k) S' (Module.finrank ℝ E))
      (e' : localHomology (ModuleCat.of k k) T' (Module.finrank ℝ E) =
        localHomology (ModuleCat.of k k) T (Module.finrank ℝ E)),
      eqToHom e ≫ localHomologyRestriction (ModuleCat.of k k) h (Module.finrank ℝ E) ≫
        eqToHom e' = localHomologyRestriction (ModuleCat.of k k) h' (Module.finrank ℝ E) := by
    rintro S _ T _ rfl rfl _ _ _ _
    simp
  have hG : ∀ (G : TopCat.KPresheaf (ModuleCat.{w} k) (TopCat.of N))
      (_ : G = localHomologyKPresheaf (ModuleCat.of k k) N (Module.finrank ℝ E))
      (e : localHomology (ModuleCat.of k k)
          (relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) K) (Module.finrank ℝ E) =
        G.obj (op (Compacts.properPreimage hN.isClosed.isProperMap_ofHom_subtypeVal K)))
      (e' : G.obj (op ({⟨p, hp⟩} : Compacts N)) =
        localHomology (ModuleCat.of k k) {(⟨p, hp⟩ : N)} (Module.finrank ℝ E))
      (h : {(⟨p, hp⟩ : N)} ⊆ relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) K),
      eqToHom e ≫ G.map (homOfLE hpK').op ≫ eqToHom e' =
        localHomologyRestriction (ModuleCat.of k k) h (Module.finrank ℝ E) := by
    rintro G rfl e e' h
    rw [localHomologyKPresheaf_map]
    exact key _ _ _ _ hS (Compacts.coe_singleton _) _ h e e'
  exact hG _ (orientationKSheaf_obj _ N E) _ _ _

/-- **The boundary map of the relative cone on germs at a point of `N`, along a collar.** Let
`c` be a collar of `D ⊆ N` in `M`, `z ∈ D`, `p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])`
with `N ∩ σ ⊆ {z}`, and let `U ⊇ σ` be open. For a section of
`relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN` over `U`, take the component on `{z}` in
`H_n(N, N ∖ z; k)` of its image under `relativeConeHomologyZeroSheafBoundaryMap`, read through
`orientationSheafIso`, and send it to `H_n(M ∖ p, M ∖ σ; k)` by the inclusion
`TauCeti.IsCollar.boundaryCollarSegmentMap`. The result is the germ of the section at `p`, read in
`H_(n+1)(M, M ∖ p; k)` (`relativeConeHomologyZeroSheafStalkIso`, then
`relativeConeHomologyZeroIsoOfDisjoint`, since `p ∉ N`), followed by the connecting morphism of
the triple `TauCeti.IsCollar.collarSegmentTriple c z`. -/
theorem relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_collarSegment
    (hN : IsTameBoundarySubset n N) (hE : Module.finrank ℝ E = n) {D : Set M}
    {c : D × Ico (0 : ℝ) 1 → M} (hc : IsCollar (Subtype.val : D → M) c) (z : D) (hDN : D ⊆ N)
    (hNσ : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)}) (U : Opens M)
    (hσU : IsCollar.collarSegment c z ⊆ U) :
    haveI := ChartedSpace.locallyCompactSpace E N
    (relativeConeHomologyZeroSheafBoundaryMap k hN hE).hom.app (op U) ≫
        (orientationSheafIso k N).hom.hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal N))).obj U)) ≫
        orientationKSheafKRestrictSingleton k N ⟨z, hDN z.property⟩ _
          (Opens.mem_map.2 (hσU (hc.coe_mem_collarSegment z))) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) {(⟨z, hDN z.property⟩ : N)}) hE) ≫
        TopPair.singularHomologyMap (IsCollar.boundaryCollarSegmentMap hc z hDN hNσ)
          (ModuleCat.of k k) n =
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k) hN).presheaf.germ U
          (c (z, CollarModel.half)) (hσU (IsCollar.apply_half_mem_collarSegment c z)) ≫
        (relativeConeHomologyZeroSheafStalkIso (ModuleCat.of k k) hN _).hom ≫
        (relativeConeHomologyZeroIsoOfDisjoint (ModuleCat.of k k) n (disjoint_singleton_right.2
          (hc.apply_half_notMem_of_inter_collarSegment_subset z hNσ))).hom ≫
        (IsCollar.collarSegmentTriple c z).singularHomologyδ (ModuleCat.of k k) (n + 1) n := by
  have := ChartedSpace.locallyCompactSpace E N
  set σ : Compacts M := ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩
  have hpσ : ({c (z, CollarModel.half)} : Compacts M) ≤ σ :=
    Compacts.singleton_le_iff.2 (IsCollar.apply_half_mem_collarSegment c z)
  have h := relativeConeHomologyZeroSheafBoundaryMap_app_kRestrict_singleton_of_mem k
    hN hE (hDN z.property) U σ hσU (hc.coe_mem_collarSegment z) =≫
      TopPair.singularHomologyMap (IsCollar.boundaryCollarSegmentMap hc z hDN hNσ)
        (ModuleCat.of k k) n
  simp only [Category.assoc] at h
  refine h.trans ?_
  have hS := relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hNσ
  have hcol := relativeConeHomologyZeroδ_collarSegment (ModuleCat.of k k) n hc z hDN hNσ
  rw [relativeConeTripleInnerMap_collarSegment_eq hc z hDN hNσ] at hcol
  rw [localHomologyRestriction_eq_eqToHom _ hS.symm]
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _
    ((Category.assoc _ _ _).trans hcol.symm)))).trans ?_
  rw [germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc,
    ← (relativeConeHomologyZeroKSheaf (ModuleCat.of k k) hN).obj.kRestrict_map U (homOfLE hpσ).op
      hσU, Category.assoc,
    Functor.congr_hom (relativeConeHomologyZeroKSheaf_obj _ hN) (homOfLE hpσ).op]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- the restriction map of the composite `relativeConeKPresheafOf _ ⋙ homologyFunctor _ _ 0` is
  -- `homologyMap` of that of the relative cone, by the definition of `Functor.comp`
  rfl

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
