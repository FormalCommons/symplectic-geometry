/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph

/-!
# Transport of the relative orientation sheaf along a homeomorphism

Let `M` and `N` be Hausdorff spaces charted on the half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, with `f ≠ 0` and `n = dim E`, and let `φ : M → N` be a
homeomorphism. This file transports the orientation sheaf relative to the boundary,
`SymplecticGeometry.orientationRelBoundarySheaf`, along `φ`.

* `SymplecticGeometry.orientationRelBoundarySheafPushforwardIso`: the pushforward along `φ` of the
  relative orientation sheaf of `M` is that of `N`. It is built as
  `SymplecticGeometry.orientationSheafPushforwardIso` is for the orientation sheaf of a manifold
  without boundary: the pushforward of the sheaf of a K-sheaf is the sheaf of the pushforward
  K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), followed by the sheaf of the
  isomorphism `SymplecticGeometry.orientationRelBoundaryKSheafPushforwardIso` between the
  pushforward of the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` and the K-sheaf `K ↦ Hₙ(N, N ∖ K; k)`.
* `SymplecticGeometry.orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict`: on components
  at compact sets, the transported section has at a compact `K ⊆ N` the image under the map
  `Hₙ(M, M ∖ L) → Hₙ(N, N ∖ K)` of `φ` of the component of the section at any compact `L` that
  contains `φ⁻¹(K)`, such as `φ⁻¹(K)` itself.
* `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf_naturality`: the morphisms
  `𝔬_rel ⟶ 𝔬` from the relative orientation sheaf to the orientation sheaf
  (`SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf`) of `M` and of `N` commute
  with the transports along `φ`, `SymplecticGeometry.orientationRelBoundarySheafPushforwardIso`
  and `SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph`.
* `SymplecticGeometry.orientationRelBoundarySheafPushforwardIsoOfHomeomorph`: for
  `φ : M ≃ₜ N`, the same transport with its source written as the pushforward along
  `(TopCat.isoOfHomeo φ).hom`, as in `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`
  and the equivariant structures, with its components lemma
  `SymplecticGeometry.orientationRelBoundarySheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`
  and its naturality
  `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph`, with
  `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`.

The proof of the components lemma follows that of
`SymplecticGeometry.orientationSheafPushforwardIso_hom_app_kRestrict`: both are the case of the
isomorphism of K-sheaves of
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict`. The
naturality is checked on the stalks at the interior points of `N`
(`SymplecticGeometry.orientationSheaf_hom_ext`), read in local homology: there both sides send
the germ at `y` of a section to the image under the map of `φ` of its component at `φ⁻¹(y)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] [ChartedSpace {x : E | 0 ≤ f x} N]
  (hf : f ≠ 0)

/-- For a homeomorphism `φ : M → N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, the pushforward along `φ` of the orientation sheaf of `M` relative to
its boundary is that of `N`, through the maps of local homology that `φ` induces
(`orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict`). -/
def orientationRelBoundarySheafPushforwardIso (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).obj
        (orientationRelBoundarySheaf k M hf) ≅
      orientationRelBoundarySheaf k N hf :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
  (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).mapIso
      (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom φ) hφ.isProperMap).app
      (orientationRelBoundaryKSheaf k M hf) ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.mapIso
      (orientationRelBoundaryKSheafPushforwardIso k hf φ hφ) ≪≫
    eqToIso (orientationRelBoundarySheaf_def k N hf).symm

/-- The isomorphism `orientationRelBoundarySheafPushforwardIso` writes the relative orientation
sheaves as the sheaves of their K-sheaves (`orientationRelBoundarySheaf_def`), identifies the
pushforward along `φ` of the sheaf of a K-sheaf with the sheaf of its pushforward
(`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), and then applies the inverse of the
equivalence of sheaves and K-sheaves on `N` to `orientationRelBoundaryKSheafPushforwardIso`. -/
theorem orientationRelBoundarySheafPushforwardIso_def (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    orientationRelBoundarySheafPushforwardIso k hf φ hφ =
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).mapIso
          (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso (TopCat.ofHom φ)
          hφ.isProperMap).app (orientationRelBoundaryKSheaf k M hf) ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.mapIso
          (orientationRelBoundaryKSheafPushforwardIso k hf φ hφ) ≪≫
        eqToIso (orientationRelBoundarySheaf_def k N hf).symm :=
  (rfl)

/-- For a homeomorphism `φ : M → N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, an open `U ⊆ N`, a compact `K ⊆ U` and a compact `L ⊆ φ⁻¹(U)` that
contains `φ⁻¹(K)`, the isomorphism `orientationRelBoundarySheafPushforwardIso` followed by the
component at `K` is the component at `L` followed by the map `Hₙ(M, M ∖ L; k) → Hₙ(N, N ∖ K; k)`
of `φ`, `n = dim E`. The components are read in `orientationRelBoundaryKSheaf` through
`orientationRelBoundarySheaf_def`. -/
@[reassoc]
theorem orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict (φ : C(M, N))
    (hφ : IsHomeomorph φ) (U : Opens N) (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (TopCat.ofHom φ)).obj U) (hKL : φ ⁻¹' K ⊆ L) :
    (orientationRelBoundarySheafPushforwardIso k hf φ hφ).hom.hom.app (Opposite.op U) ≫
        eqToHom (congrArg (fun F ↦ F.presheaf.obj (Opposite.op U))
          (orientationRelBoundarySheaf_def k N hf)) ≫
        (orientationRelBoundaryKSheaf k N hf).obj.kRestrict U K hK =
      eqToHom (congrArg
          (fun F ↦ F.presheaf.obj (Opposite.op ((Opens.map (TopCat.ofHom φ)).obj U)))
          (orientationRelBoundarySheaf_def k M hf)) ≫
        (orientationRelBoundaryKSheaf k M hf).obj.kRestrict
          ((Opens.map (TopCat.ofHom φ)).obj U) L hL ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ hKL (Module.finrank ℝ E) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
  rw [orientationRelBoundarySheafPushforwardIso_def]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, eqToIso.hom,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, eqToHom_map,
    ObjectProperty.eqToHom_hom, eqToHom_app, Category.assoc]
  -- the `eqToHom`s of `orientationRelBoundarySheaf_def` at the two ends of the isomorphism cancel
  -- those of the statement: their ends agree on unfolding `orientationRelBoundarySheaf`
  refine (eqToHom_comp_iff _ _ _).2 (Eq.trans ?_
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm)
  refine Eq.trans (whisker_eq _ (whisker_eq _
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)))) ?_
  rw [← TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp
      (orientationRelBoundaryKSheaf k N hf) U
      ((orientationRelBoundaryKSheaf k N hf).obj.kRestrict U K hK)]
  have h := TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_comp_map_app_kRestrict
    (TopCat.ofHom φ) hφ.isProperMap (orientationRelBoundaryKSheafPushforwardIso k hf φ hφ).hom U K
    hK L hL hKL
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] at h
  rw [h, TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  refine whisker_eq _ ?_
  rw [orientationRelBoundaryKSheafPushforwardIso_hom_hom,
    TauCeti.localHomologyKPresheafPushforwardIso_hom_app]
  -- `erw`: the restriction map is that of `orientationRelBoundaryKSheaf`, whose K-presheaf is the
  -- local homology K-presheaf only by unfolding it
  erw [TauCeti.localHomologyKPresheaf_map]
  exact TauCeti.localHomologyRestriction_comp_localHomologyMap _ φ _ _ _

/-- **Naturality of `orientationRelBoundarySheafToOrientationSheaf` for transport along a
homeomorphism.** For a homeomorphism `φ : M → N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, the transport `orientationRelBoundarySheafPushforwardIso` of the relative
orientation sheaves followed by the morphism `𝔬_rel ⟶ 𝔬_N` of `N` is the pushforward along `φ` of
the morphism `𝔬_rel ⟶ 𝔬_M` of `M` followed by the transport
`orientationSheafPushforwardIsoOfIsHomeomorph` of the orientation sheaves, for the half-space model
on both sides. -/
@[reassoc]
theorem orientationRelBoundarySheafToOrientationSheaf_naturality
    (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    (orientationRelBoundarySheafPushforwardIso k hf φ hφ).hom ≫
        orientationRelBoundarySheafToOrientationSheaf k N hf =
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).map
          (orientationRelBoundarySheafToOrientationSheaf k M hf) ≫
        (orientationSheafPushforwardIsoOfIsHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) φ hφ).hom := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
  -- both sides are morphisms into the orientation sheaf of `N`: compare them on the stalks at the
  -- interior points, read in local homology, on germs
  refine orientationSheaf_hom_ext k N _ fun y ↦ ?_
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N _ y).hom]
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hy ↦ ?_
  -- the interior point `p` of `M` that `φ` sends to `y`
  let p : (f.halfSpaceModelWithCorners hf).interior M :=
    ⟨(hφ.homeomorph φ).symm y,
      ((hφ.homeomorph φ).isLocalHomeomorph.mem_modelWithCorners_interior_iff _ _ rfl _).1
        (by rw [Homeomorph.apply_symm_apply]; exact y.property)⟩
  have hp : φ p = y := (hφ.homeomorph φ).apply_symm_apply y
  have hpW : p.val ∈ (Opens.map (TopCat.ofHom φ)).obj W :=
    Opens.mem_map.2 (by simpa [hp] using hy)
  have hKL : φ ⁻¹' ({y.val} : Set N) ⊆ ({p.val} : Set M) := fun x hx ↦
    hφ.injective ((Set.mem_singleton_iff.1 hx).trans hp.symm)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf_comp_hom,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    orientationSheafPushforwardIsoOfIsHomeomorph_hom_app_germ_comp_localHomologyMap k _ _ φ hφ W p
      hpW y hp hy y.property]
  -- the left side is the component at `{y}` of the transported section, that is, the map of
  -- local homology of `φ` applied to the component at `{p}`
  refine (whisker_eq _ ((germ_orientationRelBoundarySheafStalkIso_hom k N hf y.val W hy).trans
    (eqToHom_orientationRelBoundarySheaf_presheaf_comp_kRestrict k N hf W {y.val} _))).trans
    ((orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict k hf φ hφ W {y.val}
      (Set.singleton_subset_iff.2 hy) {p.val} (Set.singleton_subset_iff.2 hpW) hKL).trans ?_)
  -- so is the right side, by the stalk map of `𝔬_rel ⟶ 𝔬_M` at `p`
  refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_assoc _ _ hpW
      (orientationRelBoundarySheafToOrientationSheaf k M hf).hom _)
  refine Eq.symm ((whisker_eq _
    (stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf_comp_hom_assoc k M hf p
      _)).trans ?_)
  exact (germ_orientationRelBoundarySheafStalkIso_hom_assoc k M hf p.val _ hpW _).trans
    (eqToHom_orientationRelBoundarySheaf_presheaf_comp_kRestrict_assoc k M hf _ {p.val} _ _)

/-- For a homeomorphism `φ : M ≃ₜ N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, the transport `orientationRelBoundarySheafPushforwardIso` of the relative
orientation sheaf along `φ`, with its source written as the pushforward along
`(TopCat.isoOfHomeo φ).hom`, as in `orientationSheafPushforwardIsoOfHomeomorph` and the
equivariant structures. -/
def orientationRelBoundarySheafPushforwardIsoOfHomeomorph (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj
        (orientationRelBoundarySheaf k M hf) ≅
      orientationRelBoundarySheaf k N hf :=
  orientationRelBoundarySheafPushforwardIso k hf φ.toContinuousMap φ.isHomeomorph

/-- `orientationRelBoundarySheafPushforwardIsoOfHomeomorph` is
`orientationRelBoundarySheafPushforwardIso` for the underlying continuous map. -/
theorem orientationRelBoundarySheafPushforwardIsoOfHomeomorph_def (φ : M ≃ₜ N) :
    orientationRelBoundarySheafPushforwardIsoOfHomeomorph k hf φ =
      orientationRelBoundarySheafPushforwardIso k hf φ.toContinuousMap φ.isHomeomorph :=
  (rfl)

/-- `orientationRelBoundarySheafPushforwardIsoOfHomeomorph` is
`orientationRelBoundarySheafPushforwardIso` for the underlying continuous map, preceded by the
identification `TopCat.Sheaf.pushforwardEq` of the pushforwards along `(TopCat.isoOfHomeo φ).hom`
and `TopCat.ofHom φ.toContinuousMap` (`TopCat.isoOfHomeo_hom`). Unlike
`orientationRelBoundarySheafPushforwardIsoOfHomeomorph_def`, both sides are morphisms between the
same sheaves without unfolding `TopCat.isoOfHomeo`. -/
theorem orientationRelBoundarySheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp
    (φ : M ≃ₜ N) :
    (orientationRelBoundarySheafPushforwardIsoOfHomeomorph k hf φ).hom =
      (TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationRelBoundarySheaf k M hf) ≫
        (orientationRelBoundarySheafPushforwardIso k hf φ.toContinuousMap φ.isHomeomorph).hom := by
  rw [TopCat.Sheaf.pushforwardEq_hom_app, orientationRelBoundarySheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: the `eqToHom` is between the pushforwards along `(TopCat.isoOfHomeo φ).hom` and
  -- `TopCat.ofHom φ.toContinuousMap`, which are equal by unfolding, so it is an identity; this
  -- lemma states that equality once, so that its uses need no unfolding
  exact (Category.id_comp _).symm

/-- For a homeomorphism `φ : M ≃ₜ N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, an open `U ⊆ N`, a compact `K ⊆ U` and a compact `L ⊆ φ⁻¹(U)` that
contains `φ⁻¹(K)`, the isomorphism `orientationRelBoundarySheafPushforwardIsoOfHomeomorph`
followed by the component at `K` is the component at `L` followed by the map
`Hₙ(M, M ∖ L; k) → Hₙ(N, N ∖ K; k)` of `φ`, `n = dim E`. The components are read in
`orientationRelBoundaryKSheaf` through `orientationRelBoundarySheaf_def`. -/
@[reassoc]
theorem orientationRelBoundarySheafPushforwardIsoOfHomeomorph_hom_app_kRestrict (φ : M ≃ₜ N)
    (U : Opens N) (K : Compacts N) (hK : (K : Set N) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆
      (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U)
    (hKL : φ ⁻¹' K ⊆ L) :
    (orientationRelBoundarySheafPushforwardIsoOfHomeomorph k hf φ).hom.hom.app (Opposite.op U) ≫
        eqToHom (congrArg (fun F ↦ F.presheaf.obj (Opposite.op U))
          (orientationRelBoundarySheaf_def k N hf)) ≫
        (orientationRelBoundaryKSheaf k N hf).obj.kRestrict U K hK =
      eqToHom (congrArg
          (fun F ↦ F.presheaf.obj (Opposite.op
            ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U)))
          (orientationRelBoundarySheaf_def k M hf)) ≫
        (orientationRelBoundaryKSheaf k M hf).obj.kRestrict
          ((Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).obj U) L
          hL ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) φ.toContinuousMap hKL
          (Module.finrank ℝ E) := by
  rw [orientationRelBoundarySheafPushforwardIsoOfHomeomorph_def]
  -- `exact`: the preimages of `U` under `(TopCat.isoOfHomeo φ).hom` and
  -- `TopCat.ofHom φ.toContinuousMap` agree by unfolding `TopCat.isoOfHomeo`, and the proof
  -- `φ.isHomeomorph` has the type `IsHomeomorph φ.toContinuousMap` by unfolding the coercion; this
  -- lemma states the components once, so that its uses need no unfolding
  exact orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict k hf φ.toContinuousMap
    φ.isHomeomorph U K hK L hL hKL

/-- **Naturality of `orientationRelBoundarySheafToOrientationSheaf` for a `Homeomorph`.** For
`φ : M ≃ₜ N`, the transport `orientationRelBoundarySheafPushforwardIsoOfHomeomorph` of the
relative orientation sheaves followed by the morphism `𝔬_rel ⟶ 𝔬_N` of `N` is the pushforward
along `(TopCat.isoOfHomeo φ).hom` of the morphism `𝔬_rel ⟶ 𝔬_M` of `M` followed by the transport
`orientationSheafPushforwardIsoOfHomeomorph` of the orientation sheaves, for the half-space model
on both sides. -/
@[reassoc]
theorem orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph
    (φ : M ≃ₜ N) :
    (orientationRelBoundarySheafPushforwardIsoOfHomeomorph k hf φ).hom ≫
        orientationRelBoundarySheafToOrientationSheaf k N hf =
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).map
          (orientationRelBoundarySheafToOrientationSheaf k M hf) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k (f.halfSpaceModelWithCorners hf)
          (f.halfSpaceModelWithCorners hf) φ).hom := by
  rw [orientationRelBoundarySheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    Category.assoc]
  refine (whisker_eq _ (orientationRelBoundarySheafToOrientationSheaf_naturality k hf
    φ.toContinuousMap φ.isHomeomorph)).trans ?_
  rw [orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((TopCat.Sheaf.pushforwardEq _ _).hom.naturality _).symm

end SymplecticGeometry

end
