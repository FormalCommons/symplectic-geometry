/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic

/-!
# Transport of the relative orientation sheaf along a homeomorphism

Let `M` and `N` be Hausdorff spaces charted on the half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, with `f ≠ 0` and `n = dim E`, and let `φ : M → N` be a
homeomorphism. This file transports the orientation sheaf relative to the boundary,
`SymplecticGeometry.orientationRelBoundarySheaf`, along `φ`.

* `SymplecticGeometry.orientationRelBoundaryKSheafPushforwardIso`: the pushforward along `φ` of
  the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` is the K-sheaf `K ↦ Hₙ(N, N ∖ K; k)`, through the maps of
  local homology that `φ` induces (`TauCeti.localHomologyKPresheafPushforwardIso`).
* `SymplecticGeometry.orientationRelBoundarySheafPushforwardIso`: the pushforward along `φ` of the
  relative orientation sheaf of `M` is that of `N`. It is built as
  `SymplecticGeometry.orientationSheafPushforwardIso` is for the orientation sheaf of a manifold
  without boundary: the pushforward of the sheaf of a K-sheaf is the sheaf of the pushforward
  K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`), followed by the sheaf of the
  isomorphism of K-sheaves above.
* `SymplecticGeometry.orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict`: on components
  at compact sets, the transported section has at a compact `K ⊆ N` the image under the map
  `Hₙ(M, M ∖ L) → Hₙ(N, N ∖ K)` of `φ` of the component of the section at any compact `L` that
  contains `φ⁻¹(K)`, such as `φ⁻¹(K)` itself.

The proof of the last lemma follows that of
`SymplecticGeometry.orientationSheafPushforwardIso_hom_app_kRestrict`.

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
`{x | 0 ≤ f x}`, `f ≠ 0`, the pushforward along `φ` of the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)`,
`n = dim E`, is the K-sheaf `K ↦ Hₙ(N, N ∖ K; k)`: at a compact `K ⊆ N` it is the map
`Hₙ(M, M ∖ φ⁻¹(K); k) → Hₙ(N, N ∖ K; k)` that `φ` induces. -/
def orientationRelBoundaryKSheafPushforwardIso (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
    (TopCat.KSheaf.pushforward (TopCat.ofHom φ) hφ.isProperMap).obj
        (orientationRelBoundaryKSheaf k M hf) ≅
      orientationRelBoundaryKSheaf k N hf :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
  ObjectProperty.isoMk _
    (TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) φ hφ (Module.finrank ℝ E))

/-- The morphism of K-presheaves underlying `orientationRelBoundaryKSheafPushforwardIso` is
`TauCeti.localHomologyKPresheafPushforwardIso` in the dimension of `E`. -/
theorem orientationRelBoundaryKSheafPushforwardIso_hom_hom (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
    (orientationRelBoundaryKSheafPushforwardIso k hf φ hφ).hom.hom =
      (TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) φ hφ
        (Module.finrank ℝ E)).hom :=
  (rfl)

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
      ((orientationRelBoundaryKSheaf k N hf).obj.kRestrict U K hK),
    TopCat.sheafEquivKSheaf_inverse_map_hom_app_comp_kRestrict,
    TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app_app_kRestrict_assoc,
    TopCat.Sheaf.eqToHom_pushforward_obj_obj_obj_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  rw [← TopCat.KPresheaf.kRestrict_map _ _
    (homOfLE (show Compacts.properPreimage hφ.isProperMap K ≤ L from hKL)).op hL]
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  rw [orientationRelBoundaryKSheafPushforwardIso_hom_hom,
    TauCeti.localHomologyKPresheafPushforwardIso_hom_app]
  -- `erw`: the restriction map is that of `orientationRelBoundaryKSheaf`, whose K-presheaf is the
  -- local homology K-presheaf only by unfolding it
  erw [TauCeti.localHomologyKPresheaf_map]
  exact TauCeti.localHomologyRestriction_comp_localHomologyMap _ φ _ _ _

end SymplecticGeometry

end
