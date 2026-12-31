/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ExtensionByZero
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelBoundaryHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant.ExtensionByZero

/-!
# The equivariant structure of the relative orientation sheaf

Let `M` be a Hausdorff space charted on the closed half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, `f ≠ 0`, and let a group `G` act on `M` by
homeomorphisms through `ρ : G →* (M ≃ₜ M)`. Every homeomorphism of `M` maps the interior `M°`
into itself (`Homeomorph.mapsTo_interiorOpens`), so the equivariant structure
of the orientation sheaf `𝔬_M` (`SymplecticGeometry.orientationSheafEquivariantStructure`) induces
one on the extension by zero `j_! j^* 𝔬_M` from `M°`
(`SymplecticGeometry.extendByZeroOrientationSheafEquivariantStructure`, an instance of
`SymplecticGeometry.EquivariantStructure.extendByZeroRestrict`).

The relative orientation sheaf `SymplecticGeometry.orientationRelBoundarySheaf k M hf` is
isomorphic to `j_! j^* 𝔬_M` (`SymplecticGeometry.orientationRelBoundarySheafIso`). Transporting
the structure along this isomorphism with `SymplecticGeometry.EquivariantStructure.ofMono` gives
the `G`-equivariant structure
`SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure` on the relative orientation
sheaf. Its isomorphism of `g` is the pushforward along `ρ g` of the isomorphism with
`j_! j^* 𝔬_M`, followed by the isomorphism of `g` on `j_! j^* 𝔬_M` and by the inverse of the
isomorphism (`SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure_iso_hom`). It is
the only structure for which `orientationRelBoundarySheafIso` is equivariant
(`SymplecticGeometry.isHom_orientationRelBoundarySheafIso_hom`,
`SymplecticGeometry.eq_orientationRelBoundarySheafEquivariantStructure_of_isHom`).

The isomorphism of `g` is also the transport
`SymplecticGeometry.orientationRelBoundarySheafPushforwardIso` of the relative orientation sheaf
along the homeomorphism `ρ g`
(`SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure_iso_hom_eq_pushforwardIso`).
Both are followed by the morphism `𝔬_rel ⟶ 𝔬_M`, a monomorphism, to the same morphism: the
pushforward of `𝔬_rel ⟶ 𝔬_M` followed by the isomorphism of `g` of `𝔬_M`
(`SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph`). So
on components at a compact `K`, possibly meeting the boundary, `g` sends the component of a
section at `(ρ g)⁻¹(K)` to its image under the map `Hₙ(M, M ∖ (ρ g)⁻¹(K)) → Hₙ(M, M ∖ K)` of
local homology of `ρ g`, `n = dim E`
(`SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure_iso_hom_app_kRestrict`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Appendix A on equivariant sheaves.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Manifold Opposite
open TopCat (actionHom)

universe w

/-- A homeomorphism of a space charted with corners on a finite-dimensional space maps the
interior into itself. -/
theorem Homeomorph.mapsTo_interiorOpens {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (φ : N ≃ₜ N) : Set.MapsTo φ (I.interiorOpens N) (I.interiorOpens N) :=
  φ.isLocalHomeomorph.mapsTo_modelWithCorners_interior I I rfl

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0)
  {G : Type*} [Group G] (ρ : G →* (M ≃ₜ M))

/-- The `G`-equivariant structure on the extension by zero `j_! j^* 𝔬_M` of the restriction of the
orientation sheaf `𝔬_M` to the interior `M°`, `j : M° → M` the inclusion, for `M` charted on the
half-space `{x | 0 ≤ f x}`, `f ≠ 0`, and an action `ρ` of a group `G` on `M` by homeomorphisms:
the structure `EquivariantStructure.extendByZeroRestrict` induced by the structure
`orientationSheafEquivariantStructure` of `𝔬_M`, as every `ρ g` maps `M°` into itself
(`Homeomorph.mapsTo_interiorOpens`). -/
def extendByZeroOrientationSheafEquivariantStructure :
    EquivariantStructure (Y := TopCat.of M) ρ
      ((TopCat.Sheaf.extendByZeroRestrictFunctor
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf))).obj
        ((f.halfSpaceModelWithCorners hf).interiorOpens M)) :=
  (orientationSheafEquivariantStructure k (f.halfSpaceModelWithCorners hf) ρ).extendByZeroRestrict
    ((f.halfSpaceModelWithCorners hf).interiorOpens M)
    fun g ↦ (ρ g).mapsTo_interiorOpens (f.halfSpaceModelWithCorners hf)

/-- The structure `extendByZeroOrientationSheafEquivariantStructure` is the structure
`EquivariantStructure.extendByZeroRestrict` induced on `j_! j^* 𝔬_M` by the structure
`orientationSheafEquivariantStructure` of `𝔬_M`. -/
theorem extendByZeroOrientationSheafEquivariantStructure_def :
    extendByZeroOrientationSheafEquivariantStructure k M hf ρ =
      (orientationSheafEquivariantStructure k (f.halfSpaceModelWithCorners hf)
        ρ).extendByZeroRestrict ((f.halfSpaceModelWithCorners hf).interiorOpens M)
        fun g ↦ (ρ g).mapsTo_interiorOpens (f.halfSpaceModelWithCorners hf) :=
  (rfl)

/-- **The equivariant structure of the relative orientation sheaf.** For `M` charted on the
half-space `{x | 0 ≤ f x}`, `f ≠ 0`, and an action `ρ` of a group `G` on `M` by homeomorphisms,
the `G`-equivariant structure on the orientation sheaf of `M` relative to its boundary obtained
by transporting the structure `extendByZeroOrientationSheafEquivariantStructure` of
`j_! j^* 𝔬_M` along the isomorphism `orientationRelBoundarySheafIso`, `j` the inclusion of the
interior and `𝔬_M` the orientation sheaf. -/
def orientationRelBoundarySheafEquivariantStructure :
    EquivariantStructure (Y := TopCat.of M) ρ (orientationRelBoundarySheaf k M hf) :=
  EquivariantStructure.ofMono (extendByZeroOrientationSheafEquivariantStructure k M hf ρ)
    (orientationRelBoundarySheafIso k M hf).hom (hc := fun _ ↦ inferInstance)
    (fun g ↦ (TopCat.Presheaf.pushforward _ (actionHom (Y := TopCat.of M) ρ g)).map
        (orientationRelBoundarySheafIso k M hf).hom.hom ≫
      ((extendByZeroOrientationSheafEquivariantStructure k M hf ρ).iso g).hom ≫
      (orientationRelBoundarySheafIso k M hf).inv.hom)
    fun g ↦ by
      rw [Category.assoc, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
        Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]

/-- The isomorphism of `g` of the equivariant structure of the relative orientation sheaf is the
pushforward along `ρ g` of the isomorphism `orientationRelBoundarySheafIso` with `j_! j^* 𝔬_M`,
followed by the isomorphism of `g` of the structure
`extendByZeroOrientationSheafEquivariantStructure` on `j_! j^* 𝔬_M`, followed by the inverse of
`orientationRelBoundarySheafIso`. -/
theorem orientationRelBoundarySheafEquivariantStructure_iso_hom (g : G) :
    ((orientationRelBoundarySheafEquivariantStructure k M hf ρ).iso g).hom =
      (TopCat.Presheaf.pushforward _ (actionHom (Y := TopCat.of M) ρ g)).map
          (orientationRelBoundarySheafIso k M hf).hom.hom ≫
        ((extendByZeroOrientationSheafEquivariantStructure k M hf ρ).iso g).hom ≫
        (orientationRelBoundarySheafIso k M hf).inv.hom := by
  rw [orientationRelBoundarySheafEquivariantStructure, EquivariantStructure.ofMono_iso_hom]

/-- On sections over an open `V`, the isomorphism of `g` of the equivariant structure of the
relative orientation sheaf, which maps sections over `ρ(g)⁻¹ V` to sections over `V`, is the
isomorphism `orientationRelBoundarySheafIso` over `ρ(g)⁻¹ V`, followed by the isomorphism of `g`
over `V` of the structure `extendByZeroOrientationSheafEquivariantStructure` on `j_! j^* 𝔬_M`,
followed by the inverse of `orientationRelBoundarySheafIso` over `V`. -/
theorem orientationRelBoundarySheafEquivariantStructure_iso_hom_app (g : G) (V : Opens M) :
    ((orientationRelBoundarySheafEquivariantStructure k M hf ρ).iso g).hom.app (op V) =
      (orientationRelBoundarySheafIso k M hf).hom.hom.app
          (op ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V)) ≫
        ((extendByZeroOrientationSheafEquivariantStructure k M hf ρ).iso g).hom.app (op V) ≫
        (orientationRelBoundarySheafIso k M hf).inv.hom.app (op V) := by
  rw [orientationRelBoundarySheafEquivariantStructure_iso_hom, NatTrans.comp_app,
    NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app]

/-- The isomorphism `orientationRelBoundarySheafIso` from the relative orientation sheaf to
`j_! j^* 𝔬_M` is equivariant, from the structure
`orientationRelBoundarySheafEquivariantStructure` to the structure
`extendByZeroOrientationSheafEquivariantStructure`. -/
theorem isHom_orientationRelBoundarySheafIso_hom :
    EquivariantStructure.IsHom (orientationRelBoundarySheafEquivariantStructure k M hf ρ)
      (extendByZeroOrientationSheafEquivariantStructure k M hf ρ)
      (orientationRelBoundarySheafIso k M hf).hom :=
  EquivariantStructure.isHom_ofMono _ _ (hc := fun _ ↦ inferInstance) _ _

/-- A `G`-equivariant structure on the relative orientation sheaf for which the isomorphism
`orientationRelBoundarySheafIso` with `j_! j^* 𝔬_M` is equivariant, to the structure
`extendByZeroOrientationSheafEquivariantStructure`, is the structure
`orientationRelBoundarySheafEquivariantStructure`. -/
theorem eq_orientationRelBoundarySheafEquivariantStructure_of_isHom
    {e : EquivariantStructure (Y := TopCat.of M) ρ (orientationRelBoundarySheaf k M hf)}
    (h : EquivariantStructure.IsHom e (extendByZeroOrientationSheafEquivariantStructure k M hf ρ)
      (orientationRelBoundarySheafIso k M hf).hom) :
    e = orientationRelBoundarySheafEquivariantStructure k M hf ρ :=
  EquivariantStructure.eq_ofMono_of_isHom _ _ (hc := fun _ ↦ inferInstance) _ _ h

/-- **The equivariant structure of the relative orientation sheaf is the transport along the
action.** The isomorphism of `g` of `orientationRelBoundarySheafEquivariantStructure` is the
transport `orientationRelBoundarySheafPushforwardIso` of the relative orientation sheaf along the
homeomorphism `ρ g`, preceded by the identification `TopCat.Sheaf.pushforwardEq` of the
pushforwards along `TopCat.actionHom ρ g = (TopCat.isoOfHomeo (ρ g)).hom` and along
`TopCat.ofHom (ρ g).toContinuousMap`. -/
theorem orientationRelBoundarySheafEquivariantStructure_iso_hom_eq_pushforwardIso (g : G) :
    ((orientationRelBoundarySheafEquivariantStructure k M hf ρ).iso g).hom =
      ((TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of M) (ρ g))).hom.app
          (orientationRelBoundarySheaf k M hf) ≫
        (orientationRelBoundarySheafPushforwardIso k hf (ρ g).toContinuousMap
          (ρ g).isHomeomorph).hom).hom := by
  -- the morphism `𝔬_rel ⟶ 𝔬_M` is a monomorphism of presheaves: an isomorphism followed by the
  -- counit `j_! j^* 𝔬_M ⟶ 𝔬_M`, and both sides followed by it are the pushforward of
  -- `𝔬_rel ⟶ 𝔬_M` followed by the isomorphism of `g` of the orientation sheaf
  have : Mono (orientationRelBoundarySheafToOrientationSheaf k M hf).hom := by
    rw [orientationRelBoundarySheafToOrientationSheaf_def,
      ObjectProperty.FullSubcategory.comp_hom]
    infer_instance
  -- `refine` and `exact`, not `rw`: the right side has the proof `(ρ g).isHomeomorph`, whose
  -- type is `IsHomeomorph (ρ g).toContinuousMap` only on unfolding the coercion, so `rw` cannot
  -- match terms that contain it
  refine (cancel_mono (orientationRelBoundarySheafToOrientationSheaf k M hf).hom).1 ?_
  have h : ((orientationRelBoundarySheafEquivariantStructure k M hf ρ).iso g).hom ≫
      (orientationRelBoundarySheafToOrientationSheaf k M hf).hom =
        (TopCat.Presheaf.pushforward _ (actionHom (Y := TopCat.of M) ρ g)).map
            (orientationRelBoundarySheafToOrientationSheaf k M hf).hom ≫
          (orientationSheafPushforwardIsoOfHomeomorph k (f.halfSpaceModelWithCorners hf)
            (f.halfSpaceModelWithCorners hf) (ρ g)).hom.hom := by
    rw [orientationRelBoundarySheafEquivariantStructure_iso_hom,
      orientationRelBoundarySheafToOrientationSheaf_def, ObjectProperty.FullSubcategory.comp_hom,
      Category.assoc, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom_assoc,
      Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp,
      extendByZeroOrientationSheafEquivariantStructure_def,
      EquivariantStructure.extendByZeroRestrict_iso_hom_comp_counit,
      orientationSheafEquivariantStructure_iso, Functor.mapIso_hom]
    -- `exact`: `TopCat.Sheaf.forget` maps a morphism of sheaves to its underlying morphism of
    -- presheaves by definition, and the pushforward of sheaves is that of presheaves
    exact (Functor.map_comp_assoc _ _ _ _).symm
  have h2 := orientationRelBoundarySheafToOrientationSheaf_naturality_homeomorph k hf (ρ g)
  exact h.trans (congrArg InducedCategory.Hom.hom ((Category.assoc _ _ _).trans h2)).symm

/-- **The action of the equivariant structure of the relative orientation sheaf on components
at compact sets.** For `g : G`, an open `V ⊆ M`, a compact `K ⊆ V` and a compact
`L ⊆ (ρ g)⁻¹(V)` that contains `(ρ g)⁻¹(K)`, such as `(ρ g)⁻¹(K)` itself, the isomorphism of `g`
of `orientationRelBoundarySheafEquivariantStructure` over `V`, which maps sections over
`(ρ g)⁻¹(V)` to sections over `V`, followed by the component at `K`, is the component at `L`
followed by the map `Hₙ(M, M ∖ L; k) → Hₙ(M, M ∖ K; k)` of local homology of `ρ g`,
`n = dim E`. The components are read in `orientationRelBoundaryKSheaf` through
`orientationRelBoundarySheaf_def`. -/
@[reassoc]
theorem orientationRelBoundarySheafEquivariantStructure_iso_hom_app_kRestrict (g : G)
    (V : Opens M) (K : Compacts M) (hK : (K : Set M) ⊆ V) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V)
    (hKL : ρ g ⁻¹' K ⊆ L) :
    ((orientationRelBoundarySheafEquivariantStructure k M hf ρ).iso g).hom.app (op V) ≫
        eqToHom (congrArg (fun F ↦ F.presheaf.obj (op V))
          (orientationRelBoundarySheaf_def k M hf)) ≫
        (orientationRelBoundaryKSheaf k M hf).obj.kRestrict V K hK =
      eqToHom (congrArg
          (fun F ↦ F.presheaf.obj (op ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V)))
          (orientationRelBoundarySheaf_def k M hf)) ≫
        (orientationRelBoundaryKSheaf k M hf).obj.kRestrict
          ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V) L hL ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) (ρ g).toContinuousMap hKL
          (Module.finrank ℝ E) := by
  -- `refine` and `exact`, not `rw`, for the reason given in the proof of
  -- `orientationRelBoundarySheafEquivariantStructure_iso_hom_eq_pushforwardIso`; the components of
  -- a composite of morphisms of sheaves are the composites of the components by definition
  have h := NatTrans.congr_app
    (orientationRelBoundarySheafEquivariantStructure_iso_hom_eq_pushforwardIso k M hf ρ g) (op V)
  refine (eq_whisker h _).trans ((Category.assoc _ _ _).trans ((whisker_eq _
    (orientationRelBoundarySheafPushforwardIso_hom_app_kRestrict k hf _ _ V K hK L hL
      hKL)).trans ?_))
  -- the identification of the two pushforwards is an `eqToHom` on sections over `V`
  have hA := congrArg (fun φ ↦ φ.hom.app (op V)) (TopCat.Sheaf.pushforwardEq_hom_app
    (C := ModuleCat.{w} k) (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of M) (ρ g))
    (orientationRelBoundarySheaf k M hf))
  simp only [ObjectProperty.eqToHom_hom, eqToHom_app] at hA
  exact (eq_whisker hA _).trans (eqToHom_trans_assoc _ _ _)

end SymplecticGeometry

end
