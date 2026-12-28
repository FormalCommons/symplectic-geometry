/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Transport
import SymplecticGeometry.Topology.Sheaves.Equivariant.BaseChange

/-!
# Equivariance of the slice isomorphism for a group acting linearly in the normal coordinate

Let `ν : T → F` be a normal coordinate of the slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`),
with `C` charted by `SymplecticGeometry.IsNormalCoordinate.chartedSpace`, and write `i : C → T` for
the inclusion and `Λ = k ⊗ o_F`. Let a group `G` act on `T` by homeomorphisms `ρ` that map `C` into
itself, and linearly on `F` by a representation `τ` for which `ν` is equivariant:
`ν (ρ g y) = τ g (ν y)`. Then `G` acts on both sides of the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`,
`Hom(Λ, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I'`: on the source through the
restriction to `C` of the equivariant structure of the orientation sheaf of `T`, twisted by the
action of `G` on `Λ` through the orientation representation of `τ`; on the target through the
equivariant structure of the orientation sheaf of `C` for the restricted action. This file shows
that the slice isomorphism is equivariant for these structures
(`SymplecticGeometry.IsNormalCoordinate.isHom_sliceOrientationSheafIso_hom`).

The proof reads, for each `g`, the isomorphisms of `g` of both structures through
`pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfIsHomeomorph`,
the case of the single homeomorphism `ρ g` with `L = τ g`. On the source, the isomorphism of `g` of
the restriction is the inverse of the base change isomorphism followed by the pullback of the
transport along `ρ g` (`SymplecticGeometry.EquivariantStructure.restrict_iso_hom`), and `g⁻¹` acts
on `Λ` as the inverse of the base change of Tau Ceti's `LinearEquiv.orientationModuleEquiv` along
`τ g` (`Representation.baseChange_orientation_inv_eq_symm`); the isomorphism of `g` of the twist is
read as a morphism of sheaves through `SymplecticGeometry.EquivariantStructure.homMk_twistIso_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  compatibility of the isomorphisms of the virtual orientation sheaf with the footprint maps `ψ_IJ`,
  which needs a comparison of the orientation sheaf of the zero set of `s_(J∖I)` in `X_J^reg` over
  `X_I^reg`, a slice, with that of `X_J^reg` twisted by the orientation line of `E_(J∖I)`, here for
  a general slice, and the equivariance of those isomorphisms) and Definition A.6.2 (the orientation
  sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

variable (k : Type w) [CommRing k]

/-- **The slice isomorphism is equivariant for a group acting linearly in the normal coordinate.**
Let a group `G` act on `T` through `ρ`, with each `ρ g` mapping `C` into itself, and on `F`
through a real representation `τ` with `ν (ρ g y) = τ g (ν y)`. Then the slice isomorphism
`Hom(k ⊗ o_F, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I'` is equivariant from the
restriction to `C` of the equivariant structure of `orientationSheaf k T I`, twisted by the action
of `G` on `k ⊗ o_F` through the orientation representation of `τ`, to the equivariant structure
of `orientationSheaf k C I'` for the action of `G` restricted to `C`. -/
theorem isHom_sliceOrientationSheafIso_hom {G : Type*} [Group G]
    (h : IsNormalCoordinate I I' ν C) (ρ : G →* (T ≃ₜ T)) (hC : ∀ g, MapsTo (ρ g) C C)
    (τ : Representation ℝ G F) (hν : ∀ g y, ν (ρ g y) = τ g (ν y)) :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      (((orientationSheafEquivariantStructure k I ρ).restrict C hC).twist
        ((Representation.orientation τ).baseChange k))
      (orientationSheafEquivariantStructure k I'
        (TopCat.restrictAction (Y := TopCat.of T) ρ C hC))
      (h.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  have hC' : ∀ g y, ρ g y ∈ C ↔ y ∈ C := fun g y ↦
    ⟨fun hy ↦ by simpa using hC g⁻¹ hy, fun hy ↦ hC g hy⟩
  refine ⟨fun g ↦ ?_⟩
  have key := congrArg (fun φ ↦ φ.hom)
    (h.pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfIsHomeomorph
      k (ρ g) (hC' g) (τ.toContinuousLinearEquiv g)
      fun y ↦ (hν g y).trans (τ.toContinuousLinearEquiv_apply g _).symm)
  rw [EquivariantStructure.twist_iso, orientationSheafEquivariantStructure_iso]
  have hf := TopCat.ofHom_subtypeVal_restrictAction (Y := TopCat.of T) ρ C hC
  have sq := (TopCat.actionHom_comp_eq_comp_actionHom _ hf g).symm
  -- the isomorphism of `g` of the orientation sheaf is the transport along `ρ g`, as a morphism
  -- of sheaves through `homMk`
  have hT : ObjectProperty.homMk ((orientationSheafEquivariantStructure k I ρ).iso g).hom =
        (orientationSheafPushforwardIsoOfIsHomeomorph k I I (ρ g).toContinuousMap
          (ρ g).isHomeomorph).hom := by
    rw [orientationSheafEquivariantStructure_iso, Functor.mapIso_hom]
    rfl
  -- the action of `g` on the restriction, through the base change isomorphism
  have hR := (orientationSheafEquivariantStructure k I ρ).restrict_iso_hom C hC g sq
  rw [hT] at hR
  -- the isomorphism of `g` of the twisted structure, in the form of the transport lemma
  have hA : (((orientationSheafEquivariantStructure k I ρ).restrict C hC).twistIso
        ((Representation.orientation τ).baseChange k) g).hom =
      ((Functor.sheafPushforwardContinuousCompSheafComposeIso
          (Opens.map (TopCat.actionHom (TopCat.restrictAction (Y := TopCat.of T) ρ C hC) g))
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I)) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C)) (i := TopCat.actionHom ρ g)
          (i' := TopCat.actionHom (TopCat.restrictAction (Y := TopCat.of T) ρ C hC) g)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal C))
          sq (ρ g).isInducing
          ((TopCat.restrictAction (Y := TopCat.of T) ρ C hC) g).isInducing
          ((TopCat.restrictAction (Y := TopCat.of T) ρ C hC) g).surjective).inv.app
            (orientationSheaf k T I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).map
          (orientationSheafPushforwardIsoOfIsHomeomorph k I I (ρ g).toContinuousMap
            (ρ g).isHomeomorph).hom) ≫
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((τ.toContinuousLinearEquiv g).toLinearEquiv.orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T I))).hom := by
    refine congrArg (fun φ ↦ φ.hom)
      (((orientationSheafEquivariantStructure k I ρ).restrict C hC).homMk_twistIso_hom
        ((Representation.orientation τ).baseChange k) g |>.trans ?_)
    -- `hA` still states the first factor as the raw component, which `homMk_twistIso_hom` now
    -- writes through `TopCat.Sheaf.pushforwardSheafComposeIso`
    rw [Representation.baseChange_orientation_inv_eq_symm,
      TopCat.Sheaf.pushforwardSheafComposeIso_inv]
    -- `hR` is the isomorphism of `g` of the restriction, as a morphism of sheaves
    congr 1
    exact eq_whisker (Functor.congr_map _ (InducedCategory.hom_ext hR)) _
  rw [hA]
  clear hA hR
  -- the restriction of `ρ g` to `C` agrees with `(ρ g).subtype`, the map of the transport lemma;
  -- `sq` is reverted so that the restriction can be generalized in its type too
  have hφ : ∀ x, (TopCat.restrictAction (Y := TopCat.of T) ρ C hC g x : T) = ρ g x :=
    TopCat.restrictAction_apply_coe (Y := TopCat.of T) ρ C hC g
  revert sq hφ
  delta TopCat.actionHom
  generalize TopCat.restrictAction (Y := TopCat.of T) ρ C hC g = φC
  intro sq hφ
  obtain rfl : φC = (ρ g).subtype (fun y ↦ (hC' g y).symm) :=
    Homeomorph.ext fun x ↦ Subtype.ext (hφ x)
  -- the two sides are those of `key`, up to the components of composites of morphisms of sheaves
  exact key

end IsNormalCoordinate

end SymplecticGeometry

end
