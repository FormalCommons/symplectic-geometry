/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
import SymplecticGeometry.Topology.Sheaves.Pullback.HomEquiv

/-!
# The boundary map carried to the boundary of a slice, in inverse-image form

Let `T` be charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a space `E`
of dimension `n + 1`, and let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`
(`SymplecticGeometry.IsNormalCoordinate`), with `C` charted on the half-space model of a nonzero
functional `f'`. Write `i : C → T`, `j : ∂C → C`, `g : S → ∂T` and `i_T : ∂T → T` for the
inclusions, where `S = {x : ∂T | ↑x ∈ C}` is the boundary slice, `β : S ≃ₜ ∂C` for
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`, and `Hom(Λ, -)` for the twist by
`Λ = k ⊗ o_F`.

`SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` is a morphism
`Hom(Λ, i^* 𝔬_T) ⟶ j_* 𝔬_(∂C)` of sheaves on `C`. This file computes the inverse image along `β`
of its adjoint transpose `j^* Hom(Λ, i^* 𝔬_T) ⟶ 𝔬_(∂C)`, followed by the transport
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `β`, as a morphism of sheaves
on `S`. It is the identification `β^* j^* Hom(Λ, -) ≅ Hom(Λ, (β ≫ j)^* -)`, then the
identification of iterated inverse images along the square `(β ≫ j) ≫ i = g ≫ i_T`, then the
inverse image along `g` of `SymplecticGeometry.orientationSheafBoundaryIso` of `T` under the
twist, and last the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`
of `S ⊆ ∂T`
(`IsNormalCoordinate.pullback_map_homEquiv_symm_boundarySliceOrientationSheafMap_comp`). There is
no sign: the statement only unfolds the definition of `boundarySliceOrientationSheafMap` through
the adjunctions.

The map `β` is written `TopCat.ofHom β.toContinuousMap` where the statement pulls back along `β`
alone, as `orientationSheafPullbackIsoOfFinrankEq` does, and `(TopCat.isoOfHomeo β).hom` in the
composite `β ≫ j`, as in `boundarySliceOrientationSheafMap` and its square; the identification
`β^* j^* ≅ (β ≫ j)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` joins the two, by an equality that
`TopCat.isoOfHomeo_hom` proves.

The proof transposes along `β` and `j` at once
(`TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_homEquiv_of_eq`), reads the transport along
`β` by adjunction
(`SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq`)
and matches the two spellings of the pushforward along `β`
(`TopCat.Sheaf.pushforwardComp_hom_app_comp_map_pushforwardEq_hom_app`), then moves the twist
past the adjunction
(`TopCat.Sheaf.homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom`) and reads the
base change morphism by adjunction
(`TopCat.Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold and its boundary map).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {n : ℕ} (k : Type w) [CommRing k]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} (hf : f ≠ 0)
  {T : Type w} [TopologicalSpace T] [T2Space T] [ChartedSpace {x : E | 0 ≤ f x} T]
  {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {f' : StrongDual ℝ E'} {hf' : f' ≠ 0}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T}

/-- **`boundarySliceOrientationSheafMap` in inverse-image form on the boundary slice.** Write
`i : C → T`, `j : ∂C → C`, `g : S → ∂T` and `i_T : ∂T → T` for the inclusions, with
`S = {x : ∂T | ↑x ∈ C}`, `β = boundarySliceHomeomorph : S ≃ₜ ∂C`, and `Hom(Λ, -)` for the twist
by `Λ = k ⊗ o_F`. The inverse image along `β` of the morphism `j^* Hom(Λ, i^* 𝔬_T) ⟶ 𝔬_(∂C)` that
the adjunction between `j^*` and `j_*` attaches to `boundarySliceOrientationSheafMap`, followed
by the transport `orientationSheafPullbackIsoOfFinrankEq` along `β`, equals the composite of

* the identification `β^* j^* ≅ (β ≫ j)^*` (`TopCat.Sheaf.pullbackCompIsoOfEq`) and the move of
  the twist past `(β ≫ j)^*` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* the twist of the identification `(β ≫ j)^* i^* ≅ g^* i_T^*` of the square
  `subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp`, read the other way
  (`TopCat.Sheaf.pullbackCompIsoOfComm`);
* the twist of the inverse image along `g` of `orientationSheafBoundaryIso` of `T`;
* the slice isomorphism `sliceOrientationSheafIso` of `S ⊆ ∂T`.

There is no sign. -/
theorem pullback_map_homEquiv_symm_boundarySliceOrientationSheafMap_comp
    (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C) :
    letI := h.chartedSpace
    letI := h.boundary.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap)).map
        (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) (TopCat.ofHom
          (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))).homEquiv
            _ _).symm (boundarySliceOrientationSheafMap k hf hn h)) ≫
      (orientationSheafPullbackIsoOfFinrankEq k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) rfl h.boundarySliceHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap)
        (g := TopCat.ofHom (ContinuousMap.subtypeVal
          ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (h := (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
        (by rw [TopCat.isoOfHomeo_hom])).hom.app _ ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
        ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            h.boundarySliceHomeomorph).hom ≫
          TopCat.ofHom (ContinuousMap.subtypeVal
            ((f'.halfSpaceModelWithCorners hf').boundary C)))).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          h.subtypeVal_comp_subtypeVal_eq_boundarySliceHomeomorph_comp.symm).hom.app
            (orientationSheaf k T (f.halfSpaceModelWithCorners hf))) ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}))).map
          (orientationSheafBoundaryIso k T hf hn).hom) ≫
      (h.boundary.sliceOrientationSheafIso k).hom := by
  let := h.chartedSpace
  let := h.boundary.chartedSpace
  have w : TopCat.ofHom h.boundarySliceHomeomorph.toContinuousMap ≫
      TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)) =
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) h.boundarySliceHomeomorph).hom ≫
      TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)) := by
    rw [TopCat.isoOfHomeo_hom]
  -- move `β^* j^* ≅ (β ≫ j)^*` to the left and compare the transposes along `β ≫ j`, read as
  -- transposes along `β` and then along `j`
  rw [← cancel_epi ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) w).inv.app _),
    Iso.inv_hom_id_app_assoc]
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k) _).homEquiv _ _).injective
  rw [← cancel_mono ((TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k) w).inv.app _),
    ← TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_homEquiv_of_eq,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply,
    homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq,
    boundarySliceOrientationSheafMap_def]
  -- the two transports along `β` that end the left side cancel
  have hτ : (orientationSheafPushforwardIsoOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph).hom ≫
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k 𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) rfl h.boundarySliceHomeomorph).inv = 𝟙 _ := by
    -- the lemma's name is too long to be indented
    rw [
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph,
      Iso.hom_inv_id]
  simp only [Category.assoc]
  let jC := TopCat.Sheaf.pushforward (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
  rw [jC.map_comp, ← jC.map_comp_assoc, hτ, CategoryTheory.Functor.map_id,
    Category.id_comp, TopCat.Sheaf.pushforwardComp_hom_app_comp_map_pushforwardEq_hom_app]
  simp only [← Category.assoc]
  rw [cancel_mono]
  -- transpose back along `β ≫ j`: move the twist past the adjunction, then read the base change
  -- morphism by adjunction
  refine (Equiv.symm_apply_eq _).1 ?_
  rw [Adjunction.homEquiv_naturality_right_symm, Category.assoc, ← Functor.map_comp_assoc,
    TopCat.Sheaf.homEquiv_symm_sheafCompose_map_comp_pushforwardSheafComposeIso_hom,
    TopCat.Sheaf.homEquiv_symm_pullback_map_comp_pullbackPushforwardBaseChange_app,
    ← orientationSheafBoundaryIso_hom, Functor.map_comp]
  simp only [Category.assoc]

end IsNormalCoordinate

end SymplecticGeometry

end
