/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Boundary.Stalk

/-!
# The boundary map carried to the boundary of a slice, in local homology

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T`, with `T` and `C` charted on half-space
models, and let the restriction of `ν` to `∂T` be a normal coordinate of the slice
`S = {x : ∂T | ↑x ∈ C}` of `∂T`, as in `Slice/Boundary/Basic.lean`. Write `φ : S ≃ₜ ∂C` for
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`, `i : C → T` for the inclusion
and `Λ = k ⊗ o_F`.

The main result,
`IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap`,
reads `SymplecticGeometry.IsNormalCoordinate.boundarySliceOrientationSheafMap` at a point `φ x`
of `∂C`, `x : S`, in the local homology `H_n(∂C, ∂C ∖ φ x; k)`. Every point of `∂C` is such a
point `φ x`. Take an open `U` of `T` containing `x` and a germ `s` at `φ x` of
`Hom(Λ, i^* 𝔬_T)` whose linear map `Λ → (𝔬_T)_x` is a linear map `t` from `Λ` to the sections
of `𝔬_T` over `U` followed by the germ at `x`. The value of the boundary-slice map at `s`, in
`H_n(∂C, ∂C ∖ φ x; k)`, is then the image under the map of local homology induced by `φ` of the
class in `H_n(S, S ∖ x; k)` that `Module.Invertible.linearMapEquivOfEquivTensor`, through the
normal factor `SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of the boundary
slice, attaches to `t` followed by `SymplecticGeometry.orientationSheafBoundaryMap` of `T` on
sections over `U` and by the germ at `x`. No collar enters the statement.

The proof combines the stalk lemma
`IsNormalCoordinate.stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap`
with
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom`
for `φ`, and then identifies the germ at `x` followed by
`SymplecticGeometry.orientationSheafStalkIso` with the boundary map followed by the germ, by
`SymplecticGeometry.germ_orientationSheafStalkIso_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold and its boundary map).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  TauCeti Opposite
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

/-- **The boundary map of `T` carried to the boundary of a slice, in local homology.** With `φ`,
`S` and `Λ = k ⊗ o_F` as in `boundarySliceOrientationSheafMap`, let `x` be a point of `S` and `s`
a germ at `φ x` of `Hom(Λ, i^* (orientationSheaf k T I))`; every point of `∂C` is such a point
`φ x`. Let `U` be an open of `T` containing `x` and `t : Λ ⟶ 𝔬_T(U)` a linear map whose
composite with the germ at `x` is the linear map `Λ → (𝔬_T)_x` of `s` (through
`TopCat.Presheaf.stalkCompIso`, the inverse of `TopCat.Sheaf.stalkPullbackIso` and the
identification of the stalks at the equal points `φ x` and `x`). Then the stalk map at `φ x` of
`boundarySliceOrientationSheafMap`, followed by `TopCat.Presheaf.stalkPushforwardIso` along
`∂C → C` and by `orientationSheafStalkLocalHomologyIso` of `∂C`, sends `s` to the image under
the map of local homology induced by `φ` of the class in `H_n(S, S ∖ x; k)`, through
`orientationSheafStalkLocalHomologyIso` of `S`, of the element that
`Module.Invertible.linearMapEquivOfEquivTensor`, through the normal factor
`orientationSheafStalkEquiv` of the boundary slice at `x`, attaches to the linear map
`Λ → (orientationSheaf k ∂T _)_x` given by `t`, then `orientationSheafBoundaryMap` of `T` on
sections over `U`, then the germ at `x`. -/
theorem orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap
    (hn : Module.finrank ℝ E = n + 1)
    (h : IsNormalCoordinate (f.halfSpaceModelWithCorners hf) (f'.halfSpaceModelWithCorners hf')
      ν C)
    (hb : IsNormalCoordinate 𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))
      𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
      (fun x : (f.halfSpaceModelWithCorners hf).boundary T ↦ ν x)
      {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (x : {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C})
    (s : letI := h.chartedSpace
      ↑(TopCat.Presheaf.stalk (X := TopCat.of C)
        ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf)))).obj
        (h.boundarySliceHomeomorph x : C)))
    (U : Opens T) (hxU : ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T) ∈ U)
    (t : ModuleCat.of k (k ⊗[ℤ] orientationModule F) ⟶
      (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.obj (op U))
    (hs : letI := h.chartedSpace
      (TopCat.Presheaf.stalkCompIso (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))
          (X := TopCat.of C) (h.boundarySliceHomeomorph x : C)
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj
              (orientationSheaf k T (f.halfSpaceModelWithCorners hf))).presheaf).hom s ≫
        (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal C))
          (orientationSheaf k T (f.halfSpaceModelWithCorners hf))
          (h.boundarySliceHomeomorph x : C)).inv ≫
        (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.stalkSpecializes
          (specializes_of_eq (h.coe_coe_boundarySliceHomeomorph_apply x).symm) =
      t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U _ hxU) :
    letI := h.chartedSpace
    letI := hb.chartedSpace
    (orientationSheafStalkLocalHomologyIso k ((f'.halfSpaceModelWithCorners hf').boundary C)
        (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) (h.boundarySliceHomeomorph x)).hom
      ((TopCat.Presheaf.stalkPushforwardIso
          (f := TopCat.ofHom
            (ContinuousMap.subtypeVal ((f'.halfSpaceModelWithCorners hf').boundary C)))
          Topology.IsInducing.subtypeVal
          (orientationSheaf k ((f'.halfSpaceModelWithCorners hf').boundary C)
            𝓘(ℝ, LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))).presheaf (h.boundarySliceHomeomorph x)).hom
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C)
            (h.boundarySliceHomeomorph x : C)).map
          (boundarySliceOrientationSheafMap k hf hn h hb).hom s)) =
    localHomologyMap (ModuleCat.of k k) h.boundarySliceHomeomorph.toContinuousMap
        (S := {x}) (T := {h.boundarySliceHomeomorph x})
        (fun _ hy ↦ h.boundarySliceHomeomorph.injective hy)
        (Module.finrank ℝ (LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)))
      ((orientationSheafStalkLocalHomologyIso k
          {x : (f.halfSpaceModelWithCorners hf).boundary T | (x : T) ∈ C}
          (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) x).hom
        (Module.Invertible.linearMapEquivOfEquivTensor
          (hb.orientationSheafStalkEquiv k x
            (by rw [ModelWithCorners.interior_eq_univ]; trivial)
            (by rw [ModelWithCorners.interior_eq_univ]; trivial))
          (t ≫ (orientationSheafBoundaryMap k T hf hn).hom.app (op U) ≫
            (orientationSheaf k ((f.halfSpaceModelWithCorners hf).boundary T)
              𝓘(ℝ, LinearMap.ker (f : E →ₗ[ℝ] ℝ))).presheaf.germ
              ((Opens.map (TopCat.ofHom
                (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).boundary T)))).obj U)
              x hxU).hom)) := by
  let := h.chartedSpace
  let := hb.chartedSpace
  refine (congrArg (orientationSheafStalkLocalHomologyIso k
    ((f'.halfSpaceModelWithCorners hf').boundary C) (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ))
    (h.boundarySliceHomeomorph x)).hom.hom
    (stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap k hf hn h hb x
      s)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
    (orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom k
      (E := LinearMap.ker (f' : E' →ₗ[ℝ] ℝ)) h.boundarySliceHomeomorph.toContinuousMap
      h.boundarySliceHomeomorph.isHomeomorph x) _).trans
    ((ConcreteCategory.comp_apply _ _ _).trans ?_))
  refine congrArg _ (congrArg _ (congrArg _ (congrArg ModuleCat.Hom.hom ?_)))
  refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    ((eq_whisker hs _).trans ((Category.assoc _ _ _).trans ?_))
  exact whisker_eq t (germ_orientationSheafStalkIso_hom k T hf hn U _ hxU)

end IsNormalCoordinate

end SymplecticGeometry

end
