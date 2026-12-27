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
of `∂C`, `x : S`, in the local homology `H_n(∂C, ∂C ∖ φ x; k)`, with the boundary map of `T`
read through a collar, as `SymplecticGeometry.orientationSheafBoundaryMap_germ` reads it. Every
point of `∂C` is such a point `φ x`. Take a collar `c` of a neighbourhood `D` of `x` in `∂T`
(one exists inside any neighbourhood of `x`, by
`SymplecticGeometry.exists_isCollar_boundary_of_mem_nhds`), an open `U` of `T` containing the
collar segment `c ({x} × [0, 1 / 2])`, and a germ `s` at `φ x` of `Hom(Λ, i^* 𝔬_T)` whose linear
map `Λ → (𝔬_T)_x` is a linear map `t` from `Λ` to the sections of `𝔬_T` over `U` followed by the
germ at `x`. Read the germs of `t` at the interior point `c (x, 1 / 2)` in local homology of `T`
and carry them to `H_n(∂T, ∂T ∖ x; k)` by the inverse of the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso`. The value of the boundary-slice map at `s`,
in `H_n(∂C, ∂C ∖ φ x; k)`, is then the image under the map of local homology induced by `φ` of
the class in `H_n(S, S ∖ x; k)` that `Module.Invertible.linearMapEquivOfEquivTensor`, through the
normal factor `SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` of the boundary
slice, attaches to that linear map.

The proof combines the stalk lemma
`IsNormalCoordinate.stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap`
with
`orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkLocalHomologyIso_hom`
for `φ` and
`germ_orientationSheafStalkIso_hom_comp_orientationSheafStalkLocalHomologyIso_hom`
for the boundary map of `T`.

`IsNormalCoordinate.orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap'`
states the same reading without a collar, for any open `U` of `T` containing `x`: the linear
map `Λ → (orientationSheaf k ∂T _)_x` is then `t`, followed by
`SymplecticGeometry.orientationSheafBoundaryMap` of `T` on sections over `U` and by the germ at
`x`. Its proof starts as the collar form's does, and then identifies the germ at `x` followed by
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
`φ x`. Let `D ⊆ ∂T` be a neighbourhood of `x` in `∂T`, `c` a collar of `D` in `T` whose points
`c (y, t)` with `t > 0` lie in the interior of `T`, `p = c (x, 1 / 2)`, `U` an open of `T`
containing `c ({x} × [0, 1 / 2])`, and `t : Λ ⟶ 𝔬_T(U)` a linear map whose composite with the
germ at `x` is the linear map `Λ → (𝔬_T)_x` of `s` (through `TopCat.Presheaf.stalkCompIso`, the
inverse of `TopCat.Sheaf.stalkPullbackIso` and the identification of the stalks at the equal
points `φ x` and `x`). Then the stalk map at `φ x` of `boundarySliceOrientationSheafMap`,
followed by `TopCat.Presheaf.stalkPushforwardIso` along `∂C → C` and by
`orientationSheafStalkLocalHomologyIso` of `∂C`, sends `s` to the image under the map of local
homology induced by `φ` of the class in `H_n(S, S ∖ x; k)`, through
`orientationSheafStalkLocalHomologyIso` of `S`, of the element that
`Module.Invertible.linearMapEquivOfEquivTensor`, through the normal factor
`orientationSheafStalkEquiv` of the boundary slice at `x`, attaches to the following linear map
`Λ → (orientationSheaf k ∂T _)_x`: `t`, followed by the germ at `p`, read in
`H_(n+1)(T, T ∖ p; k)` by `orientationSheafStalkIsoOfMemInterior`, by the inverse of the collar
suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` to `H_n(∂T, ∂T ∖ x; k)`, and by
the inverse of `orientationSheafStalkLocalHomologyIso` of `∂T`. -/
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
    {D : Set T} {c : D × Ico (0 : ℝ) 1 → T} (hc : IsCollar (Subtype.val : D → T) c)
    (hDB : D ⊆ (f.halfSpaceModelWithCorners hf).boundary T)
    (hcI : ∀ y, 0 < (y.2 : ℝ) → c y ∈ (f.halfSpaceModelWithCorners hf).interior T)
    (hD : D ∈ 𝓝[(f.halfSpaceModelWithCorners hf).boundary T]
      ((x : (f.halfSpaceModelWithCorners hf).boundary T) : T))
    (U : Opens T) (hσU : IsCollar.collarSegment c ⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩ ⊆ U)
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
      t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U _
        (hσU (hc.coe_mem_collarSegment _))) :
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
          (t ≫ (orientationSheaf k T (f.halfSpaceModelWithCorners hf)).presheaf.germ U
              (c (⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩, CollarModel.half))
              (hσU (IsCollar.apply_half_mem_collarSegment c _)) ≫
            (orientationSheafStalkIsoOfMemInterior k T _
              ⟨c (⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩, CollarModel.half),
                hcI _ CollarModel.coe_half_pos⟩).hom ≫
            eqToHom (congrArg
              (localHomology (ModuleCat.of k k)
                ({c (⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩, CollarModel.half)} : Set T))
              hn) ≫
            (IsCollar.localHomologyCollarSuspensionIso hc
              ⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩ hDB
              (hc.inter_collarSegment_subset_of_disjoint _
                (f.halfSpaceModelWithCorners hf).disjoint_interior_boundary hcI)
              (ModuleCat.of k k) hD n).inv ≫
            eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
              (Module.Dual.finrank_ker_eq_of_ne_zero
                (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn).symm) ≫
            (orientationSheafStalkLocalHomologyIso k
              ((f.halfSpaceModelWithCorners hf).boundary T)
              (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) x).inv).hom)) := by
  let := h.chartedSpace
  let := hb.chartedSpace
  have L1 := germ_orientationSheafStalkIso_hom_comp_orientationSheafStalkLocalHomologyIso_hom k T
    hf hn hc hDB hcI ⟨_, mem_of_mem_nhdsWithin x.val.property hD⟩ hD U hσU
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
  refine whisker_eq t ?_
  refine (cancel_mono ((orientationSheafStalkLocalHomologyIso k
    ((f.halfSpaceModelWithCorners hf).boundary T) (E := LinearMap.ker (f : E →ₗ[ℝ] ℝ)) x).hom ≫
    eqToHom (congrArg (localHomology (ModuleCat.of k k) _)
      (Module.Dual.finrank_ker_eq_of_ne_zero
        (fun h ↦ hf (ContinuousLinearMap.coe_injective h)) hn)))).1 ?_
  refine (Category.assoc _ _ _).trans (L1.trans ?_)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The boundary map of `T` carried to the boundary of a slice, in local homology, without a
collar.** With `φ`, `S` and `Λ = k ⊗ o_F` as in `boundarySliceOrientationSheafMap`, let `x` be a
point of `S` and `s` a germ at `φ x` of `Hom(Λ, i^* (orientationSheaf k T I))`; every point of
`∂C` is such a point `φ x`. Let `U` be an open of `T` containing `x` and `t : Λ ⟶ 𝔬_T(U)` a
linear map whose composite with the germ at `x` is the linear map `Λ → (𝔬_T)_x` of `s`, as in
`orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap`. Then the stalk map
at `φ x` of `boundarySliceOrientationSheafMap`, followed by `TopCat.Presheaf.stalkPushforwardIso`
along `∂C → C` and by `orientationSheafStalkLocalHomologyIso` of `∂C`, sends `s` to the image
under the map of local homology induced by `φ` of the class in `H_n(S, S ∖ x; k)`, through
`orientationSheafStalkLocalHomologyIso` of `S`, of the element that
`Module.Invertible.linearMapEquivOfEquivTensor`, through the normal factor
`orientationSheafStalkEquiv` of the boundary slice at `x`, attaches to the linear map
`Λ → (orientationSheaf k ∂T _)_x` given by `t`, then `orientationSheafBoundaryMap` of `T` on
sections over `U`, then the germ at `x`.

No collar is needed: the stalk lemma
`stalkPushforwardIso_hom_stalkFunctor_map_boundarySliceOrientationSheafMap` ends in
`orientationSheafStalkIso`, which `germ_orientationSheafStalkIso_hom` reads on germs. -/
theorem orientationSheafStalkLocalHomologyIso_hom_boundarySliceOrientationSheafMap'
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
