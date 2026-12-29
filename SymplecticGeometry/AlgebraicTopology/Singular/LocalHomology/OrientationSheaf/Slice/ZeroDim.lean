/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.ZeroDim

/-!
# The stalk isomorphism of a slice whose normal space has dimension zero

Let `C ⊆ T` be a slice cut out by a normal coordinate `ν : T → F`
(`SymplecticGeometry.IsNormalCoordinate`), and suppose that `F` has dimension zero and that `T`
and `C` are charted with corners on the same space `E`. Then `C` is open in `T`
(`SymplecticGeometry.IsNormalCoordinate.isOpen_of_subsingleton`), so the inclusion `C → T` is a
local homeomorphism and `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
identifies the pullback to `C` of the orientation sheaf of `T` with that of `C`.

This file computes the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv`,
`(orientationSheaf k T I)_y ≃ (k ⊗ o_F) ⊗ (orientationSheaf k C I')_y`, at a point `y` of `C` in
the manifold interiors: it sends `m` to `u ⊗ ψ m`, where `u` is the element of `k ⊗ o_F` with
coordinate `1` (`TauCeti.baseChangeOrientationModuleEquivSelf`) and `ψ` is the stalk map at `y`
of the pullback isomorphism, read through `TopCat.Sheaf.stalkPullbackIso`
(`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_apply_of_finrank_eq_zero`).
No sign enters.

The proof compares both sides after the cross product with the orientation line, which is
injective. In dimension zero, the cross product with `u` is the map of local homology of
`d ↦ (0, d)` (`eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul`),
the stalk map `ψ` is the inverse of the map of local homology of the inclusion `C → T`
(`orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior`),
and the product chart after `d ↦ (0, d)` is that inclusion
(`IsNormalSliceChart.localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf of a manifold).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations)
  and Section 3.B (the relative cross product).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

namespace IsNormalCoordinate

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} [ChartedSpace H' C] (hν : IsNormalCoordinate I I' ν C)
include hν

variable (k : Type w) [CommRing k]

/-- **The stalk isomorphism of a slice whose normal space has dimension zero.** Let `C` be the
slice of a normal coordinate `ν : T → F` with `dim F = 0`, with `T` and `C` charted on the same
space `E`, and let `hC` say that the inclusion `C → T` is a local homeomorphism, which holds
since `C` is open (`SymplecticGeometry.IsNormalCoordinate.isOpen_of_subsingleton`). At a point
`y` of `C` in the manifold interiors of `T` and of `C`, the stalk isomorphism
`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv` sends `m` to `u ⊗ ψ m`, where
`u ∈ k ⊗ o_F` has coordinate `1` (`TauCeti.baseChangeOrientationModuleEquivSelf`) and `ψ` is the
identification `TopCat.Sheaf.stalkPullbackIso` of the stalk at `y` of the orientation sheaf of
`T` with that of its pullback to `C`, followed by the stalk map at `y` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the inclusion. -/
theorem orientationSheafStalkEquiv_apply_of_finrank_eq_zero (hF : finrank ℝ F = 0)
    (hC : IsLocalHomeomorph (ContinuousMap.subtypeVal C)) (y : C)
    (hyT : (y : T) ∈ I.interior T) (hyC : y ∈ I'.interior C)
    (m : (orientationSheaf k T I).presheaf.stalk (y : T)) :
    hν.orientationSheafStalkEquiv k y hyT hyC m =
      (baseChangeOrientationModuleEquivSelf F k).symm 1 ⊗ₜ
        ((TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C))
            (orientationSheaf k T I) y).hom ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I
              (ContinuousMap.subtypeVal C) hC).hom.hom) m := by
  set he := hν.isNormalSliceChart_chart y
  set hx := hν.mem_chart_source y
  set R := ModuleCat.of k k
  set ψ := (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal C))
      (orientationSheaf k T I) y).hom ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of C) y).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I' I (ContinuousMap.subtypeVal C)
        hC).hom.hom
  set β := (orientationSheafStalkIsoOfMemInterior k C I' ⟨y, hyC⟩).hom (ψ m)
  rw [hν.orientationSheafStalkEquiv_eq k he y hx hyT hyC]
  apply (orientationLineCrossStalkEquiv k F I' ⟨y, hyC⟩).injective
  rw [orientationLineCrossStalkEquiv_apply, orientationLineCrossStalkEquiv_apply,
    he.orientationLineCross_map_orientationSheafStalkEquiv, LinearMap.lTensor_tmul]
  -- in dimension zero the cross product with `u` is the map of `d ↦ (0, d)`, up to the degree
  have hcross : orientationLineCross k F (y : C) (finrank ℝ E)
      ((baseChangeOrientationModuleEquivSelf F k).symm 1 ⊗ₜ β) =
      (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) R
        ({((0 : F), (y : C))} : Set (F × C))) (by rw [hF, zero_add]))).hom
        (localHomologyMap R ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
          (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) (finrank ℝ E) β) := by
    rw [← eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul k hF,
      ← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
  rw [hcross]
  -- it remains to see that the product chart isomorphism carries this class to the image of `m`
  suffices key : (he.localHomologyProductChartIso k y hx hyT).hom
      ((eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) R
        ({((0 : F), (y : C))} : Set (F × C))) (he.finrank_eq_add hx))).hom
        (localHomologyMap R ((ContinuousMap.const C (0 : F)).prodMk (ContinuousMap.id C))
          (fun _ h ↦ congrArg Prod.snd (mem_singleton_iff.1 h)) (finrank ℝ E) β)) =
      (orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).hom m by
    rw [← key, Iso.hom_inv_id_apply]
  -- the inclusion `T° → T` is injective on local homology at `y`
  have hval : localHomologyMap R (ContinuousMap.subtypeVal (I.interior T))
      (S := {(⟨y, hyT⟩ : I.interior T)}) (T := {(y : T)})
      (by rintro _ h; exact Subtype.ext h)
      (finrank ℝ E) = (orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).inv ≫
        (orientationSheafStalkIsoOfMemInterior k T I ⟨y, hyT⟩).hom := by
    rw [orientationSheafStalkIsoOfMemInterior_hom, Iso.inv_hom_id_assoc]
  have hinj := (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono
    ((orientationSheafInteriorStalkIso k T I ⟨y, hyT⟩).inv ≫
      (orientationSheafStalkIsoOfMemInterior k T I ⟨y, hyT⟩).hom))
  rw [← hval] at hinj
  refine hinj ?_
  -- both sides are the image of `m` in `Hₙ(T, T ∖ {y})`
  have hA := ConcreteCategory.congr_hom
    (he.localHomologyMap_prodMk_comp_localHomologyProductChartIso_hom k y hx hyT) β
  have hpb := ConcreteCategory.congr_hom
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k I' I (ContinuousMap.subtypeVal C) hC ⟨y, hyC⟩) m
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  rw [localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap R _
    hν.isOpen_of_subsingleton.isOpenEmbedding_subtypeVal] at hpb
  simp only [ConcreteCategory.comp_apply] at hA hpb
  rw [hA]
  refine hpb.trans ?_
  rw [hval, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  -- the two sides write the point `y` of `T°` differently: as the restriction of the inclusion
  -- to the interiors applied to `y`, and with its membership proof `hyT`
  rfl

end IsNormalCoordinate

end SymplecticGeometry

end
