/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Iso
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Stalk
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The slice isomorphisms of one normal coordinate for two models of the slice

Let `ν : T → F` be a normal coordinate of a slice `C ⊆ T` for two models with corners of the
slice: `I₁` on `E₁` and `I₂` on `E₂`, which may be different vector spaces. So `C` is charted in
two ways, on `H₁` and on `H₂`. Where the two charted structures have the same manifold interior,
they give the same orientation sheaf of `C`, since `dim E₁ = dim E₂`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). This file shows that the
slice isomorphisms that the two models give agree through that equality:

* on stalks, for normal slice charts `e` of `(ν, C)` for `I₁` and `e₂` for `I₂`: the stalk
  isomorphism of `e₂` is that of `e` followed, on the second factor, by the identification of the
  stalks of the two orientation sheaves of `C`
  (`SymplecticGeometry.IsNormalSliceChart.orientationSheafStalkEquiv_apply_eq_of_interior_eq`), and
  the same for the normal coordinates
  (`SymplecticGeometry.IsNormalCoordinate.orientationSheafStalkEquiv_apply_eq_of_interior_eq`);
* on sheaves, for the charts `SymplecticGeometry.IsNormalCoordinate.chartedSpace` of the two
  normal coordinates, which have the same manifold interior: the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` for `I₂`, followed by the
  identification of the two orientation sheaves of `C`, is that for `I₁`
  (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom`). Here
  `dim E₁ = dim E₂` is a hypothesis, so that the statement holds for an empty slice too.

For the stalk statement, the cross product with the orientation line of `F` is injective, so it
suffices to compare the two sides after it. There three changes of degree compare them: that of
the stalks of the two orientation sheaves of `C` with local homology
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq`), its
commuting with the cross product (`SymplecticGeometry.orientationLineCross_lTensor_eqToHom`),
and the independence of the product chart isomorphism of the model of the slice
(`IsNormalSliceChart.eqToHom_comp_localHomologyProductChartIso_hom`). The statement for sheaves
follows the proof of `IsNormalCoordinate.sliceOrientationSheafIso_continuousLinearEquiv_comp_hom`:
`SymplecticGeometry.orientationSheaf_hom_ext` reduces it to the stalks at interior points, where
`IsNormalCoordinate.stalkFunctor_map_sliceOrientationSheafIso_hom` reads both slice isomorphisms
through the stalk isomorphisms, which the stalk statement compares.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the slices) and Definition A.6.2 (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Topology Manifold TopologicalSpace Module TauCeti
open scoped TensorProduct

universe w

namespace SymplecticGeometry

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {T : Type w} [TopologicalSpace T] [ChartedSpace H T] [T2Space T]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ν : T → F} {C : Set T} (k : Type w) [CommRing k]

namespace IsNormalSliceChart

/-- **The stalk isomorphisms of normal slice charts for two models of the slice.** Let `e` and
`e₂` be normal slice charts of `(ν, C)` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, and
let `C` be charted on `H₁` and on `H₂` with the same manifold interior. At a point `x` of `C` in
both sources, in the manifold interior of `T` and in that of `C`, the stalk isomorphism of `e₂`
sends `s` to the image of that of `e` under the identification, on the second factor, of the
stalks of the two orientation sheaves of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`, with `dim E₁ = dim E₂`
from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_apply_eq_of_interior_eq
    {e : OpenPartialHomeomorph T (F × H₁)} (he : IsNormalSliceChart I I₁ ν C e)
    {e₂ : OpenPartialHomeomorph T (F × H₂)} (he₂ : IsNormalSliceChart I I₂ ν C e₂)
    [c₁ : ChartedSpace H₁ C] [c₂ : ChartedSpace H₂ C] (h : I₁.interior C = I₂.interior C)
    (x : C) (hx : (x : T) ∈ e.source) (hx₂ : (x : T) ∈ e₂.source)
    (hxT : (x : T) ∈ I.interior T) (hx₁C : x ∈ I₁.interior C) (hx₂C : x ∈ I₂.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    he₂.orientationSheafStalkEquiv k x hx₂ hxT hx₂C s =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C) ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel ((he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂)))
          h))).hom.lTensor _
        (he.orientationSheafStalkEquiv k x hx hxT hx₁C s) := by
  have hq := (he.finrank_eq_add hx).symm.trans (he₂.finrank_eq_add hx₂)
  have hE := Nat.add_left_cancel hq
  have hinj := (orientationLineCrossStalkEquiv k F I₂ ⟨x, hx₂C⟩).injective
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_orientationLineCrossStalkEquiv] at hinj
  refine hinj ?_
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (LinearMap.lTensor _ _), ← LinearMap.lTensor_comp,
    ← ModuleCat.hom_comp,
    eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE h (x : C)
      hx₁C hx₂C, ModuleCat.hom_comp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    orientationLineCross_lTensor_eqToHom k F (x : C) hE,
    he.orientationLineCross_map_orientationSheafStalkEquiv k x hx hxT hx₁C s,
    he₂.orientationLineCross_map_orientationSheafStalkEquiv k x hx₂ hxT hx₂C s]
  -- the product chart isomorphisms of `e` and `e₂` differ by the change of degree
  have hI : eqToIso (congrArg
        (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C))) hq) ≪≫
      he₂.localHomologyProductChartIso k x hx₂ hxT =
      he.localHomologyProductChartIso k x hx hxT :=
    Iso.ext (he.eqToHom_comp_localHomologyProductChartIso_hom k he₂ x hx hx₂ hxT)
  have hinv : (he₂.localHomologyProductChartIso k x hx₂ hxT).inv =
      (he.localHomologyProductChartIso k x hx hxT).inv ≫ eqToHom (congrArg
        (localHomology (ModuleCat.of k k) ({((0 : F), x)} : Set (F × C))) hq) := by
    simp [← hI]
  rw [hinv, ConcreteCategory.comp_apply]

end IsNormalSliceChart

namespace IsNormalCoordinate

/-- **The stalk isomorphisms of a normal coordinate for two models of the slice.** Let `ν` be a
normal coordinate of `C` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, and let `C` be
charted on `H₁` and on `H₂` with the same manifold interior. At a point `x` of `C` in the
manifold interior of `T` and in that of `C`, the stalk isomorphism of `ν` for `I₂` sends `s` to
the image of that for `I₁` under the identification, on the second factor, of the stalks of the
two orientation sheaves of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`, with `dim E₁ = dim E₂`
from `IsNormalSliceChart.finrank_eq_add`). -/
theorem orientationSheafStalkEquiv_apply_eq_of_interior_eq (h₁ : IsNormalCoordinate I I₁ ν C)
    (h₂ : IsNormalCoordinate I I₂ ν C) [c₁ : ChartedSpace H₁ C] [c₂ : ChartedSpace H₂ C]
    (h : I₁.interior C = I₂.interior C) (x : C) (hxT : (x : T) ∈ I.interior T)
    (hx₁C : x ∈ I₁.interior C) (hx₂C : x ∈ I₂.interior C)
    (s : (orientationSheaf k T I).presheaf.stalk (x : T)) :
    h₂.orientationSheafStalkEquiv k x hxT hx₂C s =
      (eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of C) ↦
        G.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂
          (Nat.add_left_cancel
            (((h₁.isNormalSliceChart_chart x).finrank_eq_add (h₁.mem_chart_source x)).symm.trans
              ((h₂.isNormalSliceChart_chart x).finrank_eq_add (h₂.mem_chart_source x))))
          h))).hom.lTensor _
        (h₁.orientationSheafStalkEquiv k x hxT hx₁C s) := by
  rw [h₂.orientationSheafStalkEquiv_eq k (h₂.isNormalSliceChart_chart x) x (h₂.mem_chart_source x)
      hxT hx₂C,
    h₁.orientationSheafStalkEquiv_eq k (h₁.isNormalSliceChart_chart x) x (h₁.mem_chart_source x)
      hxT hx₁C]
  exact (h₁.isNormalSliceChart_chart x).orientationSheafStalkEquiv_apply_eq_of_interior_eq k
    (h₂.isNormalSliceChart_chart x) h x (h₁.mem_chart_source x) (h₂.mem_chart_source x) hxT hx₁C
    hx₂C s

/-- **The slice isomorphisms of sheaves of a normal coordinate for two models of the slice.** Let
`ν` be a normal coordinate of `C` for models `I₁` on `E₁` and `I₂` on `E₂` of the slice, with
`dim E₁ = dim E₂`, and write `Λ = k ⊗ o_F` and `i : C → T` for the inclusion. The charts
`IsNormalCoordinate.chartedSpace` of `C` that `ν` gives for `I₁` and for `I₂` have the same
manifold interior, so they give the same orientation sheaf of `C`
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`). Through this equality,
the slice isomorphism `Hom(Λ, i^* (orientationSheaf k T I)) ≅ orientationSheaf k C I₂` for `I₂`
is that for `I₁`. -/
theorem sliceOrientationSheafIso_hom_comp_eqToHom (h₁ : IsNormalCoordinate I I₁ ν C)
    (h₂ : IsNormalCoordinate I I₂ ν C) (hE : finrank ℝ E₁ = finrank ℝ E₂) :
    (letI := h₂.chartedSpace; (h₂.sliceOrientationSheafIso k).hom) ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₂ I₁
          (c₁ := h₂.chartedSpace) (c₂ := h₁.chartedSpace) hE.symm
          (h₂.interior_eq.trans h₁.interior_eq.symm)) =
      (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) := by
  let c₁ := h₁.chartedSpace
  let c₂ := h₂.chartedSpace
  refine orientationSheaf_hom_ext k C I₁ fun y ↦ ?_
  have hyT : (y : T) ∈ I.interior T := (h₁.mem_interior_iff _).1 y.property
  have hy₂ : (y : C) ∈ I₂.interior C := (h₂.mem_interior_iff _).2 hyT
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [stalkFunctor_map_sliceOrientationSheafIso_hom h₁ k y,
    stalkFunctor_map_sliceOrientationSheafIso_hom h₂ k ⟨(y : C), hy₂⟩,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
  exact (Module.Invertible.linearMapEquivOfEquivTensor_comp _ _ LinearMap.id _
    (fun t ↦ h₂.orientationSheafStalkEquiv_apply_eq_of_interior_eq k h₁
      (h₂.interior_eq.trans h₁.interior_eq.symm) y hyT hy₂ y.property t) _).symm

end IsNormalCoordinate

end SymplecticGeometry

end
