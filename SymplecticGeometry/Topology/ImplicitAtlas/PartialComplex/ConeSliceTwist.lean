/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.FlatCoefficients
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceTwist
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# `𝓗⁰` of the relative cone on the slice, twisted by an orientation line

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring and `I ⊆ J ⊆ B` finite sets of indices. Write `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `N ⊆ F × Y_IJ` for the boundary slice `deformationSliceBoundary`,
`o_S = k ⊗ o(E_S)`, `e_I = dim E_I` and `m_B = dim E_B`. The absolute partial slice complex is a
retract of the relative cone of `N ⊆ F × Y_IJ` along the supports
`deformationSlice⁻¹ Z_K = {0} × L_K`, in degree `d + m_B`, with coefficients in `o_B^∨`
(`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualSliceComplexRetract`). This file
identifies `H⁰` of that relative cone, as a K-presheaf on `X`, with `H⁰` of the relative cone of
`∂Y_IJ ⊆ Y_IJ` along `L_K` with coefficients in `k`, tensored with `o_I^∨`. It is the form for
relative cones of `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso`
(`PartialComplex/SliceTwist.lean`), and is built in the same way.

* **The boundary of the slice.** The set `∂Y_IJ` of the points of `Y_IJ` over the boundary
  `∂X_J` is the range of the inclusion
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion` of the slice of the
  boundary atlas, and the boundary slice is `univ ×ˢ ∂Y_IJ`
  (`TauCeti.ImplicitAtlasWithBoundary.univ_prod_range_regLocusSliceBoundaryAtlasInclusion`,
  from `TauCeti.ImplicitAtlasWithBoundary.range_prodMap_regLocusSliceBoundaryAtlasInclusion`).
* **The slice.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso` is
  the isomorphism, for natural numbers `a = d + e_I` and `n = d + m_B`. After the equalities
  `N = univ ×ˢ ∂Y_IJ`, `deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + a = n`
  (`Module.finrank_pi_sdiff_add_eq_of_intCast_eq`), it is
  `SymplecticGeometry.relativeConeOrientationLineCrossTensorIso` for the closed supports `L_K`
  and the isomorphism `H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨` of the Koszul-signed splitting of `o_B`
  (`Representation.orientationSplittingKoszulTensorDualNatIso`), with no further sign. The sign
  `(-1)^(dim F · a)` of the cross product on relative cones is part of
  `SymplecticGeometry.relativeConeOrientationLineCrossOf`. The case `d + e_I = 0` needs no separate
  treatment: the construction uses only that each `L_K` is closed.
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso_hom_app_comp`
  gives its components: followed by the cross product with the orientation line of `F`
  tensored with `o_I^∨`, the component at `K` is the inverse of the change of coefficients
  `H⁰(cone; k) ⊗ o_B^∨ ≅ H⁰(cone; o_B^∨)` followed by the splitting.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.A (homology with flat
  coefficients) and Section 3.B (the relative cross product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-! ### The boundary of the slice -/

/-- The boundary slice `N ⊆ E_(B ∖ I) × Y_IJ` is the product of `E_(B ∖ I)` with the boundary
`∂Y_IJ` of the slice, the range of the inclusion `regLocusSliceBoundaryAtlasInclusion` of the
slice of the boundary atlas. -/
theorem univ_prod_range_regLocusSliceBoundaryAtlasInclusion {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (univ : Set ((α : ↥(B \ I)) → E α)) ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) =
      𝒜.deformationSliceBoundary hIJ hJB := by
  rw [← range_id, ← range_prodMap]
  exact 𝒜.range_prodMap_regLocusSliceBoundaryAtlasInclusion hIJ hJB

/-! ### The isomorphism on the slice -/

variable (k : Type w) [CommRing k]

/-- **`𝓗⁰` of the relative cone on the slice with coefficients in the dual orientation line of
`E_B`.** Let `F = E_(B ∖ I)`, `Y_IJ = regLocusSlice hIJ`, `N ⊆ F × Y_IJ` the boundary slice,
`∂Y_IJ ⊆ Y_IJ` the boundary of the slice (the range of
`regLocusSliceBoundaryAtlasInclusion`) and `o_S = k ⊗ o(E_S)`. For natural numbers
`a = d + dim E_I` and `n = d + dim E_B`, the isomorphism of K-presheaves of `k`-modules on a
Hausdorff `X`, natural in the compact set `K`, from `K ↦ H⁰` of the relative cone of
`N ⊆ F × Y_IJ` along `deformationSlice⁻¹ Z_K` in degree `n` with coefficients `o_B^∨` to
`K ↦ (H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` in degree `a` with coefficients
`k) ⊗ o_I^∨`. It is `relativeConeOrientationLineCrossTensorIso` for the supports `L_K` and the
isomorphism `H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨` of the Koszul-signed splitting of `o_B`
(`Representation.orientationSplittingKoszulTensorDualNatIso`), after the equalities
`N = univ ×ˢ ∂Y_IJ`, `deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + a = n`. -/
def deformationSliceRelativeConeHomologyIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    relativeConeKPresheafOf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB) n ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ≅
      (relativeConeKPresheafOf (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) a ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙
        tensorRight
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) :=
  eqToIso (by
    rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
      ← prodSupportOf_deformationSliceZeroSupportHom,
      ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
      Representation.dualOrientationLine_obj, Nat.cast_add]) ≪≫
    relativeConeOrientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
      (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)

theorem deformationSliceRelativeConeHomologyIso_def [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn =
      eqToIso (by
        rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
          ← prodSupportOf_deformationSliceZeroSupportHom,
          ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
          Representation.dualOrientationLine_obj, Nat.cast_add]) ≪≫
        relativeConeOrientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) :=
  (rfl)

/-- **The components of `deformationSliceRelativeConeHomologyIso`**, in the degree
`n = dim F + a`: at a compact set `K`, the identification of the relative cone of
`N ⊆ F × Y_IJ` along `deformationSlice⁻¹ Z_K` with the equal relative cone of
`univ ×ˢ ∂Y_IJ ⊆ F × Y_IJ` along `{0} × L_K`, followed by the component of
`relativeConeOrientationLineCrossTensorIso`. -/
theorem deformationSliceRelativeConeHomologyIso_hom_app [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K =
      eqToHom (by
        rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
          ← prodSupportOf_deformationSliceZeroSupportHom, Representation.dualOrientationLine_obj,
          Nat.cast_add]) ≫
        (relativeConeOrientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)).hom.app K := by
  rw [deformationSliceRelativeConeHomologyIso_def, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app]

/-- **`deformationSliceRelativeConeHomologyIso` followed by the cross product**, in the degree
`n = dim F + a`. At a compact set `K`, the component of the isomorphism followed by the cross
product with the orientation line of `F` on relative cones
(`SymplecticGeometry.relativeConeOrientationLineCrossOf`), tensored with `o_I^∨`, is the
identification of the relative cone of `N ⊆ F × Y_IJ` along `deformationSlice⁻¹ Z_K` with the
equal relative cone of `univ ×ˢ ∂Y_IJ ⊆ F × Y_IJ` along `{0} × L_K`, then the inverse of the
change of coefficients `H⁰(cone; k) ⊗ o_B^∨ ≅ H⁰(cone; o_B^∨)`, then the Koszul-signed splitting
`H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨`. -/
theorem deformationSliceRelativeConeHomologyIso_hom_app_comp [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K ≫
        ((relativeConeOrientationLineCrossOf k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)).app K ▷
          ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) =
      eqToHom (by
        rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
          ← prodSupportOf_deformationSliceZeroSupportHom, Representation.dualOrientationLine_obj,
          Nat.cast_add]) ≫
        (relativeConeHomologyZeroTensorIso
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a)
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))) :).inv.app
            K ≫
        (Representation.orientationSplittingKoszulTensorDualNatIso ρ k
          (hIJ.trans hJB)).hom.app _ := by
  rw [deformationSliceRelativeConeHomologyIso_hom_app, Category.assoc,
    relativeConeOrientationLineCrossTensorIso_hom_app_comp]

end TauCeti.ImplicitAtlasWithBoundary
