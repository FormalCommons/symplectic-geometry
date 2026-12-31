/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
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

Here `∂Y_IJ` is the range of the inclusion
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceBoundaryAtlasInclusion` of the slice of the
boundary atlas.

* **The slice.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso` is
  the isomorphism, for natural numbers `a = d + e_I` and `n = d + m_B`. After the equalities
  `N = univ ×ˢ ∂Y_IJ`
  (`TauCeti.ImplicitAtlasWithBoundary.univ_prod_range_regLocusSliceBoundaryAtlasInclusion`, in
  `DeformationSpace/Slice/Basic.lean`), `deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + a = n`
  (`Module.finrank_pi_sdiff_add_eq_of_intCast_eq`), it is
  `SymplecticGeometry.relativeConeOrientationLineCrossTensorIso` for the closed supports `L_K`
  and the isomorphism `H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨` of the Koszul-signed splitting of `o_B`
  (`Representation.orientationSplittingKoszulTensorDualNatIso`), with no further sign. The sign
  `(-1)^(dim F · a)` of the cross product on relative cones is part of
  `SymplecticGeometry.relativeConeOrientationLineCrossOf`. The case `d + e_I = 0` needs no separate
  treatment: the construction uses only that each `L_K` is closed.
* **Its components.**
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso_hom_app` gives the
  component at `K`: an `eqToHom` along the equalities above, then the component of
  `SymplecticGeometry.relativeConeOrientationLineCrossTensorIso`.
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso_hom_app_comp` is
  its composite with the cross product with the orientation line of `F`, tensored with `o_I^∨`:
  that `eqToHom`, then the inverse of the change of coefficients
  `H⁰(cone; k) ⊗ o_B^∨ ≅ H⁰(cone; o_B^∨)`, then the splitting.
* **Equivariance.**
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyIso_hom_app_equivariant`
  shows that each component intertwines the actions of `g ∈ Γ_B`: on the source, the map of
  relative cones induced by `deformationSliceMulAction` followed by the change of coefficients
  along the action of `g` on `o_B^∨`; on the target, the map of relative cones induced by the
  action of the restriction of `g` to `Γ_J` on `Y_IJ`, tensored with the action of its
  restriction to `Γ_I` on `o_I^∨`. It is the form for relative cones of
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso_hom_app_equivariant`, and
  follows from the naturality of `SymplecticGeometry.relativeConeOrientationLineCrossTensorIso`
  for the product map `ρ g × g`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction_smul_eq_prodMap`).
* **The target as representations of `Γ_J`.** An element `h ∈ Γ_J` acts on `Y_IJ` by
  `MonoidHom.restrictHomeomorph` of `regLocusAct J`. This action keeps `∂Y_IJ`, as `Γ_J` keeps
  `∂X_J`
  (`mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion`, in `Boundary/Slice/Basic.lean`),
  and the complement of each `L_K`
  (`TauCeti.ImplicitAtlasWithBoundary.preimage_regLocusAct_deformationSliceZeroSupportHom_subset`),
  so it induces maps of relative cones (`SymplecticGeometry.relativeConeKPresheafOfMap`).
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeAct` collects them into a monoid hom
  from `Γ_J` to the endomorphisms of the relative cone.
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeHomology` is the K-presheaf of `H⁰`
  of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K`, with coefficients `k`, on which `Γ_J` acts
  by these maps, through `CategoryTheory.SingleObj.functor`.
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomology` is its tensor product
  with `o_I^∨`, on which `Γ_J` acts through `Γ_J → Γ_I`. They are the forms
  for relative cones of `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceLocalHomology` and
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology`
  (`PartialComplex/SliceTwist.lean`), and are built in the same way.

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

/-! ### Compatibility with the actions of `Γ_B` -/

open HomologicalComplex in
/-- **`deformationSliceRelativeConeHomologyIso` is compatible with the actions of `Γ_B`.** Let
`F = E_(B ∖ I)`, `n = dim F + a`, `M = (k ⊗ o(E_B))^∨` and `g ∈ Γ_B`. On the source, `H⁰` of the
relative cone of `N ⊆ F × Y_IJ` along `deformationSlice⁻¹ Z_K` in degree `n` with coefficients
`M`, let `g` act by the map of relative cones induced by its action `deformationSliceMulAction`
on `F × Y_IJ`, followed by the change of coefficients along its action on `M`. On the target
`H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`, let `g` act by the map of relative cones induced
by the action `MonoidHom.restrictHomeomorph` of its restriction to `Γ_J` on `Y_IJ`, tensored with
the action of its restriction to `Γ_I` on `o_I^∨`. Then at each compact set `K`, the component
of `deformationSliceRelativeConeHomologyIso` intertwines the two actions. -/
theorem deformationSliceRelativeConeHomologyIso_hom_app_equivariant [T2Space X]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (g : (α : B) → Γ α) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
    homologyMap ((relativeConeKPresheafOfMap ⟨(g • ·), continuous_const_smul g⟩
        (fun q hq ↦ (smul_mem_deformationSliceBoundary_iff g q).2 hq)
        (fun K ↦ compl_subset_compl.1
          (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K).subset_preimage)
        ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ)
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))).app K) 0 ≫
      homologyMap ((relativeConeKPresheafOfCoefficientMap (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB)
        ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ)
        ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _)
          g)).app K) 0 ≫
      (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K =
    (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K ≫
      (homologyMap ((relativeConeKPresheafOfMap
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            (Finset.restrict₂ hJB g)).toContinuousMap
          (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ
            (Finset.restrict₂ hJB g))
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
            (Finset.restrict₂ hJB g)) a (ModuleCat.of k k)).app K) 0 ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ (hIJ.trans hJB) g)) := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  let L := (Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).toContinuousLinearEquiv
    (Finset.restrict₂ Finset.sdiff_subset g)
  let h := (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
    (Finset.restrict₂ hJB g)
  let Lc : C((α : ↥(B \ I)) → E α, (α : ↥(B \ I)) → E α) :=
    ContinuousMap.ofClass (L : ((α : ↥(B \ I)) → E α) →L[ℝ] ((α : ↥(B \ I)) → E α))
  let V := (partialVirtualCoefficients ρ k B).obj (SingleObj.star _)
  let u := (partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _) g
  let Z := 𝒜.deformationSliceZeroSupportHom hIJ hJB
  have hN := Lc.mapsTo_prodMap_univ_prod
    (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ
      (Finset.restrict₂ hJB g))
  have hZ := preimage_prodMap_prodSupportOf_subset (j := h.toContinuousMap)
    (L.toHomeomorph.preimage_singleton_subset_of_apply_eq (map_zero L))
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
      (Finset.restrict₂ hJB g))
  have hnat := relativeConeOrientationLineCrossTensorIso_hom_app_naturality k
    ((α : ↥(B \ I)) → E α) (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a Z Z
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) L h.toContinuousMap
    (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ
      (Finset.restrict₂ hJB g))
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
      (Finset.restrict₂ hJB g)) u
    ((partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Finset.restrict₂ (hIJ.trans hJB) g))
    (Representation.whiskerLeft_map_comp_orientationSplittingKoszulTensorDualNatIso_hom_app ρ k
      (hIJ.trans hJB) g) K
  -- The component is an `eqToHom` along the equalities `N = univ ×ˢ ∂Y_IJ`,
  -- `deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + a = n`, then the component of
  -- `relativeConeOrientationLineCrossTensorIso`. These equalities are generalized, so that they
  -- can be substituted, and the component of the latter is replaced by any morphism `T`.
  have key : ∀ (N' : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) = N')
      (S' : Compacts (TopCat.of X) →o Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : prodSupportOf {(0 : (α : ↥(B \ I)) → E α)} Z = S')
      (n' : ℤ) (_ : ((finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) + (a : ℤ) = n')
      (j : C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ,
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : Lc.prodMap h.toContinuousMap = j)
      (hjN : MapsTo j N' N') (hjS : ∀ K, j ⁻¹' S' K ⊆ S' K)
      (hobj : (relativeConeKPresheafOf V N' S' n' ⋙
          homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj K =
        (relativeConeKPresheafOf V (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)} Z)
          (((finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) + (a : ℤ)) ⋙
          homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj K)
      {Q : ModuleCat.{w} k} (T : (relativeConeKPresheafOf V
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)} Z)
          (((finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) + (a : ℤ)) ⋙
          homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj K ⟶ Q) (R : Q ⟶ Q),
      T ≫ R = homologyMap ((relativeConeKPresheafOfMap
            (Lc.prodMap h.toContinuousMap) hN hZ
            (((finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) + (a : ℤ)) V).app K) 0 ≫
          homologyMap ((relativeConeKPresheafOfCoefficientMap
            (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)} Z)
            (((finrank ℝ ((α : ↥(B \ I)) → E α) : ℕ) : ℤ) + (a : ℤ)) u).app K) 0 ≫ T →
      homologyMap ((relativeConeKPresheafOfMap j hjN hjS n' V).app K) 0 ≫
          homologyMap ((relativeConeKPresheafOfCoefficientMap N' S' n' u).app K) 0 ≫
          eqToHom hobj ≫ T =
        (eqToHom hobj ≫ T) ≫ R := by
    rintro _ rfl _ rfl _ rfl _ rfl _ _ _ _ _ _ hT
    rw [eqToHom_refl, Category.id_comp, hT]
  rw [deformationSliceRelativeConeHomologyIso_hom_app]
  exact key _ (𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB) _
    (prodSupportOf_deformationSliceZeroSupportHom ..) _ (Nat.cast_add ..).symm _
    (𝒜.deformationSliceMulAction_smul_eq_prodMap hIJ hJB g).symm _ _ _ _ _ hnat

/-! ### `𝓗⁰` of the relative cone of the slice as representations of `Γ_J` -/

/-- **The action of `Γ_J` on the relative cone of the slice**: the monoid hom sending
`h ∈ Γ_J` to the endomorphism of the K-presheaf `K ↦` relative cone of `∂Y_IJ ⊆ Y_IJ` along
`L_K` in degree `a` with coefficients `k` induced by the action of `h` on `Y_IJ`. -/
-- The body is exposed so that `regLocusSliceRelativeConeHomology` is definitionally built from
-- the maps of relative cones.
@[expose]
def regLocusSliceRelativeConeAct {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    ((α : J) → Γ α) →* End (relativeConeKPresheafOf (ModuleCat.of k k)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB) a) where
  toFun h := .of (relativeConeKPresheafOfMap
    ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
      h).toContinuousMap
    (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h) a
    (ModuleCat.of k k))
  map_one' := by
    ext1
    dsimp only [End.of]
    refine Eq.trans ?_ (relativeConeKPresheafOfMap_id a (ModuleCat.of k k)
      (mapsTo_id _) (fun _ ↦ subset_rfl))
    congr 1
    rw [map_one, Homeomorph.ofClass_one]
  map_mul' g h := by
    ext1
    dsimp only [End.of]
    refine Eq.trans ?_ (relativeConeKPresheafOfMap_comp _ _ _ a _ _ _ _).symm
    congr 1
    rw [map_mul, Homeomorph.ofClass_mul]

theorem regLocusSliceRelativeConeAct_apply {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) (h : (α : J) → Γ α) :
    𝒜.regLocusSliceRelativeConeAct k hIJ hJB a h =
      End.of (relativeConeKPresheafOfMap
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap
        (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)
        (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h) a
        (ModuleCat.of k k)) :=
  (rfl)

/-- **`𝓗⁰` of the relative cone of the slice as representations of `Γ_J`**: the K-presheaf
`K ↦ H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` in degree `a` with coefficients `k`,
on which `h ∈ Γ_J` acts by the map of relative cones induced by its action on `Y_IJ`, and whose
restrictions are those of the relative cone. It is `H⁰` of the functor
`SingleObj Γ_J ⥤ (K-presheaves of complexes)` given by `regLocusSliceRelativeConeAct`, with its
arguments swapped. -/
-- The body is exposed so that its values and maps are definitionally `H⁰` of the relative cones
-- and the maps between them, as for `regLocusSliceLocalHomology`.
@[expose]
def regLocusSliceRelativeConeHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) :=
  (SingleObj.functor (𝒜.regLocusSliceRelativeConeAct k hIJ hJB a) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).flip

/-- The value of `regLocusSliceRelativeConeHomology` at a compact set `K` is `H⁰` of the
relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` in degree `a`. -/
@[simp]
theorem regLocusSliceRelativeConeHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a).obj K).obj Y =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj
        ((relativeConeKPresheafOf (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) a).obj K) :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` by the
map that the morphism of relative cones induced by its action on `Y_IJ` gives on `H⁰`. -/
theorem regLocusSliceRelativeConeHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
        ((relativeConeKPresheafOfMap
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            h).toContinuousMap
          (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h) a
          (ModuleCat.of k k)).app K) :=
  (rfl)

/-- The restrictions of `regLocusSliceRelativeConeHomology` are the maps on `H⁰` of the
restrictions of the relative cone along `L_L ⊆ L_K`. -/
theorem regLocusSliceRelativeConeHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L)
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a).map f).app Y =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
        ((relativeConeKPresheafOf (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) a).map f) :=
  (rfl)

/-- **The twisted `𝓗⁰` of the relative cone of the slice as representations of `Γ_J`**: the
K-presheaf `K ↦ H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`, the tensor product of
`regLocusSliceRelativeConeHomology` with the dual orientation line `o_I^∨ = (k ⊗ o(E_I))^∨`, on
which `Γ_J` acts through `Γ_J → Γ_I`. -/
-- The body is exposed for the same reason as that of `regLocusSliceRelativeConeHomology`.
@[expose]
def regLocusSliceTwistedRelativeConeHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) :=
  𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
    (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I)

theorem regLocusSliceTwistedRelativeConeHomology_def {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) :
    𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a =
      𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
        (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I) :=
  (rfl)

/-- The value of `regLocusSliceTwistedRelativeConeHomology` at a compact set `K` is the tensor
product of `H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along `L_K` with `o_I^∨`. -/
@[simp]
theorem regLocusSliceTwistedRelativeConeHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K).obj Y =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj
          ((relativeConeKPresheafOf (ModuleCat.of k k)
            (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (𝒜.deformationSliceZeroSupportHom hIJ hJB) a).obj K) ⊗
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨` by the tensor
product of the map induced by its action on `Y_IJ` with the action of its image in `Γ_I`. -/
theorem regLocusSliceTwistedRelativeConeHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
          ((relativeConeKPresheafOfMap
            ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
              h).toContinuousMap
            (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ h)
            (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h) a
            (ModuleCat.of k k)).app K) ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ hIJ h) := by
  rw [← Finset.coe_restrict₂MonoidHom Γ hIJ]
  rfl

/-- The restrictions of `regLocusSliceTwistedRelativeConeHomology` are the maps on `H⁰` of the
restrictions of the relative cone along `L_L ⊆ L_K`, tensored with the identity of `o_I^∨`. -/
theorem regLocusSliceTwistedRelativeConeHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L)
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).map f).app Y =
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map
          ((relativeConeKPresheafOf (ModuleCat.of k k)
            (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (𝒜.deformationSliceZeroSupportHom hIJ hJB) a).map f) ▷
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
