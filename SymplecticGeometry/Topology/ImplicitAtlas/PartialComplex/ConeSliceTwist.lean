/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.AbsoluteSliceHomology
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
* **The connecting morphisms.** For `a = q + 1` and `n = n' + 1`,
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceBoundaryLocalHomologyIso` is the slice
  isomorphism on the local homology of the boundary slice:
  `H_n'(N, N ∖ deformationSlice⁻¹ Z_K; o_B^∨) ≅ H_q(∂Y_IJ, ∂Y_IJ ∖ L_K; k) ⊗ o_I^∨`. After the
  equalities above, it is the inverse of the map of local homology induced by the homeomorphism
  `F × ∂Y_IJ → univ ×ˢ ∂Y_IJ` (`SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdNatIso`),
  then `SymplecticGeometry.orientationLineCrossTensorIso` for `∂Y_IJ` with the same splitting; it
  is the form for the boundary slice of
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso`.
  `deformationSliceRelativeConeHomologyIso_hom_app_comp_relativeConeHomologyZeroδ`
  shows that the two slice isomorphisms commute with the connecting morphisms
  `SymplecticGeometry.relativeConeHomologyZeroδ` up to the sign `(-1)^(dim F)`. It is the square
  `relativeConeOrientationLineCrossTensorIso_hom_app_comp_relativeConeHomologyZeroδ`
  for `∂Y_IJ`, transported along those equalities.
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
* **As representations of `Γ_B`.** The source of the slice isomorphism is, at each `K`, the value
  at the one object of `SingleObj Γ_B` of the mapping cone functor of the map of chain actions
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceChainActionInclusion`, up to
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceConeIso`: the map of mapping cones along
  Tau Ceti's `TopPair.diagonalChainAction_obj_eq`, in the degree `d + ∑_(α ∈ B) dim E_α`
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceConeIso_hom`), which these
  identifications turn into the inclusion whose cone is the relative cone
  (`absolutePartialSliceChainActionInclusion_app_app_comp_eqToHom`). Through
  `CochainComplex.mappingCone.map_comp_map`, it turns the action of `g ∈ Γ_B` into the map of
  relative cones induced by `g` followed by the change of coefficients along `g`
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceConeIso_hom_naturality`, from Tau Ceti's
  `TopPair.diagonalChainAction_map_comp_eqToHom`), and commutes with the restrictions
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceConeIso_hom_naturality_restriction`).
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyActionIso` is then an
  isomorphism of functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_B ⥤ ModuleCat k)` from `H⁰` of those
  mapping cones to the pullback of `regLocusSliceTwistedRelativeConeHomology` along the
  restriction `Γ_B → Γ_J`, whose components are those of the slice isomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceRelativeConeHomologyActionIso_hom_app_app`).
  It is the form for relative cones of
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyActionIso`, and its limit has
  the source `TauCeti.ImplicitAtlasWithBoundary.absolutePartialSliceInvariantHomology` in
  degree `0` (`PartialComplex/AbsoluteSliceHomology.lean`).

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

/-- **`H⁰` of the relative cone of `N ⊆ F × Y_IJ` along the preimages of the deformation slice,
as `H⁰` of the relative cone of `univ ×ˢ ∂Y_IJ` along `{0} × L_K`.** Let `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `∂Y_IJ` the range of `regLocusSliceBoundaryAtlasInclusion` and
`o_S = k ⊗ o(E_S)`. For natural numbers `a = d + dim E_I` and `n = d + dim E_B`, the functor
`K ↦ H⁰` of the relative cone of `N ⊆ F × Y_IJ` along `deformationSlice⁻¹ Z_K` in degree `n` with
coefficients `o_B^∨` is the functor `K ↦ H⁰` of the relative cone of
`univ ×ˢ ∂Y_IJ ⊆ F × Y_IJ` along `{0} × L_K` in degree `dim F + a` with the same coefficients,
read as the dual of `k ⊗ o(E_B)`. -/
theorem deformationSliceBoundary_relativeConeKPresheafOf_homology_eq {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    relativeConeKPresheafOf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB) n ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 =
      relativeConeKPresheafOf
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 := by
  rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
    ← prodSupportOf_deformationSliceZeroSupportHom,
    ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
    Representation.dualOrientationLine_obj, Nat.cast_add]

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
  eqToIso
    (𝒜.deformationSliceBoundary_relativeConeKPresheafOf_homology_eq k hIJ hJB ha hn) ≪≫
    relativeConeOrientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) a
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
      (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)

theorem deformationSliceRelativeConeHomologyIso_def [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn =
      eqToIso
        (𝒜.deformationSliceBoundary_relativeConeKPresheafOf_homology_eq k hIJ hJB ha hn) ≪≫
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
      eqToHom (Functor.congr_obj
        (𝒜.deformationSliceBoundary_relativeConeKPresheafOf_homology_eq k hIJ hJB ha hn) K) ≫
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
      eqToHom (Functor.congr_obj
        (𝒜.deformationSliceBoundary_relativeConeKPresheafOf_homology_eq k hIJ hJB ha hn) K) ≫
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

/-! ### The boundary slice and the connecting morphisms -/

/-- **The local homology of the boundary slice `N` along the preimages of the deformation slice,
as local homology of `univ ×ˢ ∂Y_IJ` along `{0} × L_K`.** Let `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `∂Y_IJ` the range of `regLocusSliceBoundaryAtlasInclusion` and
`o_S = k ⊗ o(E_S)`. For natural numbers `q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`, the
functor `K ↦ H_n(N, N ∖ deformationSlice⁻¹ Z_K; o_B^∨)` is the functor
`K ↦ H_(dim F + q)(univ ×ˢ ∂Y_IJ, univ ×ˢ ∂Y_IJ ∖ {0} × L_K; o_B^∨)`, the coefficients `o_B^∨`
read as the dual of `k ⊗ o(E_B)`. -/
theorem deformationSliceBoundary_localHomologyFunctor_eq {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {q n : ℕ} (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB)).monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundary hIJ hJB) n =
      (relativeConeSupportOf (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))).monotone.functor.op ⋙
        localHomologyFunctor
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) :
            Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q) := by
  have h := finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn
  rw [← 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB,
    ← prodSupportOf_deformationSliceZeroSupportHom,
    show n = finrank ℝ ((α : ↥(B \ I)) → E α) + q by omega, Representation.dualOrientationLine_obj]

/-- **The local homology of the boundary slice with coefficients in the dual orientation line of
`E_B`.** Let `F = E_(B ∖ I)`, `Y_IJ = regLocusSlice hIJ`, `N ⊆ F × Y_IJ` the boundary slice,
`∂Y_IJ ⊆ Y_IJ` the boundary of the slice (the range of `regLocusSliceBoundaryAtlasInclusion`)
and `o_S = k ⊗ o(E_S)`. For natural numbers `q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`, the
isomorphism of K-presheaves of `k`-modules on a Hausdorff `X`, natural in the compact set `K`,
`H_n(N, N ∖ deformationSlice⁻¹ Z_K; o_B^∨) ≅ H_q(∂Y_IJ, ∂Y_IJ ∖ L_K; k) ⊗ o_I^∨`. After the
equalities `N = univ ×ˢ ∂Y_IJ`, `deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + q = n`, it is
the inverse of the map of local homology induced by the homeomorphism `F × ∂Y_IJ → univ ×ˢ ∂Y_IJ`
(`SymplecticGeometry.localHomologyProdSubtypeToSubtypeProdNatIso`), followed by
`orientationLineCrossTensorIso` for `∂Y_IJ` and the supports `∂Y_IJ ∩ L_K`, with the isomorphism
`H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨` of the Koszul-signed splitting of `o_B`
(`Representation.orientationSplittingKoszulTensorDualNatIso`). It is the form for the boundary
slice of `deformationSliceLocalHomologyIso`. -/
def deformationSliceBoundaryLocalHomologyIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {q n : ℕ} (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    (relativeConeSupportOf (𝒜.deformationSliceBoundary hIJ hJB)
        (𝒜.deformationSliceSupportHom hIJ hJB)).monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundary hIJ hJB) n ≅
      (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)).monotone.functor.op ⋙
        localHomologyFunctor (𝟙_ (ModuleCat.{w} k))
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q ⋙
          tensorRight
            (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) :=
  eqToIso (𝒜.deformationSliceBoundary_localHomologyFunctor_eq k hIJ hJB ha hn) ≪≫
    (localHomologyProdSubtypeToSubtypeProdNatIso (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
      {(0 : (α : ↥(B \ I)) → E α)} (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).symm ≪≫
    orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
      (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
      (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
        (𝒜.deformationSliceZeroSupportHom hIJ hJB))
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
      (fun K ↦
        isClosed_relativeConeSupportOf (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB K))

theorem deformationSliceBoundaryLocalHomologyIso_def [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {q n : ℕ}
    (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSliceBoundaryLocalHomologyIso k hIJ hJB ha hn =
      eqToIso (𝒜.deformationSliceBoundary_localHomologyFunctor_eq k hIJ hJB ha hn) ≪≫
        (localHomologyProdSubtypeToSubtypeProdNatIso
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          {(0 : (α : ↥(B \ I)) → E α)} (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).symm ≪≫
        orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
          (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (fun K ↦
            isClosed_relativeConeSupportOf (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB K)) :=
  (rfl)

/-- **The components of `deformationSliceBoundaryLocalHomologyIso`**: at a compact set `K`, the
identification of the local homology of `N` along `deformationSlice⁻¹ Z_K` with the equal local
homology of `univ ×ˢ ∂Y_IJ` along `{0} × L_K`, then the inverse of the map of local homology
induced by the homeomorphism `F × ∂Y_IJ → univ ×ˢ ∂Y_IJ`, then the component of
`orientationLineCrossTensorIso`. -/
theorem deformationSliceBoundaryLocalHomologyIso_hom_app [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {q n : ℕ}
    (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceBoundaryLocalHomologyIso k hIJ hJB ha hn).hom.app K =
      eqToHom (Functor.congr_obj
        (𝒜.deformationSliceBoundary_localHomologyFunctor_eq k hIJ hJB ha hn) K) ≫
        (@asIso _ _ _ _ _ (isIso_localHomologyMap_prodSubtypeToSubtypeProd
          (X := (α : ↥(B \ I)) → E α) (T := {(0 : (α : ↥(B \ I)) → E α)})
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))) K.unop
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q))).inv ≫
        (orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
          (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (fun K ↦ isClosed_relativeConeSupportOf
            (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB K))).hom.app K := by
  rw [deformationSliceBoundaryLocalHomologyIso_def, Iso.trans_hom, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.comp_app, eqToIso.hom, eqToHom_app, Iso.symm_hom,
    localHomologyProdSubtypeToSubtypeProdNatIso_inv_app]
  -- The two sides differ only in how the objects between the maps are written: as values of the
  -- functors, and as local homology groups.
  rfl

/-- **`deformationSliceBoundaryLocalHomologyIso` followed by the cross product.** At a compact
set `K`, the component of the isomorphism followed by the cross product with the orientation line
of `F` (`SymplecticGeometry.orientationLineCrossKPresheafHomOf`) for `∂Y_IJ`, tensored with
`o_I^∨`, is the identification of the local homology of `N` along `deformationSlice⁻¹ Z_K` with
that of `univ ×ˢ ∂Y_IJ` along `{0} × L_K`, then the inverse of the map of local homology induced by
`F × ∂Y_IJ → univ ×ˢ ∂Y_IJ`, then the inverse of the change of coefficients
`H(k) ⊗ o_B^∨ ≅ H(o_B^∨)`, then the Koszul-signed splitting `H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨`. -/
theorem deformationSliceBoundaryLocalHomologyIso_hom_app_comp [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {q n : ℕ}
    (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceBoundaryLocalHomologyIso k hIJ hJB ha hn).hom.app K ≫
        ((orientationLineCrossKPresheafHomOf k ((α : ↥(B \ I)) → E α)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ)) q
          (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))).app K ▷
          ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) =
      eqToHom (Functor.congr_obj
        (𝒜.deformationSliceBoundary_localHomologyFunctor_eq k hIJ hJB ha hn) K) ≫
        (@asIso _ _ _ _ _ (isIso_localHomologyMap_prodSubtypeToSubtypeProd
          (X := (α : ↥(B \ I)) → E α) (T := {(0 : (α : ↥(B \ I)) → E α)})
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))) K.unop
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q))).inv ≫
        (localHomologyTensorNatIso
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (((α : ↥(B \ I)) → E α) × range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).inv.app
            ((prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
              (relativeConeSupportOf (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
                (𝒜.deformationSliceZeroSupportHom hIJ hJB))).monotone.functor.op.obj K) ≫
        (Representation.orientationSplittingKoszulTensorDualNatIso ρ k
          (hIJ.trans hJB)).hom.app _ := by
  rw [deformationSliceBoundaryLocalHomologyIso_hom_app]
  -- `Category.assoc` does not rewrite here, since the objects between the maps are written in two
  -- ways, so the steps are combined by `exact`.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (orientationLineCrossTensorIso_hom_app_comp ..))))

/-- **The sign `(-1)^(dim F)` of the connecting morphisms on the slice.** Let `F = E_(B ∖ I)`,
`N ⊆ F × Y_IJ` the boundary slice and `∂Y_IJ ⊆ Y_IJ` the boundary of the slice, and take natural
numbers `q + 1 = d + dim E_I` and `n + 1 = d + dim E_B`. At a compact set `K`, the component of
`deformationSliceRelativeConeHomologyIso`, followed by the connecting morphism
`H⁰(cone of ∂Y_IJ ⊆ Y_IJ along L_K; k) ⟶ H_q(∂Y_IJ, ∂Y_IJ ∖ L_K; k)` tensored with `o_I^∨`, is
`(-1)^(dim F)` times the connecting morphism of the cone of `N ⊆ F × Y_IJ` along
`deformationSlice⁻¹ Z_K` with coefficients `o_B^∨`, followed by the component of
`deformationSliceBoundaryLocalHomologyIso`. It is
`relativeConeOrientationLineCrossTensorIso_hom_app_comp_relativeConeHomologyZeroδ` for `∂Y_IJ`
and the supports `L_K`, read through the equalities `N = univ ×ˢ ∂Y_IJ`,
`deformationSlice⁻¹ Z_K = {0} × L_K` and `dim F + q = n`. -/
theorem deformationSliceRelativeConeHomologyIso_hom_app_comp_relativeConeHomologyZeroδ
    [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {q n : ℕ}
    (ha : ((q + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K ≫
        ((relativeConeHomologyZeroδ (ModuleCat.of k k)
          (range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (𝒜.deformationSliceZeroSupportHom hIJ hJB) q).app K ▷
          ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) =
      ((-1 : ℤ) ^ finrank ℝ ((α : ↥(B \ I)) → E α)) •
        ((relativeConeHomologyZeroδ ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
            (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
            n).app K ≫
          (𝒜.deformationSliceBoundaryLocalHomologyIso k hIJ hJB ha hn).hom.app K) := by
  have hm : finrank ℝ ((α : ↥(B \ I)) → E α) + q = n := by
    have := finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn
    omega
  -- The two components are `eqToHom`s along the same equalities, followed by the maps of the
  -- square for `∂Y_IJ`. The equalities are generalized, so that they can be substituted.
  have key : ∀ (V' : ModuleCat.{w} k)
      (_ : ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))) = V')
      (N' : Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) = N')
      (S' : Compacts (TopCat.of X) →o Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
        (𝒜.deformationSliceZeroSupportHom hIJ hJB) = S')
      (m : ℕ) (_ : finrank ℝ ((α : ↥(B \ I)) → E α) + q = m)
      (h₁ : (relativeConeKPresheafOf V' N' S' ((m : ℤ) + 1) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj K =
        (relativeConeKPresheafOf
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (((finrank ℝ ((α : ↥(B \ I)) → E α) + q : ℕ) : ℤ) + 1) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj K)
      (h₂ : ((relativeConeSupportOf N' S').monotone.functor.op ⋙
          localHomologyFunctor V' N' m).obj K =
        ((relativeConeSupportOf (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))).monotone.functor.op ⋙
          localHomologyFunctor
            (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
            (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) :
              Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
            (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).obj K),
      eqToHom h₁ ≫ (relativeConeHomologyZeroδ
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (univ ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
          (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
            (𝒜.deformationSliceZeroSupportHom hIJ hJB))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + q)).app K =
        (relativeConeHomologyZeroδ V' N' S' m).app K ≫ eqToHom h₂ := by
    rintro _ rfl _ rfl _ rfl _ rfl h₁ h₂
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [deformationSliceRelativeConeHomologyIso_def, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Category.assoc,
    relativeConeOrientationLineCrossTensorIso_hom_app_comp_relativeConeHomologyZeroδ,
    deformationSliceBoundaryLocalHomologyIso_hom_app, Preadditive.comp_zsmul,
    reassoc_of% (key _ (Representation.dualOrientationLine_obj ..).symm _
      (𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB) _
      (prodSupportOf_deformationSliceZeroSupportHom ..) _ hm _ _)]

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

/-! ### The slice isomorphism on cones as an isomorphism of representations of `Γ_B` -/

/-- Under the identifications `TopPair.diagonalChainAction_obj_eq` of the values of the diagonal
chain actions with the relative chain complexes, extended to `ℤ`, the component at `K` and at the
object of `SingleObj Γ_B` of `absolutePartialSliceChainActionInclusion` is the inclusion of the
chains of `N` into those of `F × Y_IJ` whose cone is the relative cone. -/
theorem absolutePartialSliceChainActionInclusion_app_app_comp_eqToHom {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K).app (SingleObj.star _) ≫
        ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
          (ModuleCat.{w} k)).map (eqToHom (TopPair.diagonalChainAction_obj_eq
            (partialVirtualCoefficients ρ k B)
            (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) (SingleObj.star _))) =
      ((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
          (ModuleCat.{w} k)).map (eqToHom (TopPair.diagonalChainAction_obj_eq
            (partialVirtualCoefficients ρ k B)
            (P := (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) (SingleObj.star _))) ≫
        (relativeConeInclusion ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).app K := by
  rw [absolutePartialSliceChainActionInclusion_app, Functor.whiskerRight_app]
  let ext := (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
    (ModuleCat.{w} k)
  refine (ext.map_comp _ _).symm.trans ?_
  refine (congrArg ext.map (TopPair.diagonalChainActionMap_app_comp_eqToHom _ _ _)).trans ?_
  refine (ext.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (ComplexShape.Embedding.extendFunctor_map _ _ _).trans ?_
  refine Eq.trans ?_ (relativeConeInclusion_app _ _ _ _ K).symm
  rw [localChainMap_def, deformationSliceBoundaryPairInclusion_app_app]
  -- the inclusion of the boundary slice is `ContinuousMap.subtypeVal`
  rfl

/-- **The cones of the chain actions of the boundary slice are relative cones.** At a compact set
`K`, the value at the object of `SingleObj Γ_B` of the mapping cone functor of the component of
`absolutePartialSliceChainActionInclusion` is isomorphic to the relative cone of `N ⊆ F × Y_IJ`
along `deformationSlice⁻¹ Z_K`, in the degree `d + ∑_(α ∈ B) dim E_α`, with coefficients
`o_B^∨`: the map of mapping cones along the identifications
`TopPair.diagonalChainAction_obj_eq` of the values of the diagonal actions with the relative chain
complexes. -/
def absolutePartialSliceConeIso {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((NatTrans.mappingConeFunctorFunctor
      (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB)).obj K).obj (SingleObj.star _) ≅
    (relativeConeKPresheafOf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj K :=
  CochainComplex.mappingCone.mapIso
    (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
      (ModuleCat.{w} k)).mapIso (eqToIso (TopPair.diagonalChainAction_obj_eq
        (partialVirtualCoefficients ρ k B)
        (P := (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) (SingleObj.star _))))
    (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
      (ModuleCat.{w} k)).mapIso (eqToIso (TopPair.diagonalChainAction_obj_eq
        (partialVirtualCoefficients ρ k B)
        (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) (SingleObj.star _))))
    (𝒜.absolutePartialSliceChainActionInclusion_app_app_comp_eqToHom k hIJ hJB K)

/-- `absolutePartialSliceConeIso` is the map of mapping cones along the identifications
`TopPair.diagonalChainAction_obj_eq`, extended to `ℤ`, on both terms. -/
theorem absolutePartialSliceConeIso_hom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom =
      CochainComplex.mappingCone.map _ _
        (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
          (ModuleCat.{w} k)).map (eqToHom (TopPair.diagonalChainAction_obj_eq
            (partialVirtualCoefficients ρ k B)
            (P := (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) (SingleObj.star _))))
        (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
          (ModuleCat.{w} k)).map (eqToHom (TopPair.diagonalChainAction_obj_eq
            (partialVirtualCoefficients ρ k B)
            (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) (SingleObj.star _))))
        (𝒜.absolutePartialSliceChainActionInclusion_app_app_comp_eqToHom k hIJ hJB K) :=
  (rfl)

/-- `absolutePartialSliceConeIso` intertwines the action of `g ∈ Γ_B` on the mapping cone of the
chain actions with the map of relative cones induced by its action `deformationSliceMulAction` on
`F × Y_IJ`, followed by the change of coefficients along its action on `o_B^∨`. -/
@[reassoc]
theorem absolutePartialSliceConeIso_hom_naturality {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) (g : (α : B) → Γ α)
    (hN : MapsTo (letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      (⟨(g • ·), continuous_const_smul g⟩ : C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ,
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)))
      (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceBoundary hIJ hJB))
    (hZ : ∀ K, (letI := 𝒜.deformationSliceMulAction hIJ hJB
      haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
      (⟨(g • ·), continuous_const_smul g⟩ : C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ,
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))) ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K ⊆
        𝒜.deformationSliceSupportHom hIJ hJB K) :
    ((NatTrans.mappingConeFunctorFunctor
      (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB)).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
        (𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom =
      (𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom ≫
        (relativeConeKPresheafOfMap _ hN hZ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))).app K ≫
        (relativeConeKPresheafOfCoefficientMap (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB) (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
          ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _)
            g)).app K := by
  rw [absolutePartialSliceConeIso_hom, relativeConeKPresheafOfMap_app,
    relativeConeKPresheafOfCoefficientMap_def, NatTrans.mappingConeFunctorMap_app]
  refine (CochainComplex.mappingCone.map_comp_map
    (((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K).naturality g).symm _ _ _ ?_
    ?_).trans
    (congrArg (_ ≫ ·) (CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _))
  -- On each term, `g` acts on the value of the diagonal action by the change of coefficients
  -- followed by the chain map of its action on the pair, which commute.
  all_goals
    let ext := (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
      (ModuleCat.{w} k)
    refine (ext.map_comp _ _).symm.trans ?_
    refine (congrArg ext.map (TopPair.diagonalChainAction_map_comp_eqToHom _ g)).trans ?_
    refine (ext.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (ext.map_comp _ _).trans (Eq.trans ?_ (congr_app
      (localChainKPresheafMap_comp_localChainKPresheafCoefficientMap _ _ _ _ _) K).symm)
    refine congrArg₂ (· ≫ ·) ((ComplexShape.Embedding.extendFunctor_map _ _ _).trans
      (localChainKPresheafCoefficientMap_app _ _ _ K).symm) ?_
    refine (ComplexShape.Embedding.extendFunctor_map _ _ _).trans
      (Eq.trans ?_ (localChainKPresheafMap_app _ _ _ _ K).symm)
    rw [localChainMap_def]
  · -- the action of `g` on the pair on the boundary slice is induced by the restriction to `N`
    -- of its action on `F × Y_IJ` (`coe_deformationSliceBoundaryMulAction_smul`)
    congr 2
    refine TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans
      (Eq.trans ?_ (TopPair.ofSubsetMap_fst _ _).symm))
    exact congrArg TopCat.ofHom (ContinuousMap.ext fun q ↦
      Subtype.ext (coe_deformationSliceBoundaryMulAction_smul g q))
  · rw [deformationSlicePairPresheaf_obj_map]
    -- the two maps of pairs differ only in their proofs that `g • ·` keeps the complements
    rfl

/-- `absolutePartialSliceConeIso` commutes with the restrictions along `K ⟶ L`: those of the
mapping cones of the chain actions, and those of the relative cone. -/
@[reassoc]
theorem absolutePartialSliceConeIso_hom_naturality_restriction {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) :
    ((NatTrans.mappingConeFunctorFunctor
      (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB)).map f).app (SingleObj.star _) ≫
        (𝒜.absolutePartialSliceConeIso k hIJ hJB L).hom =
      (𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom ≫
        (relativeConeKPresheafOf ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map f := by
  rw [absolutePartialSliceConeIso_hom, absolutePartialSliceConeIso_hom,
    relativeConeKPresheafOf_map]
  refine CochainComplex.mappingCone.map_comp_map
    (congr_app ((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).naturality f).symm _) _ _ _
    ?_ ?_
  -- On each term, the restriction is the chain map of the restriction of the pairs.
  all_goals
    let ext := (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
      (ModuleCat.{w} k)
    refine (ext.map_comp _ _).symm.trans ?_
    refine (congrArg ext.map (TopPair.diagonalChainActionMap_app_comp_eqToHom _ _ _)).trans ?_
    refine (ext.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (ComplexShape.Embedding.extendFunctor_map _ _ _).trans ?_
    rw [localChainKPresheaf_map, localChainRestriction_def]
    -- both sides are the chain map of `ofSubsetMap (𝟙 _)`, with the restrictions of the pairs
    -- written as values of the functors on one side
    rfl

/-- The component of `deformationSliceRelativeConeHomologyActionIso` at `K`:
`absolutePartialSliceConeIso` and the identification of the degree `d + ∑_(α ∈ B) dim E_α` with
`n`, on `H⁰`, followed by `deformationSliceRelativeConeHomologyIso`. -/
private def deformationSliceRelativeConeHomologyActionIsoApp [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).obj K).obj
        (SingleObj.star _) ≅
      ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K).obj (SingleObj.star _) :=
  HomologicalComplex.homologyMapIso (𝒜.absolutePartialSliceConeIso k hIJ hJB K ≪≫
      eqToIso (by rw [hn, natCast_finrank_pi_finset])) 0 ≪≫
    (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).app K

/-- The components of `deformationSliceRelativeConeHomologyActionIso` commute with the action of
`g ∈ Γ_B`: this is `deformationSliceRelativeConeHomologyIso_hom_app_equivariant`, read through
`absolutePartialSliceConeIso_hom_naturality`. -/
private theorem deformationSliceRelativeConeHomologyActionIsoApp_hom_naturality [T2Space X]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (g : (α : B) → Γ α) :
    ((NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
        (𝒜.deformationSliceRelativeConeHomologyActionIsoApp k hIJ hJB ha hn K).hom =
      (𝒜.deformationSliceRelativeConeHomologyActionIsoApp k hIJ hJB ha hn K).hom ≫
        ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).obj K).map
          (X := SingleObj.star _) (Y := SingleObj.star _) (Finset.restrict₂MonoidHom Γ hJB g) := by
  obtain rfl := finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  let V := (partialVirtualCoefficients ρ k B).obj (SingleObj.star _)
  let u := (partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _) g
  have hN : MapsTo (⟨(g • ·), continuous_const_smul g⟩ : C(((α : ↥(B \ I)) → E α) ×
      𝒜.regLocusSlice hIJ, ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceBoundary hIJ hJB) :=
    fun q hq ↦ (smul_mem_deformationSliceBoundary_iff g q).2 hq
  have hZ : ∀ K, (⟨(g • ·), continuous_const_smul g⟩ : C(((α : ↥(B \ I)) → E α) ×
      𝒜.regLocusSlice hIJ, ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)) ⁻¹'
        𝒜.deformationSliceSupportHom hIJ hJB K ⊆ 𝒜.deformationSliceSupportHom hIJ hJB K :=
    fun K ↦ compl_subset_compl.1
      (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K).subset_preimage
  have hp : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) = ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) :=
    by rw [hn, natCast_finrank_pi_finset]
  have h₀ := ((𝒜.absolutePartialSliceConeIso_hom_naturality_assoc k hIJ hJB K g hN hZ) _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (eqToHom_naturality
      (fun q ↦ (relativeConeKPresheafOfMap _ hN hZ q V).app K ≫
        (relativeConeKPresheafOfCoefficientMap (𝒜.deformationSliceBoundary hIJ hJB)
          (𝒜.deformationSliceSupportHom hIJ hJB) q u).app K) hp))).trans
      (Category.assoc _ _ _).symm)
  have h := (HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · 0) h₀).trans
      ((HomologicalComplex.homologyMap_comp _ _ 0).trans
        (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ 0))))
  rw [regLocusSliceTwistedRelativeConeHomology_obj_map]
  -- the action of `g` goes through `Finset.restrict₂MonoidHom`, which is not exposed
  simp only [Finset.coe_restrict₂MonoidHom]
  refine ((reassoc_of% h) _).trans ?_
  exact (congrArg (_ ≫ ·)
    (𝒜.deformationSliceRelativeConeHomologyIso_hom_app_equivariant k hIJ hJB ha hn g K)).trans
      (Category.assoc _ _ _).symm

/-- The components of `deformationSliceRelativeConeHomologyActionIso` commute with the
restrictions: this is the naturality of `deformationSliceRelativeConeHomologyIso`, read through
`absolutePartialSliceConeIso_hom_naturality_restriction`. -/
private theorem deformationSliceRelativeConeHomologyActionIsoApp_hom_naturality_restriction
    [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) {K L : (Compacts (TopCat.of X))ᵒᵖ}
    (f : K ⟶ L) :
    ((NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).map f).app
        (SingleObj.star _) ≫
        (𝒜.deformationSliceRelativeConeHomologyActionIsoApp k hIJ hJB ha hn L).hom =
      (𝒜.deformationSliceRelativeConeHomologyActionIsoApp k hIJ hJB ha hn K).hom ≫
        ((𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a).map f).app
          (SingleObj.star _) := by
  let V := (partialVirtualCoefficients ρ k B).obj (SingleObj.star _)
  have hp : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) = n := by rw [hn, natCast_finrank_pi_finset]
  have h₀ := ((𝒜.absolutePartialSliceConeIso_hom_naturality_restriction_assoc k hIJ hJB f) _).trans
    ((congrArg (_ ≫ ·) (eqToHom_naturality (fun q ↦ (relativeConeKPresheafOf V
      (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB) q).map f)
      hp)).trans (Category.assoc _ _ _).symm)
  have h := (HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · 0) h₀).trans
      (HomologicalComplex.homologyMap_comp _ _ 0))
  refine ((reassoc_of% h) _).trans ?_
  exact (congrArg (_ ≫ ·)
    ((𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.naturality f)).trans
      (Category.assoc _ _ _).symm

/-- **The slice isomorphism on relative cones as an isomorphism of representations of `Γ_B`,
natural in `K`.** Let `F = E_(B ∖ I)` and `o_S = k ⊗ o(E_S)`. For natural numbers
`a = d + dim E_I` and `n = d + dim E_B`, the isomorphism of functors
`(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_B ⥤ ModuleCat k)` from `H⁰` of the mapping cones of the map of
chain actions of the boundary slice (`absolutePartialSliceChainActionInclusion`), on which `Γ_B`
acts diagonally on the relative chains of the pairs and on `o_B^∨`, to the twisted `H⁰` of the
relative cone `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨` of
`regLocusSliceTwistedRelativeConeHomology`, on which `Γ_B` acts through the restriction
`Γ_B → Γ_J`. Its components are those of `deformationSliceRelativeConeHomologyIso`
(`deformationSliceRelativeConeHomologyActionIso_hom_app_app`); that they commute with the actions
is `deformationSliceRelativeConeHomologyIso_hom_app_equivariant`. Composed with `lim`, its source
is `absolutePartialSliceInvariantHomology` in degree `0`. -/
def deformationSliceRelativeConeHomologyActionIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    NatTrans.mappingConeFunctorFunctor (𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ≅
      𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙
        (Functor.whiskeringLeft _ _ _).obj (Finset.restrict₂MonoidHom Γ hJB).toFunctor :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun _ ↦ 𝒜.deformationSliceRelativeConeHomologyActionIsoApp k hIJ hJB ha hn K)
      (fun {x y} g ↦ by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        exact 𝒜.deformationSliceRelativeConeHomologyActionIsoApp_hom_naturality k hIJ hJB ha hn K
          g))
    (fun f ↦ by
      ext : 2
      exact 𝒜.deformationSliceRelativeConeHomologyActionIsoApp_hom_naturality_restriction k hIJ
        hJB ha hn f)

/-- **The components of `deformationSliceRelativeConeHomologyActionIso`**: at a compact set `K`,
the map on `H⁰` of `absolutePartialSliceConeIso` followed by the identification of the degree
`d + ∑_(α ∈ B) dim E_α` with `n`, then the component of
`deformationSliceRelativeConeHomologyIso`. -/
theorem deformationSliceRelativeConeHomologyActionIso_hom_app_app [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    ((𝒜.deformationSliceRelativeConeHomologyActionIso k hIJ hJB ha hn).hom.app K).app
        (SingleObj.star _) =
      HomologicalComplex.homologyMap ((𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom ≫
        eqToHom (by rw [hn, natCast_finrank_pi_finset])) 0 ≫
      (𝒜.deformationSliceRelativeConeHomologyIso k hIJ hJB ha hn).hom.app K :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
