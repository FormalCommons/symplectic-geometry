/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Action
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineCurrying
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import SymplecticGeometry.Algebra.Group.Pi.Finset
import SymplecticGeometry.AlgebraicTopology.Singular.EquivariantChains
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The local homology of the slice, twisted by an orientation line

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring and `I ⊆ J ⊆ B` finite sets of indices. Write `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `o_S = k ⊗ o(E_S)` for the scalar extension of the orientation line
of `E_S`, `e_I = dim E_I` and `m_B = dim E_B`. The partial slice complex of
`SymplecticGeometry/Topology/ImplicitAtlas/PartialComplex/Local.lean` is built, before taking
invariants, from the local homology of `F × Y_IJ` along the supports
`deformationSlice⁻¹ Z_K = {0} × L_K`, with coefficients in `o_B^∨`. This file identifies that
local homology, as a K-presheaf on `X`, with the local homology of `Y_IJ` along `L_K` with
coefficients in `k`, tensored with `o_I^∨`.

The slice isomorphism is an instance of `SymplecticGeometry.orientationLineCrossTensorIso`
(in `LocalHomology/OrientationSheaf/ZeroSectionCross.lean`), which trades the local homology of
`F × Y` along `{0} × Z K` with flat coefficients `M` for that of `Y` along `Z K`, tensored with a
module `N`, given a natural isomorphism `H ⊗ M ≅ Hom(o_F, H) ⊗ N`.

* **The supports in `Y_IJ`.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`
  is `K ↦ L_K`, the points `y` with `(0, y) ∈ deformationSlice⁻¹ Z_K`, that is,
  `regLocusSliceSupport hIJ K`
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom_eq_regLocusSliceSupport`).
  Then `{0} × L_K = deformationSlice⁻¹ Z_K`
  (`TauCeti.ImplicitAtlasWithBoundary.singleton_zero_prod_deformationSliceZeroSupportHom`, from
  `TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`), and each
  `L_K` is closed (`TauCeti.ImplicitAtlasWithBoundary.isClosed_deformationSliceZeroSupportHom`).
  On the slice of the boundary atlas, the supports are the preimages of those of `𝒜` under
  `regLocusSliceBoundaryAtlasInclusion`, at the compact sets `K ∩ ∂X`
  (`preimage_regLocusSliceBoundaryAtlasInclusion_deformationSliceZeroSupportHom`).
* **Negative degree.** When `d + e_I < 0` there is no natural number `a`, but `n = d + m_B` may
  still be one. Then `Y_IJ` is empty
  (`TauCeti.ImplicitAtlasWithBoundary.isEmpty_regLocusSlice_of_neg`, from
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSlice_eq_empty_of_neg`), and the local homology
  along `deformationSlice⁻¹ Z_K` and along `L_K` vanishes in every degree and for every
  coefficient module
  (`TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_deformationSliceSupportHom_of_neg`,
  `TauCeti.ImplicitAtlasWithBoundary.isZero_localHomology_deformationSliceZeroSupportHom_of_neg`).
* **The slice.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso` is the
  isomorphism of K-presheaves of `k`-modules on `X`
  `H_n(F × Y_IJ, F × Y_IJ ∖ {0} × L_K; o_B^∨) ≅ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, for natural
  numbers `a = d + e_I` and `n = d + m_B`. It is the general isomorphism for
  `e = Representation.orientationSplittingKoszulTensorDualNatIso`, built from the Koszul-signed
  splitting `o_B ≅ o_F ⊗ o_I` with no further sign, after the equality of supports and the
  degree transport `dim F + a = n` (`Module.finrank_pi_sdiff_add_eq_of_intCast_eq`).
  The case `d + e_I = 0` needs no separate treatment: the construction does not look at the
  boundary of `Y_IJ`.
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso_hom_app_tmul` describes it
  on elements: the image of a class `v ⊗ φ`, followed by the cross product and read through the
  evaluation at `x ∈ o_F` and `y ∈ o_I`, is `φ (s (x ⊗ y)) • v`, with `s` the inverse of the
  splitting and `v` restricted from `deformationSlice⁻¹ Z_K` to `{0} × L_K`.
* **The actions of `Γ_B`.** An element `g ∈ Γ_B` acts on `Y_IJ` through `Γ_B → Γ_J`, by the
  restriction `MonoidHom.restrictHomeomorph` of the action `regLocusAct J` to the slice, and the
  action `deformationSliceMulAction` of `g` on `F × Y_IJ` is the product of the linear
  automorphism `ρ g` of `F` with it
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction_smul_eq_prodMap`).
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso_hom_app_equivariant` shows
  that the slice isomorphism intertwines the diagonal action of `g` on the source (its action on
  `F × Y_IJ` together with its action on `o_B^∨`) with the action of `g` on `Y_IJ` tensored with
  its action on `o_I^∨` through `Γ_B → Γ_I`. It is the naturality of the general isomorphism,
  `SymplecticGeometry.orientationLineCrossTensorIso_hom_app_naturality`, for the product map
  `ρ g × g`, whose hypothesis on the splitting is
  `Representation.whiskerLeft_map_comp_orientationSplittingKoszulTensorDualNatIso_hom_app`.
* **As representations.**
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceLocalHomology` is the K-presheaf
  `K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` with the action of `Γ_J` on `Y_IJ` by `regLocusAct J`; each
  `L_K` is invariant, since every element of `Γ_J` is the restriction of one of `Γ_B`
  (`TauCeti.ImplicitAtlasWithBoundary.preimage_regLocusAct_deformationSliceZeroSupportHom_subset`).
  It is the flip of the functor `SingleObj Γ_J ⥤ ((Compacts X)ᵒᵖ ⥤ ModuleCat k)` that
  `CategoryTheory.SingleObj.functor` makes of the action `TauCeti.localHomologyKPresheafAction`
  of `Γ_J` on the local homology K-presheaf along `L_K`.
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomology` is its tensor product
  with `o_I^∨`, on which `Γ_J` acts through `Γ_J → Γ_I`: by the contragredient of its action on
  `o_I` (`Representation.dualOrientationLine_map_mapHom`).
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyActionIso` is an isomorphism of
  functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_B ⥤ ModuleCat k)` from the homology in degree `n` of
  the diagonal action of `Γ_B` on the relative chains of the pairs on the slice to the pullback
  of `regLocusSliceTwistedLocalHomology` along the restriction `Γ_B → Γ_J`. Its
  components are those of the slice isomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyActionIso_hom_app_app`), read
  through Tau Ceti's `TopPair.diagonalChainAction_obj_eq`; they commute with the actions by the
  equivariance above and `TopPair.homologyMap_diagonalChainAction_map_eq`, and with the
  restrictions by the naturality of the slice isomorphism. Taking limits of the source gives
  `TauCeti.ImplicitAtlas.supportPairInvariantHomology` of the pairs on the slice.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.A (homology with flat
  coefficients) and Section 3.B (the relative cross product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Set Module TopologicalSpace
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

/-! ### The supports in `Y_IJ` -/

/-- **The supports in the slice `Y_IJ`**: the set `L_K ⊆ Y_IJ` of the points `y` with `(0, y)` in
`deformationSlice⁻¹ Z_K`, as a monotone function of the compact set `K ⊆ X`. It is
`regLocusSliceSupport hIJ K` (`deformationSliceZeroSupportHom_eq_regLocusSliceSupport`), and
`{0} × L_K = deformationSlice⁻¹ Z_K`
(`singleton_zero_prod_deformationSliceZeroSupportHom`). -/
def deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.regLocusSlice hIJ) :=
  (OrderHom.ofClass (CompleteLatticeHom.setPreimage (Prod.mk 0))).comp
    (𝒜.deformationSliceSupportHom hIJ hJB)

@[simp]
theorem deformationSliceZeroSupportHom_apply {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      Prod.mk 0 ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K :=
  (rfl)

/-- `L_K` is the set `regLocusSliceSupport hIJ K` of the points of `W_IJ = regZeroSetSlice hIJ`
whose footprint in `X` lies in `K` (`preimage_deformationSlice_deformationSupport`). -/
theorem deformationSliceZeroSupportHom_eq_regLocusSliceSupport {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceZeroSupportHom hIJ hJB K = 𝒜.regLocusSliceSupport hIJ K := by
  rw [deformationSliceZeroSupportHom_apply, deformationSliceSupportHom_apply,
    preimage_deformationSlice_deformationSupport, mk_preimage_prod_right (mem_singleton 0)]

/-- The supports on the slice are the products `{0} × L_K`, since every point of
`deformationSlice⁻¹ Z_K` has first coordinate `0`
(`preimage_deformationSlice_deformationSupport`). -/
theorem singleton_zero_prod_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    {0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      𝒜.deformationSliceSupportHom hIJ hJB K := by
  rw [deformationSliceZeroSupportHom_eq_regLocusSliceSupport, deformationSliceSupportHom_apply,
    preimage_deformationSlice_deformationSupport]

/-- The supports on the slice are the products `{0} × L_K`, as monotone functions of `K`. -/
theorem prodSupportOf_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    prodSupportOf {0} (𝒜.deformationSliceZeroSupportHom hIJ hJB) =
      𝒜.deformationSliceSupportHom hIJ hJB :=
  OrderHom.ext _ _ (funext fun K ↦ by
    rw [prodSupportOf_apply, singleton_zero_prod_deformationSliceZeroSupportHom])

/-- On a Hausdorff space `X`, each `L_K` is closed in `Y_IJ`: it is the preimage of the closed
support `Z_K` under the continuous map `y ↦ deformationSlice (0, y)`. -/
theorem isClosed_deformationSliceZeroSupportHom [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    IsClosed (𝒜.deformationSliceZeroSupportHom hIJ hJB K) :=
  ((isClosed_deformationSupport K.isCompact.isClosed).preimage
    (𝒜.deformationSlice hIJ hJB).continuous).preimage (Continuous.prodMk_right 0)

/-- **The supports of the boundary atlas.** For a compact `K ⊆ X`, the preimage of `L_K ⊆ Y_IJ`
under the inclusion `regLocusSliceBoundaryAtlasInclusion hIJ` of the slice of the boundary atlas
is the set `L_(K ∩ ∂X)` of the boundary atlas, at the compact set `K ∩ ∂X` of `∂X` as
`Compacts.properPreimage` along the proper inclusion `∂X → X` gives it. This is the case of a
compact `K` of `regLocusSliceBoundaryAtlasInclusion_mem_regLocusSliceSupport_iff`,
which holds for every `K : Set X`. -/
theorem preimage_regLocusSliceBoundaryAtlasInclusion_deformationSliceZeroSupportHom
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    𝒜.regLocusSliceBoundaryAtlasInclusion hIJ ⁻¹' 𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceZeroSupportHom hIJ hJB
        (Compacts.properPreimage 𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K) := by
  ext y
  rw [mem_preimage, deformationSliceZeroSupportHom_eq_regLocusSliceSupport,
    deformationSliceZeroSupportHom_eq_regLocusSliceSupport, Compacts.coe_properPreimage]
  exact 𝒜.regLocusSliceBoundaryAtlasInclusion_mem_regLocusSliceSupport_iff hIJ K y

/-! ### Negative degree -/

/-- When `d + dim E_I < 0`, the local homology of `F × Y_IJ` along `deformationSlice⁻¹ Z_K`
vanishes for every coefficient module and in every degree, since `Y_IJ` is empty. -/
theorem isZero_localHomology_deformationSliceSupportHom_of_neg {k : Type w} [CommRing k]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (hI : d + finrank ℝ ((α : I) → E α) < 0)
    (M : ModuleCat.{w} k) (n : ℕ) (K : Compacts (TopCat.of X)) :
    IsZero (localHomology M (𝒜.deformationSliceSupportHom hIJ hJB K) n) := by
  have := 𝒜.isEmpty_regLocusSlice_of_neg hIJ hI
  rw [eq_empty_of_isEmpty (𝒜.deformationSliceSupportHom hIJ hJB K)]
  exact isZero_localHomology_empty _ _

/-- When `d + dim E_I < 0`, the local homology of `Y_IJ` along `L_K` vanishes for every
coefficient module and in every degree, since `Y_IJ` is empty. -/
theorem isZero_localHomology_deformationSliceZeroSupportHom_of_neg {k : Type w} [CommRing k]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (hI : d + finrank ℝ ((α : I) → E α) < 0)
    (M : ModuleCat.{w} k) (a : ℕ) (K : Compacts (TopCat.of X)) :
    IsZero (localHomology M (𝒜.deformationSliceZeroSupportHom hIJ hJB K) a) := by
  have := 𝒜.isEmpty_regLocusSlice_of_neg hIJ hI
  rw [eq_empty_of_isEmpty (𝒜.deformationSliceZeroSupportHom hIJ hJB K)]
  exact isZero_localHomology_empty _ _

/-! ### The isomorphism on the slice -/

variable (k : Type w) [CommRing k]

/-- **The local homology of `F × Y_IJ` along the preimages of the deformation slice, as local
homology along `{0} × L_K`.** Let `F = E_(B ∖ I)`, `Y_IJ = regLocusSlice hIJ` and
`o_S = k ⊗ o(E_S)`. For natural numbers `a = d + dim E_I` and `n = d + dim E_B`, the functor
`K ↦ H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; o_B^∨)` is the functor
`K ↦ H_(dim F + a)(F × Y_IJ, F × Y_IJ ∖ {0} × L_K; o_B^∨)`, the coefficients `o_B^∨` read as the
dual of `k ⊗ o(E_B)`. -/
theorem deformationSliceSupportHom_comp_localHomologyFunctor_eq {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    (𝒜.deformationSliceSupportHom hIJ hJB).monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) n =
      (prodSupportOf {(0 : (α : ↥(B \ I)) → E α)}
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)).monotone.functor.op ⋙
        localHomologyFunctor
          (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
          (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) := by
  rw [← prodSupportOf_deformationSliceZeroSupportHom,
    ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
    Representation.dualOrientationLine_obj]

/-- **The local homology of the slice with coefficients in the dual orientation line of `E_B`.**
Let `F = E_(B ∖ I)`, `Y_IJ = regLocusSlice hIJ` and `o_S = k ⊗ o(E_S)`. For natural numbers
`a = d + dim E_I` and `n = d + dim E_B`, the isomorphism of K-presheaves of `k`-modules on a
Hausdorff `X`, natural in the compact set `K`,
`H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; o_B^∨) ≅ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`. It
is `orientationLineCrossTensorIso` for the supports `L_K` and the isomorphism
`H ⊗ o_B^∨ ≅ Hom(o_F, H) ⊗ o_I^∨` of the Koszul-signed splitting of `o_B`
(`Representation.orientationSplittingKoszulTensorDualNatIso`), after the equality
`deformationSlice⁻¹ Z_K = {0} × L_K` and the equality of degrees `dim F + a = n`. -/
def deformationSliceLocalHomologyIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    (𝒜.deformationSliceSupportHom hIJ hJB).monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) n ≅
      (𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone.functor.op ⋙
        localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (𝒜.regLocusSlice hIJ) a ⋙
          tensorRight
            (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) :=
  eqToIso (𝒜.deformationSliceSupportHom_comp_localHomologyFunctor_eq k hIJ hJB ha hn) ≪≫
    orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
      (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)

theorem deformationSliceLocalHomologyIso_def [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn =
      eqToIso (𝒜.deformationSliceSupportHom_comp_localHomologyFunctor_eq k hIJ hJB ha hn) ≪≫
        orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) :=
  (rfl)

/-- **The components of `deformationSliceLocalHomologyIso`**, in the degree `n = dim F + a`: at a
compact set `K`, the restriction from `deformationSlice⁻¹ Z_K` to the equal set `{0} × L_K`,
followed by the component of `orientationLineCrossTensorIso`. -/
theorem deformationSliceLocalHomologyIso_hom_app [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (K : Compacts (TopCat.of X)) :
    (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) =
      localHomologyRestriction ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
        (orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)).hom.app (op K) := by
  rw [deformationSliceLocalHomologyIso_def, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, localHomologyRestriction_eq_eqToHom _
      (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K)]
  -- Two `eqToHom`s between the same objects, written once as values of the functors and once as
  -- local homology groups.
  rfl

/-- **`deformationSliceLocalHomologyIso` on elements.** Let `n = dim F + a`, `s : o_F ⊗ o_I ≅ o_B`
the inverse of the Koszul-signed splitting (`Representation.orientationSplittingKoszulIso`),
`v ∈ H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; k)` and `φ ∈ o_B^∨`. Take the image of the
class `v ⊗ φ` with coefficients in `o_B^∨` in `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, apply the cross
product with the orientation line of `F` to its first factor, and read the result through the
evaluation `f ⊗ χ ↦ χ y • f x` at `x ∈ o_F` and `y ∈ o_I`. The result is `φ (s (x ⊗ y))` times
the restriction of `v` to `{0} × L_K`. -/
theorem deformationSliceLocalHomologyIso_hom_app_tmul [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (K : Compacts (TopCat.of X))
    (v : localHomology (A := ModuleCat.{w} k) (𝟙_ (ModuleCat.{w} k))
      (𝒜.deformationSliceSupportHom hIJ hJB K) (finrank ℝ ((α : ↥(B \ I)) → E α) + a))
    (φ : Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))
    (x : k ⊗[ℤ] orientationModule ((α : ↥(B \ I)) → E α))
    (y : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    TensorProduct.lift ((LinearMap.lsmul k _).compl₁₂ (Module.Dual.eval k _ y)
        (((ihom.ev (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(B \ I)) → E α)))).app
          _).hom ∘ₗ TensorProduct.mk k _ _ x)).flip
      (((orientationLineCrossKPresheafHomOf k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)).app (op K) ▷ _).hom
        ((𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K)
          ((localHomologyTensorIso
            (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))) _ _).hom
              (v ⊗ₜ φ)))) =
      φ ((Representation.orientationSplittingKoszulIso ρ k (hIJ.trans hJB)).hom (x ⊗ₜ y)) •
        localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
          (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _ v := by
  let LB := ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))
  have hS := 𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K
  have hmor := orientationLineCrossTensorIso_hom_app_comp k ((α : ↥(B \ I)) → E α)
    (𝒜.regLocusSlice hIJ) a (𝒜.deformationSliceZeroSupportHom hIJ hJB)
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) (op K)
  have hnat : (localHomologyTensorIso LB _ _).hom
      (localHomologyRestriction (𝟙_ (ModuleCat.{w} k)) hS.subset _ v ⊗ₜ φ) =
      localHomologyRestriction LB hS.subset _ ((localHomologyTensorIso LB _ _).hom (v ⊗ₜ φ)) :=
    ConcreteCategory.congr_hom (localHomologyTensorIso_hom_naturality_restriction LB hS.subset
      (finrank ℝ ((α : ↥(B \ I)) → E α) + a)) (v ⊗ₜ φ)
  have hinv : (localHomologyTensorNatIso LB _ (finrank ℝ ((α : ↥(B \ I)) → E α) + a)).inv.app
      (op ({0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K))
      (localHomologyRestriction LB hS.subset _ ((localHomologyTensorIso LB _ _).hom (v ⊗ₜ φ))) =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k)) hS.subset _ v ⊗ₜ φ := by
    rw [← hnat, localHomologyTensorNatIso_inv_app]
    exact Iso.hom_inv_id_apply _ _
  refine Eq.trans (congrArg (TensorProduct.lift _) ?_)
    (Representation.orientationSplittingKoszulTensorDualNatIso_hom_app_tmul ρ k (hIJ.trans hJB) _
      _ φ x y)
  rw [deformationSliceLocalHomologyIso_hom_app]
  -- The objects of `hmor` and of `hinv` are written as values of functors, and agree with those
  -- of the goal only by unfolding them.
  exact ((ConcreteCategory.congr_hom hmor _).trans (ConcreteCategory.comp_apply _ _ _)).trans
    (congrArg (ConcreteCategory.hom
      ((Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB)).hom.app _))
      hinv)

/-! ### Compatibility with the actions of `Γ_B` -/

/-- An element `g ∈ Γ_B` acts on `E_(B ∖ I) × Y_IJ` as the product of the linear automorphism
`ρ g` of `E_(B ∖ I)` and of its action on `Y_IJ`, the restriction of `regLocusAct J` to the
slice. -/
theorem deformationSliceMulAction_smul_eq_prodMap {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
    (⟨(g • ·), continuous_const_smul g⟩ :
        C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ,
          ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ)) =
      (ContinuousMap.ofClass
        ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).toContinuousLinearEquiv
          (Finset.restrict₂ Finset.sdiff_subset g) : _ →L[ℝ] _)).prodMap
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          (Finset.restrict₂ hJB g)).toContinuousMap :=
  ContinuousMap.ext fun q ↦ (𝒜.deformationSliceMulAction_smul_def g q).trans <|
    Prod.ext (by simp [Representation.toContinuousLinearEquiv_apply]) (by simp)

/-- The action of `h ∈ Γ_J` on `Y_IJ` keeps the complement of each `L_K` in itself: `h` is the
restriction of some `g ∈ Γ_B`, whose action on `E_(B ∖ I) × Y_IJ` keeps the complement of
`{0} × L_K` and fixes `0 ∈ E_(B ∖ I)`. -/
theorem preimage_regLocusAct_deformationSliceZeroSupportHom_subset {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (h : (α : J) → Γ α) (K : Compacts (TopCat.of X)) :
    (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) h ⁻¹'
        𝒜.deformationSliceZeroSupportHom hIJ hJB K ⊆
      𝒜.deformationSliceZeroSupportHom hIJ hJB K := by
  obtain ⟨g, rfl⟩ := Finset.surjective_restrict₂MonoidHom Γ hJB h
  rw [Finset.coe_restrict₂MonoidHom]
  intro y hy
  by_contra hy'
  refine 𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K hy' ?_
  have hq := ContinuousMap.congr_fun (𝒜.deformationSliceMulAction_smul_eq_prodMap hIJ hJB g)
    ((0 : (α : ↥(B \ I)) → E α), y)
  rw [ContinuousMap.coe_mk] at hq
  beta_reduce
  rw [hq, ContinuousMap.prodMap_apply, Prod.map_apply, ContinuousMap.coe_ofClass, map_zero]
  exact hy

/-- **`deformationSliceLocalHomologyIso` is compatible with the actions of `Γ_B`.** Let
`F = E_(B ∖ I)`, `n = dim F + a`, `M = (k ⊗ o(E_B))^∨` and `g ∈ Γ_B`. On the source
`H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; M)`, let `g` act diagonally: by the map induced
by its action `deformationSliceMulAction` on `F × Y_IJ`, followed by the change of coefficients
along its action on `M`. The two commute
(`TopPair.singularHomologyMap_singularHomologyCoefficientMap`), and by
`TopPair.homologyMap_diagonalChainAction_map_eq` their composite is the action of `g` on the
homology of Tau Ceti's diagonal chain action `TopPair.diagonalChainAction`. On the
target `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, let `g` act by the map induced by its action
`MonoidHom.restrictHomeomorph` on `Y_IJ`, tensored with the action of its restriction to `Γ_I`
on `o_I^∨`.
Then at each compact set `K`, the component of `deformationSliceLocalHomologyIso` intertwines
the two actions. -/
theorem deformationSliceLocalHomologyIso_hom_app_equivariant [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : ((finrank ℝ ((α : ↥(B \ I)) → E α) + a : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α))
    (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
    localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        ⟨(g • ·), continuous_const_smul g⟩
        (compl_subset_compl.1
          (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K).subset_preimage)
        (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
      TopPair.singularHomologyCoefficientMap
        ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _) g)
        (TopPair.ofSubset ((𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ :
          Set (TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))))
        (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) =
    (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) ≫
      (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            (Finset.restrict₂ hJB g)).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
            (Finset.restrict₂ hJB g) K) a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ (hIJ.trans hJB) g)) := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  have := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  have hnat := orientationLineCrossTensorIso_hom_app_naturality k ((α : ↥(B \ I)) → E α)
    (𝒜.regLocusSlice hIJ) a (𝒜.deformationSliceZeroSupportHom hIJ hJB)
    (𝒜.deformationSliceZeroSupportHom hIJ hJB)
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)
    ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).toContinuousLinearEquiv
      (Finset.restrict₂ Finset.sdiff_subset g))
    ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
      (Finset.restrict₂ hJB g)).toContinuousMap
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
      (Finset.restrict₂ hJB g))
    ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _) g)
    ((partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Finset.restrict₂ (hIJ.trans hJB) g))
    (Representation.whiskerLeft_map_comp_orientationSplittingKoszulTensorDualNatIso_hom_app ρ k
      (hIJ.trans hJB) g) K
  have hS := 𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K
  -- The components of the isomorphism are morphisms between values of functors, which are local
  -- homology groups only by unfolding; the computation is done for an arbitrary morphism `T`
  -- between the local homology groups.
  have key : ∀ (j : C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ,
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))
      (_ : j = (ContinuousMap.ofClass
        ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).toContinuousLinearEquiv
          (Finset.restrict₂ Finset.sdiff_subset g) : _ →L[ℝ] _)).prodMap
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          (Finset.restrict₂ hJB g)).toContinuousMap)
      (hsub : j ⁻¹' ({0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K) ⊆
        {0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K)
      (T : localHomology ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
        ({0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K)
        (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ⟶
        localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K) a ⊗
          (partialVirtualCoefficients ρ k I).obj (SingleObj.star _)),
      T ≫ (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            (Finset.restrict₂ hJB g)).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
            (Finset.restrict₂ hJB g) K) a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ (hIJ.trans hJB) g)) =
        localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
            j
            hsub
            (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
          TopPair.singularHomologyCoefficientMap
            ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _)
              g)
            (TopPair.ofSubset (({0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K)ᶜ :
              Set (TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))))
            (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫ T →
      localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          ⟨(g • ·), continuous_const_smul g⟩
          (compl_subset_compl.1
            (𝒜.mapsTo_smul_compl_deformationSliceSupportHom hIJ hJB g K).subset_preimage)
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
        TopPair.singularHomologyCoefficientMap
          ((partialVirtualCoefficients ρ k B).map (X := SingleObj.star _) (Y := SingleObj.star _) g)
          (TopPair.ofSubset ((𝒜.deformationSliceSupportHom hIJ hJB K)ᶜ :
            Set (TopCat.of (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ))))
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
        localHomologyRestriction ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          hS.subset (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫ T =
      (localHomologyRestriction ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          hS.subset (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫ T) ≫
        (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            (Finset.restrict₂ hJB g)).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
            (Finset.restrict₂ hJB g) K) a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ (hIJ.trans hJB) g)) := by
    rintro j rfl hsub T hT
    rw [Category.assoc, hT, localHomologyRestriction_comp_localHomologyMap_assoc,
      ← localHomologyRestriction_comp_singularHomologyCoefficientMap_assoc,
      localHomologyMap_comp_localHomologyRestriction_assoc,
      localHomologyMap_congr _ (𝒜.deformationSliceMulAction_smul_eq_prodMap hIJ hJB g)]
  rw [deformationSliceLocalHomologyIso_hom_app]
  exact key _ rfl _ _ hnat

/-! ### The local homology of the slice as representations of `Γ_J` -/

/-- **The local homology of the slice as representations of `Γ_J`**: the K-presheaf
`K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` on which `h ∈ Γ_J` acts by the map induced by its action on
`Y_IJ`, and whose restrictions are induced by the identity of `Y_IJ`. -/
-- The body is exposed so that its values and maps are definitionally the local homology groups
-- and the maps between them: the components of `deformationSliceLocalHomologyActionIso`, and
-- `regLocusSliceLocalHomology_obj_map`, typecheck only then.
@[expose]
def regLocusSliceLocalHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) :=
  (SingleObj.functor (localHomologyKPresheafAction (𝟙_ (ModuleCat.{w} k))
    ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ))
    (𝒜.deformationSliceZeroSupportHom hIJ hJB)
    (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB) a)).flip

/-- The value of `regLocusSliceLocalHomology` at a compact set `K` is the local homology
`Hₐ(Y_IJ, Y_IJ ∖ L_K; k)`. -/
@[simp]
theorem regLocusSliceLocalHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).obj K).obj Y =
      localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K.unop) a :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `Hₐ(Y_IJ, Y_IJ ∖ L_K; k)` by the map induced by its action on
`Y_IJ`. -/
theorem regLocusSliceLocalHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      localHomologyMap (𝟙_ (ModuleCat.{w} k))
        ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          h).toContinuousMap
        (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h K.unop) a :=
  (rfl)

/-- The restrictions of `regLocusSliceLocalHomology` are the restrictions of local homology
along `L_L ⊆ L_K`. -/
theorem regLocusSliceLocalHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceLocalHomology k hIJ hJB a).map f).app Y =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a :=
  (rfl)

/-- **The twisted local homology of the slice as representations of `Γ_J`**: the K-presheaf
`K ↦ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`, the tensor product of `regLocusSliceLocalHomology` with
the dual orientation line `o_I^∨ = (k ⊗ o(E_I))^∨`, on which `Γ_J` acts through `Γ_J → Γ_I`. -/
-- The body is exposed for the same reason as that of `regLocusSliceLocalHomology`.
@[expose]
def regLocusSliceTwistedLocalHomology {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : J) → Γ α) ⥤ ModuleCat.{w} k) :=
  𝒜.regLocusSliceLocalHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
    (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I)

theorem regLocusSliceTwistedLocalHomology_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (a : ℕ) :
    𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a =
      𝒜.regLocusSliceLocalHomology k hIJ hJB a ⋙ tensorRight (SingleObj.mapHom _ _
        (Finset.restrict₂MonoidHom Γ hIJ) ⋙ partialVirtualCoefficients ρ k I) :=
  (rfl)

/-- The value of `regLocusSliceTwistedLocalHomology` at a compact set `K` is the tensor product
`Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨`. -/
@[simp]
theorem regLocusSliceTwistedLocalHomology_obj_obj {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K).obj Y =
      localHomology (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceZeroSupportHom hIJ hJB K.unop) a ⊗
        (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

/-- An element `h ∈ Γ_J` acts on `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` by the tensor product of the
map induced by its action on `Y_IJ` with the action of its image in `Γ_I`. -/
theorem regLocusSliceTwistedLocalHomology_obj_map {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : (Compacts (TopCat.of X))ᵒᵖ) (h : (α : J) → Γ α) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h =
      localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            h).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB h K.unop)
          a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ hIJ h) := by
  rw [← Finset.coe_restrict₂MonoidHom Γ hIJ]
  rfl

/-- The restrictions of `regLocusSliceTwistedLocalHomology` are the restrictions of local
homology along `L_L ⊆ L_K`, tensored with the identity of `o_I^∨`. -/
theorem regLocusSliceTwistedLocalHomology_map_app {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) {K L : (Compacts (TopCat.of X))ᵒᵖ} (f : K ⟶ L)
    (Y : SingleObj ((α : J) → Γ α)) :
    ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).map f).app Y =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a ▷
          (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) :=
  (rfl)

/-! ### The slice isomorphism as an isomorphism of representations of `Γ_B` -/

/-- The component of `deformationSliceLocalHomologyActionIso` at `K`: the identification of the
homology of the diagonal action with the local homology of `F × Y_IJ` along
`deformationSlice⁻¹ Z_K`, followed by `deformationSliceLocalHomologyIso`. -/
private def deformationSliceLocalHomologyActionIsoApp [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : Compacts (TopCat.of X)) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
      TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor _ _ n)).obj (op K)).obj (SingleObj.star _) ≅
      ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj (op K)).obj (SingleObj.star _) :=
  HomologicalComplex.homologyMapIso (eqToIso (TopPair.diagonalChainAction_obj_eq _ _)) n ≪≫
    (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).app (op K)

/-- The components of `deformationSliceLocalHomologyActionIso` commute with the action of
`g ∈ Γ_B`: this is `deformationSliceLocalHomologyIso_hom_app_equivariant`, read through
`TopPair.homologyMap_diagonalChainAction_map_eq`. -/
private theorem deformationSliceLocalHomologyActionIsoApp_hom_naturality [T2Space X]
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : Compacts (TopCat.of X))
    (g : (α : B) → Γ α) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
      TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor _ _ n)).obj (op K)).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g ≫
        (𝒜.deformationSliceLocalHomologyActionIsoApp k hIJ hJB ha hn K).hom =
      (𝒜.deformationSliceLocalHomologyActionIsoApp k hIJ hJB ha hn K).hom ≫
        ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).obj (op K)).map
          (X := SingleObj.star _) (Y := SingleObj.star _) (Finset.restrict₂MonoidHom Γ hJB g) := by
  let P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj (op K)
  have e := TopPair.diagonalChainAction_obj_eq (partialVirtualCoefficients ρ k B) (P := P)
    (SingleObj.star _)
  have h₁ : HomologicalComplex.homologyMap
      ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g) n ≫
      HomologicalComplex.homologyMap (eqToHom e) n =
      HomologicalComplex.homologyMap (eqToHom e) n ≫
        HomologicalComplex.homologyMap (eqToHom e.symm ≫
          (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).map
            (X := SingleObj.star _) (Y := SingleObj.star _) g ≫ eqToHom e) n := by
    simp only [← HomologicalComplex.homologyMap_comp, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  -- The objects of the goal are values of functors; the computation is done between the
  -- homology and local homology groups that they unfold to, where the lemmas apply.
  have h : HomologicalComplex.homologyMap
      ((TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g) n ≫
      HomologicalComplex.homologyMap (eqToHom e) n ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) =
      HomologicalComplex.homologyMap (eqToHom e) n ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) ≫
      (localHomologyMap (𝟙_ (ModuleCat.{w} k))
          ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
            (Finset.restrict₂ hJB g)).toContinuousMap
          (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB
            (Finset.restrict₂ hJB g) K) a ⊗ₘ
        (partialVirtualCoefficients ρ k I).map (X := SingleObj.star _) (Y := SingleObj.star _)
          (Finset.restrict₂ (hIJ.trans hJB) g)) := by
    refine ((reassoc_of% h₁) _).trans (congrArg (_ ≫ ·) ?_)
    refine (TopPair.homologyMap_diagonalChainAction_map_eq_assoc _ (P := P) g n _).trans ?_
    refine (TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc ..).symm.trans ?_
    obtain rfl := finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn
    refine Eq.trans (congrArg (· ≫ _) ?_)
      (𝒜.deformationSliceLocalHomologyIso_hom_app_equivariant k hIJ hJB ha hn g K)
    -- The action of `g` on the pair `P` is the map of pairs that induces the map of local homology.
    rw [localHomologyMap_def, deformationSlicePairPresheaf_obj_map]
    -- The two sides differ only in how the pair is written: as the value of the functor, and as
    -- `TopPair.ofSubset` (`deformationSlicePairPresheaf_obj_obj`).
    rfl
  rw [regLocusSliceTwistedLocalHomology_obj_map]
  -- the action of `g` goes through `Finset.restrict₂MonoidHom`, which is not exposed
  simp only [Finset.coe_restrict₂MonoidHom]
  exact h

/-- The components of `deformationSliceLocalHomologyActionIso` commute with the restrictions:
this is the naturality of `deformationSliceLocalHomologyIso`. -/
private theorem deformationSliceLocalHomologyActionIsoApp_hom_naturality_restriction
    [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) {K L : (Compacts (TopCat.of X))ᵒᵖ}
    (f : K ⟶ L) :
    ((𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
      TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (HomologicalComplex.homologyFunctor _ _ n)).map f).app (SingleObj.star _) ≫
        (𝒜.deformationSliceLocalHomologyActionIsoApp k hIJ hJB ha hn L.unop).hom =
      (𝒜.deformationSliceLocalHomologyActionIsoApp k hIJ hJB ha hn K.unop).hom ≫
        ((𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a).map f).app (SingleObj.star _) := by
  -- As above, the computation is done between the groups that the objects unfold to.
  have h : HomologicalComplex.homologyMap
      ((TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B)
        ((𝒜.deformationSlicePairPresheaf hIJ hJB).map f)).app (SingleObj.star _)) n ≫
      HomologicalComplex.homologyMap (eqToHom (TopPair.diagonalChainAction_obj_eq
        (partialVirtualCoefficients ρ k B)
          (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj L) (SingleObj.star _))) n ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app L =
      HomologicalComplex.homologyMap (eqToHom (TopPair.diagonalChainAction_obj_eq
        (partialVirtualCoefficients ρ k B)
          (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj K) (SingleObj.star _))) n ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app K ≫
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        ((𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone (leOfHom f.unop)) a ▷
          (partialVirtualCoefficients ρ k I).obj (SingleObj.star _) := by
    refine (HomologicalComplex.homologyMap_comp_assoc ..).symm.trans ?_
    refine (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n ≫ _)
      (TopPair.diagonalChainActionMap_app_comp_eqToHom ..)).trans ?_
    refine (HomologicalComplex.homologyMap_comp_assoc ..).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans (congrArg (· ≫ _) ?_)
      ((𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.naturality f)
    -- The restriction of the pairs is the map of pairs that induces the restriction of local
    -- homology.
    rw [Functor.comp_map, localHomologyFunctor_map, localHomologyRestriction_def,
      deformationSlicePairPresheaf_map_app]
    -- `TopPair.singularHomologyMap` is `homologyMap` of `TopPair.singularChainComplexMap`.
    rfl
  exact h

/-- **The slice isomorphism as an isomorphism of representations of `Γ_B`, natural in `K`.**
Let `F = E_(B ∖ I)` and `o_S = k ⊗ o(E_S)`. For natural numbers `a = d + dim E_I` and
`n = d + dim E_B`, the isomorphism of functors `(Compacts X)ᵒᵖ ⥤ (SingleObj Γ_B ⥤ ModuleCat k)`
from the homology in degree `n` of the diagonal action of `Γ_B` on the relative chains
`C(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; o_B^∨)` to the twisted local homology
`Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ o_I^∨` of `regLocusSliceTwistedLocalHomology`, on which `Γ_B` acts
through the restriction `Γ_B → Γ_J`. Its components are
those of `deformationSliceLocalHomologyIso`
(`deformationSliceLocalHomologyActionIso_hom_app_app`); that they commute with the actions is
`deformationSliceLocalHomologyIso_hom_app_equivariant`. Composed with `lim`, its source is
`supportPairInvariantHomology` of the pairs on the slice. -/
def deformationSliceLocalHomologyActionIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSlicePairPresheaf hIJ hJB ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙
        (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ n) ≅
      𝒜.regLocusSliceTwistedLocalHomology k hIJ hJB a ⋙
        (Functor.whiskeringLeft _ _ _).obj (Finset.restrict₂MonoidHom Γ hJB).toFunctor :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents (fun _ ↦ 𝒜.deformationSliceLocalHomologyActionIsoApp k hIJ hJB ha
        hn K.unop)
      (fun {x y} g ↦ by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        exact 𝒜.deformationSliceLocalHomologyActionIsoApp_hom_naturality k hIJ hJB ha hn K.unop g))
    (fun f ↦ by
      ext : 2
      exact 𝒜.deformationSliceLocalHomologyActionIsoApp_hom_naturality_restriction k hIJ hJB ha hn
        f)

/-- **The components of `deformationSliceLocalHomologyActionIso`**: at a compact set `K`, the
identification `TopPair.diagonalChainAction_obj_eq` of the value of the diagonal action with the
relative chain complex, on homology, followed by the component of
`deformationSliceLocalHomologyIso`. -/
theorem deformationSliceLocalHomologyActionIso_hom_app_app [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : Compacts (TopCat.of X)) :
    ((𝒜.deformationSliceLocalHomologyActionIso k hIJ hJB ha hn).hom.app (op K)).app
        (SingleObj.star _) =
      HomologicalComplex.homologyMap (eqToHom (TopPair.diagonalChainAction_obj_eq
        (partialVirtualCoefficients ρ k B)
          (P := (𝒜.deformationSlicePairPresheaf hIJ hJB).obj (op K)) (SingleObj.star _))) n ≫
      (𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn).hom.app (op K) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
