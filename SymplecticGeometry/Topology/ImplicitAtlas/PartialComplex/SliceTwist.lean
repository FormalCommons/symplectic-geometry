/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ZeroSectionCross
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineCurrying
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Local
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The local homology of the slice, twisted by an orientation line

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a Hausdorff space `X`,
`k` a commutative ring and `I ⊆ J ⊆ B` finite sets of indices. Write `F = E_(B ∖ I)`,
`Y_IJ = regLocusSlice hIJ`, `L_S = k ⊗ o(E_S)` for the scalar extension of the orientation line
of `E_S`, `e_I = dim E_I` and `m_B = dim E_B`. The partial slice complex of
`SymplecticGeometry/Topology/ImplicitAtlas/PartialComplex/Local.lean` is built, before taking
invariants, from the local homology of `F × Y_IJ` along the supports
`deformationSlice⁻¹ Z_K = {0} × L_K`, with coefficients in `L_B^∨`. This file identifies that
local homology, as a K-presheaf on `X`, with the local homology of `Y_IJ` along `L_K` with
coefficients in `k`, tensored with `L_I^∨`.

* **The general isomorphism.** For a finite-dimensional real normed space `F`, a space `Y`, a
  monotone map `Z` from the compact sets of a space to the closed sets of `Y`, a flat `k`-module
  `M`, a `k`-module `N` and a natural isomorphism `e : H ⊗ M ≅ Hom(L_F, H) ⊗ N` of functors of a
  `k`-module `H`, `SymplecticGeometry.orientationLineCrossTensorIso` is the isomorphism
  `H_(b+a)(F × Y, F × Y ∖ {0} × Z K; M) ≅ Hₐ(Y, Y ∖ Z K; k) ⊗ N`, `b = dim F`, natural in `K`.
  It is the composite of the change of coefficients `SymplecticGeometry.localHomologyTensorNatIso`
  (inverted), of `e`, and of the inverse of the cross product with the orientation line of `F`,
  `SymplecticGeometry.orientationLineCrossKPresheafHomOf`, which is an isomorphism since the
  sets `Z K` are closed (`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf`).
  `SymplecticGeometry.orientationLineCrossTensorIso_hom_app_comp` says that the isomorphism
  followed by the cross product is the change of coefficients followed by `e`.
* **The supports in `Y_IJ`.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceZeroSupportHom`
  is `K ↦ L_K`, the points `y` with `(0, y) ∈ deformationSlice⁻¹ Z_K`. Then
  `{0} × L_K = deformationSlice⁻¹ Z_K`
  (`TauCeti.ImplicitAtlasWithBoundary.singleton_zero_prod_deformationSliceZeroSupportHom`, from
  `TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`), and each
  `L_K` is closed (`TauCeti.ImplicitAtlasWithBoundary.isClosed_deformationSliceZeroSupportHom`).
* **The slice.** `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso` is the
  isomorphism of K-presheaves of `k`-modules on `X`
  `H_n(F × Y_IJ, F × Y_IJ ∖ {0} × L_K; L_B^∨) ≅ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ L_I^∨`, for natural
  numbers `a = d + e_I` and `n = d + m_B`. It is the general isomorphism for
  `e = Representation.orientationSplittingKoszulTensorDualNatIso`, built from the Koszul-signed
  splitting `L_B ≅ L_F ⊗ L_I` with no further sign, after the equality of supports and the
  degree transport `dim F + a = n` (`Module.finrank_pi_sdiff_add_eq_of_intCast_eq`).
  When `d + e_I < 0` there is no such `a`, and nothing is stated. The case `d + e_I = 0` needs no
  separate treatment: the construction does not look at the boundary of `Y_IJ`.
  `TauCeti.ImplicitAtlasWithBoundary.deformationSliceLocalHomologyIso_hom_app_tmul` describes it
  on elements: the image of a class `v ⊗ φ`, followed by the cross product and read through the
  evaluation at `x ∈ L_F` and `y ∈ L_I`, is `φ (s (x ⊗ y)) • v`, with `s` the inverse of the
  splitting and `v` restricted from `deformationSlice⁻¹ Z_K` to `{0} × L_K`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.A (homology with flat
  coefficients) and Section 3.B (the relative cross product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Set Module TopologicalSpace
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (Y : Type w) [TopologicalSpace Y] (a : ℕ) {W : TopCat.{w}}
  (Z : Compacts W →o Set Y) {M N : ModuleCat.{w} k} [Module.Flat k M]

/-- **Local homology along `{0} × Z K` with flat coefficients, through the orientation line of
`F`.** Let `L = k ⊗ o_F` and `b = dim F`. For a monotone map `Z` from the compact sets of `W` to
the closed sets of `Y`, a flat `k`-module `M` and a natural isomorphism
`e : H ⊗ M ≅ Hom(L, H) ⊗ N` of functors of a `k`-module `H`, the isomorphism of K-presheaves on
`W`, `H_(b+a)(F × Y, F × Y ∖ {0} × Z K; M) ≅ Hₐ(Y, Y ∖ Z K; k) ⊗ N`: the inverse of the change of
coefficients `localHomologyTensorNatIso`, then `e`, then the inverse of the cross product with
the orientation line, `orientationLineCrossKPresheafHomOf`, tensored with `N`. -/
def orientationLineCrossTensorIso
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) :
    (prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
        localHomologyFunctor M (F × Y) (finrank ℝ F + a) ≅
      Z.monotone.functor.op ⋙ localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) Y a ⋙
        tensorRight N :=
  haveI := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
  Functor.isoWhiskerLeft _ (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).symm ≪≫
    Functor.isoWhiskerLeft ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
      localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (F × Y) (finrank ℝ F + a)) e ≪≫
    Functor.isoWhiskerRight (asIso (orientationLineCrossKPresheafHomOf k F Y a Z)).symm
      (tensorRight N)

theorem orientationLineCrossTensorIso_def
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) :
    orientationLineCrossTensorIso k F Y a Z e hZ =
      haveI := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
      Functor.isoWhiskerLeft _ (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).symm ≪≫
        Functor.isoWhiskerLeft ((prodSupportOf {(0 : F)} Z).monotone.functor.op ⋙
          localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (F × Y) (finrank ℝ F + a)) e ≪≫
        Functor.isoWhiskerRight (asIso (orientationLineCrossKPresheafHomOf k F Y a Z)).symm
          (tensorRight N) :=
  (rfl)

/-- **`orientationLineCrossTensorIso` followed by the cross product.** At a compact set `K`, the
isomorphism followed by the cross product with the orientation line of `F`, tensored with `N`,
is the inverse of the change of coefficients `Hₙ(F × Y, F × Y ∖ {0} × Z K; k) ⊗ M ≅
Hₙ(F × Y, F × Y ∖ {0} × Z K; M)` followed by `e`. -/
theorem orientationLineCrossTensorIso_hom_app_comp
    (e : tensorRight M ≅
      ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) ⋙ tensorRight N)
    (hZ : ∀ K, IsClosed (Z K)) (K : (Compacts W)ᵒᵖ) :
    (orientationLineCrossTensorIso k F Y a Z e hZ).hom.app K ≫
        ((orientationLineCrossKPresheafHomOf k F Y a Z).app K ▷ N) =
      (localHomologyTensorNatIso M (F × Y) (finrank ℝ F + a)).inv.app
          ((prodSupportOf {(0 : F)} Z).monotone.functor.op.obj K) ≫
        e.hom.app _ := by
  have := isIso_orientationLineCrossKPresheafHomOf k F Y a Z hZ
  rw [orientationLineCrossTensorIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    asIso_inv, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatIso.isIso_inv_app, Category.assoc]
  simp only [Functor.comp_obj, Functor.op_obj, Monotone.functor_obj, Functor.flip_obj_obj,
    curriedTensor_obj_obj, localHomologyTensorNatIso_inv_app, Functor.flip_obj_map, Functor.map_inv,
    NatIso.isIso_inv_app, curriedTensor_map_app, inv_whiskerRight, inv_hom_whiskerRight']
  -- The identity is that of an object written with `ModuleCat.of k k` in place of `𝟙_`.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end SymplecticGeometry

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
`deformationSlice⁻¹ Z_K`, as a monotone function of the compact set `K ⊆ X`. Then
`{0} × L_K = deformationSlice⁻¹ Z_K`
(`singleton_zero_prod_deformationSliceZeroSupportHom`). -/
def deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.regLocusSlice hIJ) :=
  ⟨fun K ↦ Prod.mk 0 ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K,
    fun _ _ h ↦ preimage_mono ((𝒜.deformationSliceSupportHom hIJ hJB).monotone h)⟩

@[simp]
theorem deformationSliceZeroSupportHom_apply {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      Prod.mk 0 ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K :=
  (rfl)

/-- The supports on the slice are the products `{0} × L_K`, since every point of
`deformationSlice⁻¹ Z_K` has first coordinate `0`
(`preimage_deformationSlice_deformationSupport`). -/
theorem singleton_zero_prod_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    {0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      𝒜.deformationSliceSupportHom hIJ hJB K := by
  ext ⟨e', y⟩
  rw [deformationSliceZeroSupportHom_apply, deformationSliceSupportHom_apply,
    preimage_deformationSlice_deformationSupport, mem_prod, mem_preimage, mem_prod, mem_prod,
    mem_singleton_iff]
  exact ⟨fun ⟨he, _, hy⟩ ↦ ⟨he, hy⟩, fun ⟨he, hy⟩ ↦ ⟨he, rfl, hy⟩⟩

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

/-! ### The isomorphism on the slice -/

variable (k : Type w) [CommRing k]

/-- **The local homology of the slice with coefficients in the dual orientation line of `E_B`.**
Let `F = E_(B ∖ I)`, `Y_IJ = regLocusSlice hIJ` and `L_S = k ⊗ o(E_S)`. For natural numbers
`a = d + dim E_I` and `n = d + dim E_B`, the isomorphism of K-presheaves of `k`-modules on a
Hausdorff `X`, natural in the compact set `K`,
`H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; L_B^∨) ≅ Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ L_I^∨`. It
is `orientationLineCrossTensorIso` for the supports `L_K` and the isomorphism
`H ⊗ L_B^∨ ≅ Hom(L_F, H) ⊗ L_I^∨` of the Koszul-signed splitting of `L_B`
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
  eqToIso (by
    rw [← prodSupportOf_deformationSliceZeroSupportHom,
      ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
      Representation.dualOrientationLine_obj]) ≪≫
    orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
      (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)

theorem deformationSliceLocalHomologyIso_def [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    𝒜.deformationSliceLocalHomologyIso k hIJ hJB ha hn =
      eqToIso (by
        rw [← prodSupportOf_deformationSliceZeroSupportHom,
          ← finrank_pi_sdiff_add_eq_of_intCast_eq (hIJ.trans hJB) ha hn,
          Representation.dualOrientationLine_obj]) ≪≫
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

/-- **`deformationSliceLocalHomologyIso` on elements.** Let `n = dim F + a`, `s : L_F ⊗ L_I ≅ L_B`
the inverse of the Koszul-signed splitting (`Representation.orientationSplittingKoszulIso`),
`v ∈ H_n(F × Y_IJ, F × Y_IJ ∖ deformationSlice⁻¹ Z_K; k)` and `φ ∈ L_B^∨`. Take the image of the
class `v ⊗ φ` with coefficients in `L_B^∨` in `Hₐ(Y_IJ, Y_IJ ∖ L_K; k) ⊗ L_I^∨`, apply the cross
product with the orientation line of `F` to its first factor, and read the result through the
evaluation `f ⊗ χ ↦ χ y • f x` at `x ∈ L_F` and `y ∈ L_I`. The result is `φ (s (x ⊗ y))` times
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

end TauCeti.ImplicitAtlasWithBoundary
