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
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OrientationModule
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Restriction
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# Scratch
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

/-- test -/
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
    Functor.isoWhiskerRight (asIso (orientationLineCrossKPresheafHomOf k F Y a Z)).symm (tensorRight N)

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

/-- test -/
def deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.regLocusSlice hIJ) :=
  ⟨fun K ↦ Prod.mk 0 ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K,
    fun _ _ h ↦ preimage_mono ((𝒜.deformationSliceSupportHom hIJ hJB).monotone h)⟩

theorem deformationSliceZeroSupportHom_apply {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSliceZeroSupportHom hIJ hJB K =
      Prod.mk 0 ⁻¹' 𝒜.deformationSliceSupportHom hIJ hJB K :=
  (rfl)

theorem singleton_zero_prod_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    {0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K = 𝒜.deformationSliceSupportHom hIJ hJB K := by
  ext ⟨e', y⟩
  rw [deformationSliceZeroSupportHom_apply, deformationSliceSupportHom_apply,
    preimage_deformationSlice_deformationSupport, mem_prod, mem_preimage, mem_prod, mem_prod,
    mem_singleton_iff]
  exact ⟨fun ⟨he, _, hy⟩ ↦ ⟨he, hy⟩, fun ⟨he, hy⟩ ↦ ⟨he, rfl, hy⟩⟩

theorem prodSupportOf_deformationSliceZeroSupportHom {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    prodSupportOf {0} (𝒜.deformationSliceZeroSupportHom hIJ hJB) =
      𝒜.deformationSliceSupportHom hIJ hJB :=
  OrderHom.ext _ _ (funext fun K ↦ by
    rw [prodSupportOf_apply, singleton_zero_prod_deformationSliceZeroSupportHom])

theorem isClosed_deformationSliceZeroSupportHom [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Compacts (TopCat.of X)) :
    IsClosed (𝒜.deformationSliceZeroSupportHom hIJ hJB K) :=
  ((isClosed_deformationSupport (K.isCompact.isClosed)).preimage
    (𝒜.deformationSlice hIJ hJB).continuous).preimage (Continuous.prodMk_right 0)

private theorem finrank_add_eq_of_natCast_eq {I B : Finset A} (hIB : I ⊆ B) {a n : ℕ}
    (ha : (a : ℤ) = d + finrank ℝ ((α : I) → E α))
    (hn : (n : ℤ) = d + finrank ℝ ((α : B) → E α)) :
    finrank ℝ ((α : ↥(B \ I)) → E α) + a = n := by
  have := finrank_pi_finset_eq_add_sdiff (R := ℝ) (M := E) hIB
  omega


variable (k : Type w) [CommRing k]

/-- test -/
def deformationSliceLocalHomologyIso [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)
    {a n : ℕ} (h : finrank ℝ ((α : ↥(B \ I)) → E α) + a = n) :
    (𝒜.deformationSliceSupportHom hIJ hJB).monotone.functor.op ⋙
        localHomologyFunctor ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) n ≅
      (𝒜.deformationSliceZeroSupportHom hIJ hJB).monotone.functor.op ⋙
        localHomologyFunctor (𝟙_ (ModuleCat.{w} k)) (𝒜.regLocusSlice hIJ) a ⋙
          tensorRight (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) :=
  eqToIso (by
    rw [← prodSupportOf_deformationSliceZeroSupportHom, h, Representation.dualOrientationLine_obj]) ≪≫
    orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
      (𝒜.deformationSliceZeroSupportHom hIJ hJB)
      (Representation.orientationSplittingKoszulTensorDualNatIso ρ
        k (hIJ.trans hJB))
      (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)


theorem deformationSliceLocalHomologyIso_def [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) {a n : ℕ} (h : finrank ℝ ((α : ↥(B \ I)) → E α) + a = n) :
    𝒜.deformationSliceLocalHomologyIso k hIJ hJB h =
      eqToIso (by
        rw [← prodSupportOf_deformationSliceZeroSupportHom, h,
          Representation.dualOrientationLine_obj]) ≪≫
        orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) :=
  (rfl)

theorem deformationSliceLocalHomologyIso_hom_app [T2Space X] {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (a : ℕ) (K : Compacts (TopCat.of X)) :
    (𝒜.deformationSliceLocalHomologyIso k hIJ hJB rfl).hom.app (op K) =
      localHomologyRestriction ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset
          (finrank ℝ ((α : ↥(B \ I)) → E α) + a) ≫
        (orientationLineCrossTensorIso k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)
          (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
          (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB)).hom.app (op K) := by
  rw [deformationSliceLocalHomologyIso_def, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app,
    localHomologyRestriction_eq_eqToHom _ (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K)]
  rfl


theorem deformationSliceLocalHomologyIso_hom_app_tmul [T2Space X] {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (a : ℕ) (K : Compacts (TopCat.of X))
    (v : localHomology (A := ModuleCat.{w} k) (𝟙_ (ModuleCat.{w} k)) (𝒜.deformationSliceSupportHom hIJ hJB K)
      (finrank ℝ ((α : ↥(B \ I)) → E α) + a))
    (φ : Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))
    (x : k ⊗[ℤ] orientationModule ((α : ↥(B \ I)) → E α))
    (y : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    TensorProduct.lift ((LinearMap.lsmul k _).compl₁₂ (Module.Dual.eval k _ y)
        (((ihom.ev (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(B \ I)) → E α)))).app _).hom ∘ₗ TensorProduct.mk k _ _ x)).flip
      (((orientationLineCrossKPresheafHomOf k ((α : ↥(B \ I)) → E α) (𝒜.regLocusSlice hIJ) a
          (𝒜.deformationSliceZeroSupportHom hIJ hJB)).app (op K) ▷ _).hom
        ((𝒜.deformationSliceLocalHomologyIso k hIJ hJB rfl).hom.app (op K)
          ((localHomologyTensorIso
            (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))) _ _).hom
              (v ⊗ₜ φ)))) =
      φ ((Representation.orientationSplittingKoszulIso ρ k (hIJ.trans hJB)).hom (x ⊗ₜ y)) •
        localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
          (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _ v := by
  let LB := ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α)))
  have hmor := orientationLineCrossTensorIso_hom_app_comp k ((α : ↥(B \ I)) → E α)
    (𝒜.regLocusSlice hIJ) a (𝒜.deformationSliceZeroSupportHom hIJ hJB)
    (Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB))
    (𝒜.isClosed_deformationSliceZeroSupportHom hIJ hJB) (op K)
  have hnat := localHomologyTensorIso_hom_naturality_restriction
    (ModuleCat.of k (Module.Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
    (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset
    (finrank ℝ ((α : ↥(B \ I)) → E α) + a)
  have h3 : (localHomologyTensorIso LB _ _).hom (localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
      (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _ v ⊗ₜ φ) =
      localHomologyRestriction LB
        (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _
        ((localHomologyTensorIso LB _ _).hom (v ⊗ₜ φ)) :=
    ConcreteCategory.congr_hom hnat (v ⊗ₜ φ)
  have h5 : (localHomologyTensorNatIso LB _ (finrank ℝ ((α : ↥(B \ I)) → E α) + a)).inv.app
      (op ({0} ×ˢ 𝒜.deformationSliceZeroSupportHom hIJ hJB K))
      (localHomologyRestriction LB
        (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _
        ((localHomologyTensorIso LB _ _).hom (v ⊗ₜ φ))) =
      localHomologyRestriction (𝟙_ (ModuleCat.{w} k))
        (𝒜.singleton_zero_prod_deformationSliceZeroSupportHom hIJ hJB K).subset _ v ⊗ₜ φ := by
    rw [← h3, localHomologyTensorNatIso_inv_app]
    exact Iso.hom_inv_id_apply _ _
  refine Eq.trans (congrArg (TensorProduct.lift _) ?_)
    (Representation.orientationSplittingKoszulTensorDualNatIso_hom_app_tmul ρ k (hIJ.trans hJB) _
      _ φ x y)
  rw [deformationSliceLocalHomologyIso_hom_app]
  -- The objects of `hmor` and of `h5` are written as values of functors, and agree with those of
  -- the goal only by unfolding them.
  exact ((ConcreteCategory.congr_hom hmor _).trans (ConcreteCategory.comp_apply _ _ _)).trans
    (congrArg (ConcreteCategory.hom
      ((Representation.orientationSplittingKoszulTensorDualNatIso ρ k (hIJ.trans hJB)).hom.app _))
      h5)

end TauCeti.ImplicitAtlasWithBoundary
