/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Ihom
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Twisting by the dual of a tensor product of finite projective modules

Let `R` be a commutative ring, `M` and `N` finite projective `R`-modules and `e : M ⊗ N ≅ L` an
isomorphism in `ModuleCat R`. Precomposition with `e` and Mathlib's
`TensorProduct.dualDistribEquiv` identify the dual `L^∨` with `M^∨ ⊗ N^∨`. Combined with the
associator, the braiding and Tau Ceti's contraction `ModuleCat.dualTensorIhomNatIso`,
`M^∨ ⊗ H ≅ Hom(M, H)`, this turns a twist by `L^∨` into the internal hom out of `M` followed by a
twist by `N^∨`: `H ⊗ L^∨ ≅ Hom(M, H) ⊗ N^∨`, naturally in the module `H`.

## Main definitions

* `ModuleCat.dualIsoOfTensorIso e`: the isomorphism `L^∨ ≅ M^∨ ⊗ N^∨`.
* `ModuleCat.tensorDualNatIsoOfTensorIso e`: the natural isomorphism
  `tensorRight L^∨ ≅ ihom M ⋙ tensorRight N^∨`.

## Main statements

* `ModuleCat.dualDistribEquiv_dualIsoOfTensorIso_hom`: read through `dualDistribEquiv`,
  `dualIsoOfTensorIso e` sends `φ` to `φ ∘ e`.
* `ModuleCat.dualIsoOfTensorIso_inv_tmul_apply`: its inverse sends `a ⊗ b` to the functional
  `e (x ⊗ y) ↦ a x * b y`.
* `ModuleCat.tensorDualNatIsoOfTensorIso_hom_app_tmul_inv_tmul`: on `v ⊗ φ` with `φ` the image
  of `a ⊗ b`, `tensorDualNatIsoOfTensorIso e` gives the contraction `x ↦ a x • v` tensored with
  `b`.
* `ModuleCat.tensorDualNatIsoOfTensorIso_hom_app_tmul`: on elements, read
  `Hom(M, H) ⊗ N^∨` through `f ⊗ χ ↦ χ y • f x`; then `v ⊗ φ` goes to `φ (e (x ⊗ y)) • v`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped TensorProduct

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {M N L : ModuleCat.{u} R}
  [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]

/-- For finite projective modules `M` and `N` and an isomorphism `e : M ⊗ N ≅ L`, the
isomorphism `L^∨ ≅ M^∨ ⊗ N^∨` of duals that precomposes a functional on `L` with `e`, and then
identifies the dual of `M ⊗ N` with `M^∨ ⊗ N^∨` by `TensorProduct.dualDistribEquiv`. -/
def dualIsoOfTensorIso (e : M ⊗ N ≅ L) :
    of R (Module.Dual R L) ≅ of R (Module.Dual R M) ⊗ of R (Module.Dual R N) :=
  (e.toLinearEquiv.dualMap ≪≫ₗ (TensorProduct.dualDistribEquiv R M N).symm).toModuleIso

theorem dualIsoOfTensorIso_def (e : M ⊗ N ≅ L) :
    dualIsoOfTensorIso e =
      (e.toLinearEquiv.dualMap ≪≫ₗ (TensorProduct.dualDistribEquiv R M N).symm).toModuleIso :=
  (rfl)

/-- Read through `TensorProduct.dualDistribEquiv`, `dualIsoOfTensorIso e` sends a functional `φ`
on `L` to `φ ∘ e`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem dualDistribEquiv_dualIsoOfTensorIso_hom (e : M ⊗ N ≅ L) (φ : Module.Dual R L) :
    TensorProduct.dualDistribEquiv R M N
        (DFunLike.coe
          (F := Module.Dual R L →ₗ[R] ↑(of R (Module.Dual R M) ⊗ of R (Module.Dual R N)))
          (dualIsoOfTensorIso e).hom.hom φ) =
      φ ∘ₗ e.hom.hom := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [dualIsoOfTensorIso_def, LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.dualMap_apply, LinearMap.comp_apply, ← LinearEquiv.coe_toLinearMap,
    Iso.toLinearMap_toLinearEquiv]

/-- The inverse of `dualIsoOfTensorIso e` sends `a ⊗ b` to the functional on `L` that takes
`e (x ⊗ y)` to `a x * b y`. -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
theorem dualIsoOfTensorIso_inv_tmul_apply (e : M ⊗ N ≅ L) (a : Module.Dual R M)
    (b : Module.Dual R N) (x : M) (y : N) :
    DFunLike.coe (F := ↑(of R (Module.Dual R M) ⊗ of R (Module.Dual R N)) →ₗ[R] Module.Dual R L)
      (α := ↑(of R (Module.Dual R M) ⊗ of R (Module.Dual R N))) (dualIsoOfTensorIso e).inv.hom
      (a ⊗ₜ b : Module.Dual R M ⊗[R] Module.Dual R N) (e.hom (x ⊗ₜ y)) = a x * b y := by
  have h := dualDistribEquiv_dualIsoOfTensorIso_hom e ((dualIsoOfTensorIso e).inv (a ⊗ₜ b))
  rw [Iso.inv_hom_id_apply] at h
  have := LinearMap.congr_fun h (x ⊗ₜ y)
  rw [TensorProduct.dualDistribEquiv_tmul_tmul, LinearMap.comp_apply] at this
  rw [← this, mul_comm]

/-- For finite projective modules `M` and `N` and an isomorphism `e : M ⊗ N ≅ L`, the natural
isomorphism `H ⊗ L^∨ ≅ Hom(M, H) ⊗ N^∨` of functors of the module `H`: the dual
`L^∨ ≅ M^∨ ⊗ N^∨` of `e` (`dualIsoOfTensorIso`), followed by the associator, the braiding
`H ⊗ M^∨ ≅ M^∨ ⊗ H` and the contraction `M^∨ ⊗ H ≅ Hom(M, H)` of Tau Ceti's
`ModuleCat.dualTensorIhomNatIso`. -/
def tensorDualNatIsoOfTensorIso (e : M ⊗ N ≅ L) :
    tensorRight (of R (Module.Dual R L)) ≅ ihom M ⋙ tensorRight (of R (Module.Dual R N)) :=
  (tensoringRight _).mapIso (dualIsoOfTensorIso e) ≪≫ tensorRightTensor _ _ ≪≫
    Functor.isoWhiskerRight ((BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫
      dualTensorIhomNatIso M) _

theorem tensorDualNatIsoOfTensorIso_def (e : M ⊗ N ≅ L) :
    tensorDualNatIsoOfTensorIso e =
      (tensoringRight _).mapIso (dualIsoOfTensorIso e) ≪≫ tensorRightTensor _ _ ≪≫
        Functor.isoWhiskerRight ((BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫
          dualTensorIhomNatIso M) _ :=
  (rfl)

/-- On a tensor `v ⊗ φ` with `φ` the image of `a ⊗ b` under the inverse of
`dualIsoOfTensorIso e`, `tensorDualNatIsoOfTensorIso e` gives the contraction of `a ⊗ v`,
the map `x ↦ a x • v`, tensored with `b`. -/
theorem tensorDualNatIsoOfTensorIso_hom_app_tmul_inv_tmul (e : M ⊗ N ≅ L) (H : ModuleCat.{u} R)
    (v : H) (a : Module.Dual R M) (b : Module.Dual R N) :
    (tensorDualNatIsoOfTensorIso e).hom.app H (v ⊗ₜ (dualIsoOfTensorIso e).inv (a ⊗ₜ b)) =
      (dualTensorIhomIso M H).hom (a ⊗ₜ v) ⊗ₜ b := by
  simp only [tensorDualNatIsoOfTensorIso_def, Functor.isoWhiskerRight_trans, Iso.trans_hom,
    Functor.mapIso_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.flip_map_app, curriedTensor_obj_map, tensorRightTensor_hom_app,
    Functor.whiskerRight_app, BraidedCategory.tensorLeftIsoTensorRight_inv_app,
    Functor.flip_obj_map, curriedTensor_map_app, dualTensorIhomNatIso_hom_app,
    ConcreteCategory.comp_apply]
  rw [MonoidalCategory.whiskerLeft_apply, hom_inv_apply, MonoidalCategory.associator_inv_apply,
    MonoidalCategory.whiskerRight_apply, MonoidalCategory.braiding_inv_apply,
    MonoidalCategory.whiskerRight_apply]

/-- **`tensorDualNatIsoOfTensorIso` on elements.** For `x ∈ M` and `y ∈ N`, read
`Hom(M, H) ⊗ N^∨` through the evaluation `f ⊗ χ ↦ χ y • f x` (with `f x` the internal-hom
evaluation `ihom.ev`). Then the image of `v ⊗ φ`, for `v ∈ H` and `φ ∈ L^∨`, is
`φ (e (x ⊗ y)) • v`. -/
theorem tensorDualNatIsoOfTensorIso_hom_app_tmul (e : M ⊗ N ≅ L) (H : ModuleCat.{u} R) (v : H)
    (φ : Module.Dual R L) (x : M) (y : N) :
    TensorProduct.lift ((LinearMap.lsmul R H).compl₁₂ (Module.Dual.eval R N y)
        (((ihom.ev M).app H).hom ∘ₗ TensorProduct.mk R M _ x)).flip
      ((tensorDualNatIsoOfTensorIso e).hom.app H (v ⊗ₜ φ)) = φ (e.hom (x ⊗ₜ y)) • v := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, (dualIsoOfTensorIso e).inv ψ = φ :=
    ⟨(dualIsoOfTensorIso e).hom φ, inv_hom_apply _ _⟩
  induction ψ using TensorProduct.inductionOn with
  | tmul a b =>
    rw [tensorDualNatIsoOfTensorIso_hom_app_tmul_inv_tmul, dualIsoOfTensorIso_inv_tmul_apply]
    simp only [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
      Module.Dual.eval_apply, LinearMap.comp_apply]
    rw [TensorProduct.mk_apply, dualTensorIhomIso_ev, LinearMap.lsmul_apply, smul_smul, mul_comm]
  | add p q hp hq => simp_all [TensorProduct.tmul_add, add_smul]

end ModuleCat

end
