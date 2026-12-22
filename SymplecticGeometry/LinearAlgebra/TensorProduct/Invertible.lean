/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.PicardGroup

/-!
# Cancelling an invertible factor from a space of linear maps

Let `M` be an invertible module over a commutative semiring `R` (`Module.Invertible R M`), for
instance a free module of rank one (Tau Ceti's `Module.Invertible.of_finrank_eq_one`) or the base
change of an invertible module. Tensoring with `M` is then an auto-equivalence of the category of
`R`-modules (Mathlib's `Module.Invertible.rTensorEquiv`), so linear maps `M → M ⊗ N` are the same
as linear maps `R → N`, that is, elements of `N`. More generally, a linear equivalence
`e : P ≃ M ⊗ N` identifies the linear maps `M → P` with `N`
(`Module.Invertible.linearMapEquivOfEquivTensor`); the element `n` corresponds to the map
`m ↦ e⁻¹ (m ⊗ n)`.

## Main definitions

* `Module.Invertible.linearMapEquivOfEquivTensor`: for invertible `M` and `e : P ≃ M ⊗ N`, the
  linear equivalence `(M →ₗ P) ≃ N`.

## Main results

* `Module.Invertible.linearMapEquivOfEquivTensor_symm_apply`: the inverse sends `n` to
  `m ↦ e⁻¹ (m ⊗ n)`.
* `Module.Invertible.apply_linearMapEquivOfEquivTensor`: a linear map `f : M → P` satisfies
  `e (f m) = m ⊗ n` for the element `n` that corresponds to it.
* `Module.Invertible.linearMapEquivOfEquivTensor_trans_congr_comp` and
  `Module.Invertible.linearMapEquivOfEquivTensor_trans_congr_refl_apply`: naturality in `M` and
  in `N`.
* `Module.Invertible.linearMapEquivOfEquivTensor_congr_assoc_apply`: through a decomposition
  `P ≃ M₁ ⊗ Q`, `Q ≃ M₂ ⊗ N`, the element attached to a linear map `f : M → P`, with
  `c : M₁ ⊗ M₂ ≃ M`, is obtained by currying `f ∘ c`, first in `M₁`, then in `M₂`.

## Main instances

* An invertible module over a commutative ring is finitely presented.
-/

public section

open TensorProduct

namespace Module.Invertible

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] [Module R M] [Module R N] [Module R P] [Module.Invertible R M]

/-- For an invertible module `M` and a linear equivalence `e : P ≃ M ⊗ N`, the linear maps
`M → P` are identified with `N`: the element `n` corresponds to the map `m ↦ e⁻¹ (m ⊗ n)`
(`linearMapEquivOfEquivTensor_symm_apply`). -/
noncomputable def linearMapEquivOfEquivTensor (e : P ≃ₗ[R] M ⊗[R] N) :
    (M →ₗ[R] P) ≃ₗ[R] N :=
  LinearEquiv.arrowCongr (TensorProduct.lid R M).symm (e ≪≫ₗ TensorProduct.comm R M N) ≪≫ₗ
    (rTensorEquiv R N (TensorProduct.comm R M (Dual R M) ≪≫ₗ linearEquiv R M)).symm ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R N

/-- The inverse of `linearMapEquivOfEquivTensor e` sends `n` to the map `m ↦ e⁻¹ (m ⊗ n)`. -/
@[simp]
theorem linearMapEquivOfEquivTensor_symm_apply (e : P ≃ₗ[R] M ⊗[R] N) (n : N) (m : M) :
    (linearMapEquivOfEquivTensor e).symm n m = e.symm (m ⊗ₜ n) := by
  simp [linearMapEquivOfEquivTensor, rTensorEquiv]

/-- The element `n` of `N` that corresponds to a linear map `f : M → P` is the one with
`e (f m) = m ⊗ n` for every `m`. -/
theorem apply_linearMapEquivOfEquivTensor (e : P ≃ₗ[R] M ⊗[R] N) (f : M →ₗ[R] P) (m : M) :
    e (f m) = m ⊗ₜ linearMapEquivOfEquivTensor e f := by
  conv_lhs => rw [← (linearMapEquivOfEquivTensor e).symm_apply_apply f]
  rw [linearMapEquivOfEquivTensor_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Naturality in `M`.** For a linear equivalence `c : M' ≃ M` of invertible modules, the
element attached to `f ∘ c` through `P ≃ M ⊗ N ≃ M' ⊗ N` is the one attached to `f` through
`e`. -/
theorem linearMapEquivOfEquivTensor_trans_congr_comp {M' : Type*} [AddCommMonoid M']
    [Module R M'] [Module.Invertible R M'] (e : P ≃ₗ[R] M ⊗[R] N) (c : M' ≃ₗ[R] M)
    (f : M →ₗ[R] P) :
    linearMapEquivOfEquivTensor (e ≪≫ₗ TensorProduct.congr c.symm (LinearEquiv.refl R N))
        (f ∘ₗ c.toLinearMap) =
      linearMapEquivOfEquivTensor e f := by
  rw [← LinearEquiv.eq_symm_apply]
  ext m'
  simp [← apply_linearMapEquivOfEquivTensor]

/-- **Naturality in `N`.** For a linear equivalence `g : N ≃ N'`, the element attached to `f`
through `P ≃ M ⊗ N ≃ M ⊗ N'` is the image under `g` of the one attached to `f` through `e`. -/
theorem linearMapEquivOfEquivTensor_trans_congr_refl_apply {N' : Type*} [AddCommMonoid N']
    [Module R N'] (e : P ≃ₗ[R] M ⊗[R] N) (g : N ≃ₗ[R] N') (f : M →ₗ[R] P) :
    linearMapEquivOfEquivTensor (e ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R M) g) f =
      g (linearMapEquivOfEquivTensor e f) := by
  rw [← LinearEquiv.eq_symm_apply]
  ext m
  simp [← apply_linearMapEquivOfEquivTensor]

/-- **A decomposition in two steps.** Let `e₁ : P ≃ M₁ ⊗ Q` and `e₂ : Q ≃ M₂ ⊗ N`, with `M₁`
and `M₂` invertible, and let `c : M₁ ⊗ M₂ ≃ M` with `M` invertible. Through the composite
`P ≃ M₁ ⊗ (M₂ ⊗ N) ≃ (M₁ ⊗ M₂) ⊗ N ≃ M ⊗ N`, a linear map `f : M → P` corresponds to the element
that `e₂` attaches to the map `M₂ → Q` sending `m₂` to the element that `e₁` attaches to
`m₁ ↦ f (c (m₁ ⊗ m₂))`: the curried form of `f ∘ c`, first in `M₁`, then in `M₂`. -/
theorem linearMapEquivOfEquivTensor_congr_assoc_apply {M₁ M₂ Q : Type*} [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid Q] [Module R M₁] [Module R M₂] [Module R Q]
    [Module.Invertible R M₁] [Module.Invertible R M₂] (e₁ : P ≃ₗ[R] M₁ ⊗[R] Q)
    (e₂ : Q ≃ₗ[R] M₂ ⊗[R] N) (c : M₁ ⊗[R] M₂ ≃ₗ[R] M) (f : M →ₗ[R] P) :
    linearMapEquivOfEquivTensor (e₁ ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R M₁) e₂ ≪≫ₗ
        (TensorProduct.assoc R M₁ M₂ N).symm ≪≫ₗ TensorProduct.congr c (LinearEquiv.refl R N)) f =
      linearMapEquivOfEquivTensor e₂
        ((linearMapEquivOfEquivTensor e₁).toLinearMap ∘ₗ
          (TensorProduct.curry (f ∘ₗ c.toLinearMap)).flip) := by
  rw [← LinearEquiv.eq_symm_apply]
  refine (LinearMap.ext fun m ↦ ?_).symm
  obtain ⟨t, rfl⟩ := c.surjective m
  induction t using TensorProduct.inductionOn with
  | tmul m₁ m₂ => simp [← apply_linearMapEquivOfEquivTensor]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- An invertible module over a commutative ring is finitely presented, being finitely generated
and projective. Mathlib does not make `Module.finitePresentation_of_projective` an instance, so
this case is one here. -/
instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Module.FinitePresentation R M :=
  Module.finitePresentation_of_projective _ _

end Module.Invertible

end
