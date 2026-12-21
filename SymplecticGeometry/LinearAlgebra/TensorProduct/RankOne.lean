/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Cancelling a free factor of rank one from a tensor product

Let `L` be a free module of rank one over a commutative ring `R`, with a basis indexed by `Unit`.
A bijective linear map `g : L ⊗ N → M` makes the map `N → Hom_R(L, M)`, sending `n` to
`l ↦ g (l ⊗ n)`, bijective (`Module.Basis.bijective_flip_mk_compr₂`): evaluating a linear map
`L → M` at the basis vector `e` is bijective, and after it the map is `n ↦ g (e ⊗ n)`, which is
bijective since `n ↦ e ⊗ n` is.
-/

public section

open scoped TensorProduct

namespace Module.Basis

variable {R L N M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M]

/-- For a module `L` with a basis indexed by `Unit`, the map `n ↦ e ⊗ n` into `L ⊗ N`, `e` the
basis vector, is bijective. -/
theorem bijective_mk_unit (b : Basis Unit R L) :
    Function.Bijective (TensorProduct.mk R L N (b ())) := by
  let e : L ⊗[R] N ≃ₗ[R] N := (TensorProduct.congr (b.equivFun.trans
    (LinearEquiv.funUnique Unit R R)) (LinearEquiv.refl R N)).trans (TensorProduct.lid R N)
  have he : ⇑(TensorProduct.mk R L N (b ())) = e.symm := by
    funext n
    refine e.injective ?_
    simp [e]
  rw [he]
  exact e.symm.bijective

/-- **Cancelling a free factor of rank one.** For a module `L` with a basis indexed by `Unit` and a
bijective linear map `g : L ⊗ N → M`, the map `N → (L →ₗ M)` sending `n` to `l ↦ g (l ⊗ n)` is
bijective. -/
theorem bijective_flip_mk_compr₂ (b : Basis Unit R L) {g : L ⊗[R] N →ₗ[R] M}
    (hg : Function.Bijective g) :
    Function.Bijective ((TensorProduct.mk R L N).flip.compr₂ g) := by
  -- Evaluation at the basis vector is bijective.
  have heval : Function.Bijective fun φ : L →ₗ[R] M ↦ φ (b ()) := by
    have : (fun φ : L →ₗ[R] M ↦ φ (b ())) =
        ⇑((b.constr R).symm.trans (LinearEquiv.funUnique Unit R M)) := by
      funext φ
      simp
    rw [this]
    exact LinearEquiv.bijective _
  refine (heval.of_comp_iff' _).1 ?_
  have : (fun φ : L →ₗ[R] M ↦ φ (b ())) ∘ (TensorProduct.mk R L N).flip.compr₂ g =
      g ∘ TensorProduct.mk R L N (b ()) := by
    funext n
    simp
  rw [this]
  exact hg.comp b.bijective_mk_unit

end Module.Basis

end
