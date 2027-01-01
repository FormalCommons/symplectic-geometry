/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Whiskering
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The twist by the orientation line of a real vector space

For a commutative ring `k` and a real normed space `F`, many comparisons of
orientation sheaves twist a sheaf of `k`-modules by the orientation line `k ⊗ o(F)` of `F`: they
apply the internal hom `Hom(k ⊗ o(F), -)` of `ModuleCat k` to it, where `o(F)` is Tau Ceti's
`TauCeti.orientationModule F`. This file gives that functor a notation, for the slice comparisons
of the orientation sheaves of charted spaces and for the twists of implicit atlases by the
orientation line of a product of obstruction spaces.

A linear equivalence `L : F ≃ₗ[ℝ] F'` changes the twist of a sheaf through the base change to `k`
of Tau Ceti's `LinearEquiv.orientationModuleEquiv` for `L`, applied to the sheaf with
`MonoidalClosed.pre` and `sheafCompose_map`. For the identity of `F` that base change is the
identity morphism (`LinearEquiv.ofHom_baseChange_orientationModuleEquiv_refl`, and its `symm`
form), and so is the change of the twist of a sheaf
(`LinearEquiv.sheafCompose_map_pre_ofHom_baseChange_orientationModuleEquiv_refl_app`, and its
`symm` form), which removes it from the statements proved for a general `L`.

## Notation

* `𝕆ᵥ[k] F`, scoped in `TauCeti`: the functor `Hom(k ⊗ o(F), -)` on `ModuleCat k`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.1
  (the orientation line of a real vector space).
-/

public section

namespace TauCeti

/-- `𝕆ᵥ[k] F` is the twist `Hom(k ⊗ o(F), -)` by the `k`-module `k ⊗ o(F)`, for the orientation
module `o(F)` of a real normed space `F`. -/
-- `k` is an argument, since a notation that is not local cannot see the section variables of the
-- file that uses it. The expansion writes `TensorProduct ℤ k _`, not the scoped `k ⊗[ℤ] _`, so
-- that it needs no other scope open.
scoped notation3:max "𝕆ᵥ[" k "] " F:max =>
  CategoryTheory.ihom (ModuleCat.of k (TensorProduct ℤ k (TauCeti.orientationModule F)))

/-! The notation prints back as written, also when its argument prints in parentheses. -/

/--
trace: F : Type
inst✝³ : NormedAddCommGroup F
inst✝² : NormedSpace ℝ F
E : ℕ → Type
inst✝¹ : (n : ℕ) → NormedAddCommGroup (E n)
inst✝ : (n : ℕ) → NormedSpace ℝ (E n)
⊢ ∃ G H, G = 𝕆ᵥ[ℤ] F ∧ H = 𝕆ᵥ[ℤ] ((n : Fin 2) → E ↑n)
-/
#guard_msgs in
example (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)] :
    ∃ G H, G = 𝕆ᵥ[ℤ] F ∧ H = 𝕆ᵥ[ℤ] ((n : Fin 2) → E n) := by
  trace_state
  exact ⟨_, _, rfl, rfl⟩

end TauCeti

universe u

namespace LinearEquiv

open CategoryTheory TauCeti
open scoped TensorProduct

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (k : Type u) [CommRing k]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The base change to `k` of the identification of orientation lines `k ⊗ o(F) ≃ k ⊗ o(F)` along
the identity of `F` is the identity morphism of `ModuleCat k`. -/
theorem ofHom_baseChange_orientationModuleEquiv_refl :
    ModuleCat.ofHom ((LinearEquiv.refl ℝ F).orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap =
      𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) := by
  simp

/-- The inverse of the base change to `k` of the identification of orientation lines
`k ⊗ o(F) ≃ k ⊗ o(F)` along the identity of `F` is the identity morphism of `ModuleCat k`. -/
theorem ofHom_baseChange_orientationModuleEquiv_refl_symm :
    ModuleCat.ofHom
      ((LinearEquiv.refl ℝ F).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap =
      𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) := by
  simp

/-- The twist of a sheaf by the identification of orientation lines `k ⊗ o(F) ≃ k ⊗ o(F)` along
the identity of `F` is the identity. -/
theorem sheafCompose_map_pre_ofHom_baseChange_orientationModuleEquiv_refl_app (X : Sheaf J _) :
    (sheafCompose_map J (MonoidalClosed.pre (ModuleCat.ofHom
      ((LinearEquiv.refl ℝ F).orientationModuleEquiv.baseChange ℤ k _ _).toLinearMap))).app X =
      𝟙 _ := by
  simp

/-- The twist of a sheaf by the inverse of the identification of orientation lines
`k ⊗ o(F) ≃ k ⊗ o(F)` along the identity of `F` is the identity. -/
theorem sheafCompose_map_pre_ofHom_baseChange_orientationModuleEquiv_refl_symm_app
    (X : Sheaf J _) :
    (sheafCompose_map J (MonoidalClosed.pre (ModuleCat.ofHom
      ((LinearEquiv.refl ℝ F).orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap))).app X =
      𝟙 _ := by
  simp

end LinearEquiv

end
