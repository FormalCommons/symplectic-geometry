/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Ihom
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The internal Hom from a finite projective module as a twist by its dual, on the right

For a finite projective module `L` over a commutative ring `R`, Tau Ceti's
`ModuleCat.dualTensorIhomNatIso` identifies `L^∨ ⊗ -` with the internal hom `Hom(L, -)`. This
file puts the dual on the right: composed with the braiding `N ⊗ L^∨ ≅ L^∨ ⊗ N`, it gives the
natural isomorphism `tensorRight L^∨ ≅ ihom L`, which maps `m ⊗ λ` to `v ↦ λ v • m`.

## Main definitions

* `ModuleCat.tensorDualIhomNatIso L`: the natural isomorphism `- ⊗ L^∨ ≅ Hom(L, -)`.

## Main statements

* `ModuleCat.tensorDualIhomNatIso_hom_app`: its component at `N` is the braiding followed by Tau
  Ceti's `ModuleCat.dualTensorIhomIso L N`.
* `ModuleCat.tensorDualIhomNatIso_hom_app_tmul`: it maps `m ⊗ λ` to `v ↦ λ v • m`.
* `ModuleCat.tensorDualIhomNatIso_naturality_left`: it is natural in `L`, as Tau Ceti's
  `ModuleCat.dualTensorIhomIso_naturality_left` is.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] (L : ModuleCat.{u} R) [Module.Finite R L]
  [Module.Projective R L]

/-- For a finite projective module `L`, the natural isomorphism `N ⊗ L^∨ ≅ Hom(L, N)` of functors
of `N`: the braiding `N ⊗ L^∨ ≅ L^∨ ⊗ N` followed by the contraction of Tau Ceti's
`ModuleCat.dualTensorIhomNatIso`. It maps `m ⊗ λ` to `v ↦ λ v • m`
(`tensorDualIhomNatIso_hom_app_tmul`). -/
def tensorDualIhomNatIso : tensorRight (of R (Module.Dual R L)) ≅ ihom L :=
  (BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫ dualTensorIhomNatIso L

theorem tensorDualIhomNatIso_def :
    tensorDualIhomNatIso L =
      (BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫ dualTensorIhomNatIso L :=
  (rfl)

@[simp]
theorem tensorDualIhomNatIso_hom_app (N : ModuleCat.{u} R) :
    (tensorDualIhomNatIso L).hom.app N = (β_ N _).hom ≫ (dualTensorIhomIso L N).hom := by
  simp [tensorDualIhomNatIso_def, BraidedCategory.tensorLeftIsoTensorRight,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]

@[simp]
theorem tensorDualIhomNatIso_inv_app (N : ModuleCat.{u} R) :
    (tensorDualIhomNatIso L).inv.app N = (dualTensorIhomIso L N).inv ≫ (β_ _ N).hom := by
  simp [tensorDualIhomNatIso_def, BraidedCategory.tensorLeftIsoTensorRight]

/-- The isomorphism `tensorDualIhomNatIso L` maps `m ⊗ f` to the homomorphism `v ↦ f v • m`. -/
theorem tensorDualIhomNatIso_hom_app_tmul (N : ModuleCat.{u} R) (m : N)
    (f : Module.Dual R L) (v : L) :
    (((tensorDualIhomNatIso L).hom.app N).hom (m ⊗ₜ f)).hom v = f v • m := by
  rw [tensorDualIhomNatIso_hom_app, hom_comp, LinearMap.comp_apply,
    MonoidalCategory.braiding_hom_apply, dualTensorIhomIso_hom_tmul]

/-- The isomorphism `tensorDualIhomNatIso L` is natural in the finite projective module `L`: for
`φ : L ⟶ M'`, whiskering by the dual map of `φ` and then contracting with `L` agrees with
contracting with `M'` and then precomposing with `φ`. This is Tau Ceti's
`ModuleCat.dualTensorIhomIso_naturality_left` with the dual on the right. -/
theorem tensorDualIhomNatIso_naturality_left (M' : ModuleCat.{u} R) [Module.Finite R M']
    [Module.Projective R M'] (φ : L ⟶ M') (N : ModuleCat.{u} R) :
    N ◁ ofHom φ.hom.dualMap ≫ (tensorDualIhomNatIso L).hom.app N =
      (tensorDualIhomNatIso M').hom.app N ≫ (pre φ).app N := by
  rw [tensorDualIhomNatIso_hom_app, BraidedCategory.braiding_naturality_right_assoc,
    tensorDualIhomNatIso_hom_app, Category.assoc, dualTensorIhomIso_naturality_left]

end ModuleCat

end
