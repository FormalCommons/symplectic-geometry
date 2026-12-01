/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The two `ℤ`-actions on an object of `ModuleCat ℤ`

An object `M` of `ModuleCat ℤ` carries two actions of `ℤ`: the module structure
`ModuleCat.isModule M`, and the `zsmul` of its additive group `ModuleCat.isAddCommGroup M`. They
are equal (Mathlib's `int_smul_eq_zsmul`), but not by unfolding instances, whereas Mathlib's API
assumes that a `ℤ`-module structure on an additive group is its `zsmul`. Instance search for
`SMulCommClass ℤ ℤ M` or `MulAction ℤ M` finds the `zsmul` action first, and lemmas stated for
one action do not apply to terms written with the other. With `k = ℤ`, this keeps the generic
lemmas about bilinear maps from applying to `k`-bilinear maps between such objects, such as
Tau Ceti's cup product `TopCat.singularCup ℤ`.

This file adds the two declarations that bridge the gap:

* `Module.int_smulCommClass_self`: `SMulCommClass ℤ ℤ M` for the action of any `ℤ`-module
  structure on `M`, so that `LinearMap.flip`, `LinearMap.map_neg₂` and `LinearMap.map_smul₂`
  apply to `ℤ`-bilinear maps into an object of `ModuleCat ℤ`;
* `ModuleCat.linearMap_zsmul_apply`: `(m • f) x = m • f x` for the `zsmul` of linear maps into
  an object of `ModuleCat ℤ`. Mathlib's `LinearMap.smul_apply` does not apply there, since its
  action on the target is the module structure. As a `simp` lemma, together with `map_zsmul`, it
  takes an integer out of the left factor of such a bilinear map: `f (m • a) b = m • f a b`.
-/

public section

/-- Any `ℤ`-module structure on `M` gives an action that commutes with itself. Mathlib's
instances give this for the `zsmul` action of an additive group, which need not be the action
of the module structure as instances unfold, as for an object of `ModuleCat ℤ`. -/
instance Module.int_smulCommClass_self {M : Type*} [AddCommMonoid M] [Module ℤ M] :
    SMulCommClass ℤ ℤ M :=
  smulCommClass_self ℤ M

namespace ModuleCat

/-- The integer multiple `m • f` of a semilinear map `f` into an object `N` of `ModuleCat ℤ`,
taken in the additive group of semilinear maps, is computed pointwise by the integer multiple in
the additive group of `N`. -/
@[simp]
theorem linearMap_zsmul_apply {R : Type*} [Semiring R] {σ : R →+* ℤ} {M : Type*}
    [AddCommMonoid M] [Module R M] {N : ModuleCat ℤ} (m : ℤ) (f : M →ₛₗ[σ] N) (x : M) :
    (m • f) x = m • f x :=
  rfl

end ModuleCat

end
