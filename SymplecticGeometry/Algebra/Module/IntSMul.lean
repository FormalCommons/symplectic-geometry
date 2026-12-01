/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Integer actions given by a `ℤ`-module structure

An additive commutative group `M` with an instance `[Module ℤ M]` carries two actions of `ℤ`:
that of the module structure, and the `zsmul` of the group. They are equal (Mathlib's
`int_smul_eq_zsmul`), but in general not by unfolding instances, as for an object of
`ModuleCat ℤ`, whose module structure is a field of the bundled object. Mathlib's API mostly
assumes that a `ℤ`-module structure is the `zsmul` one. Instance search for `SMulCommClass ℤ ℤ M`
then finds the `zsmul` action first and fails, and lemmas stated for one action do not apply to
terms written with the other. This keeps the generic lemmas about bilinear maps from applying to
`ℤ`-bilinear maps into such a module, such as Tau Ceti's cup product `TopCat.singularCup ℤ`.

This file adds the two declarations that bridge the gap:

* `Module.int_smulCommClass_self`: `SMulCommClass ℤ ℤ M` for the action of any `ℤ`-module
  structure on `M`, so that `LinearMap.flip`, `LinearMap.map_neg₂` and `LinearMap.map_smul₂`
  apply to `ℤ`-bilinear maps into `M`;
* `LinearMap.zsmul_apply`: `(m • f) x = m • f x` for the `zsmul` of semilinear maps into an
  additive group with a `ℤ`-module structure, where both sides are `zsmul`. Mathlib's
  `LinearMap.smul_apply` does not apply there, since its action on the target is the module
  structure. As a `simp` lemma, together with `map_zsmul`, it takes an integer out of the left
  factor of a bilinear map: `f (m • a) b = m • f a b`.
-/

public section

/-- Any `ℤ`-module structure on `M` gives an action that commutes with itself. Mathlib's
instances give this for the `zsmul` action of an additive group, which need not be the action
of the module structure as instances unfold, as for an object of `ModuleCat ℤ`. -/
instance Module.int_smulCommClass_self {M : Type*} [AddCommMonoid M] [Module ℤ M] :
    SMulCommClass ℤ ℤ M :=
  smulCommClass_self ℤ M

namespace LinearMap

/-- The integer multiple `m • f` of a semilinear map `f` into an additive group `N` with a
`ℤ`-module structure, taken in the additive group of semilinear maps, is computed pointwise by
the integer multiple in the additive group of `N`. -/
@[simp]
theorem zsmul_apply {R : Type*} [Semiring R] {σ : R →+* ℤ} {M : Type*} [AddCommMonoid M]
    [Module R M] {N : Type*} [AddCommGroup N] [Module ℤ N] (m : ℤ) (f : M →ₛₗ[σ] N) (x : M) :
    (m • f) x = m • f x :=
  rfl

end LinearMap

end
