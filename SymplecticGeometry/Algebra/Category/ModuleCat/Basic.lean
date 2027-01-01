/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Linear equivalences give isomorphisms of `ModuleCat`

Mathlib's `LinearEquiv.toModuleIso` turns a linear equivalence `e : X ≃ₗ[R] Y` into an
isomorphism `ModuleCat.of R X ≅ ModuleCat.of R Y` whose forward morphism is
`ModuleCat.ofHom e.toLinearMap`. This file makes instance search see that this morphism is an
isomorphism, so that `IsIso` goals about morphisms built from it need no hand-written proof.

## Main declarations

* `LinearEquiv.isIso_ofHom_toLinearMap`: `ModuleCat.ofHom e.toLinearMap` is an isomorphism for a
  linear equivalence `e`.
-/

public section

open CategoryTheory

universe v u

namespace LinearEquiv

variable {R : Type u} [Ring R] {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y]

/-- For a linear equivalence `e : X ≃ₗ[R] Y`, the morphism `ModuleCat.ofHom e.toLinearMap` of
`ModuleCat R` is an isomorphism. -/
instance isIso_ofHom_toLinearMap (e : X ≃ₗ[R] Y) : IsIso (ModuleCat.ofHom e.toLinearMap) :=
  e.toModuleIso.isIso_hom

end LinearEquiv
