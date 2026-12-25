/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic

/-!
# The orientation line over a commutative ring is the monoidal unit

For a finite-dimensional real normed space `V` and a commutative ring `k`, the scalar extension
`k ⊗ o_V` of the integral orientation module of `V` is free of rank one over `k`, with basis the
scalar extension of Tau Ceti's `TauCeti.orientationModuleBasis`, the generator selected by the
identity chart of `V`. This file records the resulting isomorphism with the monoidal unit `k` of
`ModuleCat k`. Unlike Tau Ceti's `Orientation.baseChangeOrientationModuleEquiv`, it needs no
chosen orientation of `V`; it is built as Tau Ceti's `TauCeti.dualOrientationModuleEquiv` is
for the dual line.

## Main declarations

* `TauCeti.baseChangeOrientationModuleIsoUnit`: the isomorphism `k ⊗ o_V ≅ 𝟙_ (ModuleCat k)`.
* `TauCeti.baseChangeOrientationModuleIsoUnit_hom_apply_tmul`: it sends the generator `1 ⊗ g`
  to `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w

namespace TauCeti

variable (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (k : Type w) [CommRing k]

/-- **The orientation line is the monoidal unit.** Over a commutative ring `k`, the scalar
extension `k ⊗ o_V` of the orientation module of `V`, with `V` real, normed and of finite
dimension, is isomorphic to the unit `k` of `ModuleCat k`, by the coordinate in the basis `1 ⊗ g`,
for the generator `g` selected by the identity chart (`TauCeti.orientationModuleBasis`).
-/
def baseChangeOrientationModuleIsoUnit :
    ModuleCat.of k (k ⊗[ℤ] orientationModule V) ≅ 𝟙_ (ModuleCat.{w} k) :=
  (((orientationModuleBasis V).baseChange k).equivFun.trans
    (LinearEquiv.funUnique Unit k k)).toModuleIso

/-- The isomorphism `TauCeti.baseChangeOrientationModuleIsoUnit` sends `c ⊗ g` to `c`, for the
generator `g` of the orientation module selected by the identity chart. -/
@[simp]
theorem baseChangeOrientationModuleIsoUnit_hom_apply_tmul (c : k) :
    (baseChangeOrientationModuleIsoUnit V k).hom (c ⊗ₜ orientationModuleBasis V ()) = c := by
  simp [baseChangeOrientationModuleIsoUnit]

end TauCeti

end
