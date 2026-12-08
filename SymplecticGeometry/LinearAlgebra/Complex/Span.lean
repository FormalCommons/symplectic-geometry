/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The complex span of a real subspace

For a real subspace `T` of a complex module, the complex span of `T`, as a real subspace, is
`T ⊔ i • T`, with `i • T` the image of `T` under multiplication by `Complex.I`.

## Main results

* `Submodule.coe_map_lsmul_I`: the image of `T` under multiplication by `i` is `i • T` as a set.
* `Submodule.restrictScalars_span_complex`: `(span ℂ T).restrictScalars ℝ = T ⊔ i • T`.
* `Submodule.span_I_smul_union_eq_map_sup_restrictScalars`: for a complex subspace `C`, the real
  span of `i • T ∪ C` is `i • T ⊔ C`.
-/

public section

open scoped Pointwise

namespace Submodule

/-- The image of a real subspace `T` of a complex module under multiplication by `i` is, as a
set, `i • T`. -/
theorem coe_map_lsmul_I {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (T : Submodule ℝ V) :
    (T.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) : Set V) =
      Complex.I • (T : Set V) :=
  rfl

/-- The complex span of a real subspace `T` of a complex module is, as a real subspace, the sum
of `T` and its image under multiplication by `i`. -/
theorem restrictScalars_span_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (T : Submodule ℝ V) :
    (span ℂ (T : Set V)).restrictScalars ℝ =
      T ⊔ T.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) := by
  rw [← span_smul_of_span_eq_top Complex.basisOneI.span_eq, Complex.coe_basisOneI,
    Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_smul,
    Set.singleton_smul, Set.singleton_smul, one_smul, span_union, span_eq, ← span_eq (T.map _),
    coe_map_lsmul_I]

/-- For a real subspace `T` and a complex subspace `C` of a complex module, the real span of
`i • T ∪ C` is the sum of the image of `T` under multiplication by `i` and of `C`, as a real
subspace. -/
theorem span_I_smul_union_eq_map_sup_restrictScalars {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] (T : Submodule ℝ V) (C : Submodule ℂ V) :
    span ℝ (Complex.I • (T : Set V) ∪ (C : Set V)) =
      T.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) ⊔ C.restrictScalars ℝ := by
  rw [span_union, ← coe_restrictScalars ℝ C, span_eq, ← span_eq (T.map _), coe_map_lsmul_I]

end Submodule

end
