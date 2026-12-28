/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.Normed.Operator.LowerBound
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import TauCeti.LinearAlgebra.Complex.Module
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Complex-linear and complex-antilinear parts of an operator: bounds, scalars, smoothness

For a continuous real-linear operator `Ψ` between complex normed spaces, whose real structures may
be given separately from the complex ones as long as they are compatible with them, Tau Ceti's
`ContinuousLinearMap.complexLinearPart` and `ContinuousLinearMap.complexAntilinearPart` both have
operator norm at most `‖Ψ‖` (`ContinuousLinearMap.opNorm_complexLinearPart_le`,
`ContinuousLinearMap.opNorm_complexAntilinearPart_le`, which Tau Ceti has only when the real
structures come from the complex ones), with pointwise forms. Seen as a real-linear operator by Tau
Ceti's `ContinuousLinearMap.complexAntilinearPartL`, the complex-antilinear part keeps its
operator norm (`ContinuousLinearMap.norm_complexAntilinearPartL_apply`), so
`complexAntilinearPartL` itself has operator norm at most `1`
(`ContinuousLinearMap.norm_complexAntilinearPartL_le`). The bound on the complex-antilinear part also makes it a continuous real-linear map into the
complex-antilinear operators, `ContinuousLinearMap.complexAntilinearPartCLM`, again of operator
norm at most `1` (`ContinuousLinearMap.norm_complexAntilinearPartCLM_le`); the same holds for
Tau Ceti's `ContinuousLinearMap.complexLinearPartL`, the complex-linear part as a continuous map
into the complex-linear operators (`ContinuousLinearMap.norm_complexLinearPartL_le`).

For complex normed spaces with the real structure they restrict to, a continuous
complex-antilinear operator is also a continuous real-linear one, by Mathlib's
`AddMonoidHom.toRealLinearMap`, with the same operator norm. This gives a real-linear isometry
`ContinuousLinearMap.restrictScalarsₛₗLI` from the complex-antilinear operators into the
real-linear ones. Tau Ceti's
`ContinuousLinearMap.complexAntilinearPartL` is `ContinuousLinearMap.complexAntilinearPartCLM`
followed by this isometry
(`ContinuousLinearMap.restrictScalarsₛₗLI_comp_complexAntilinearPartCLM`), and a
complex-antilinear operator is its own complex-antilinear part
(`ContinuousLinearMap.complexAntilinearPart_restrictScalarsₛₗLI`).

Each value of either part is half the sum of two vectors of norm at most `‖Ψ‖ * ‖v‖`, so the
pointwise bounds follow from Tau Ceti's `TauCeti.norm_two_inv_smul_add_le`.

For continuous real-linear endomorphisms `J` and `J'` of real normed spaces, with no complex
structure and no finite dimension, `TauCeti.complexLinearPartContinuousLinearMap J J'` and
`TauCeti.complexAntilinearPartContinuousLinearMap J J'` are Tau Ceti's algebraic parts
`TauCeti.complexLinearPart J J'` and `TauCeti.complexAntilinearPart J J'`, as continuous
real-linear operators `F ↦ ½ (F ∓ J' ∘L F ∘L J)` on the continuous real-linear maps. They add up
to the identity
(`TauCeti.complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap`), so
an operator whose complex-linear part is bounded below by `c` and whose complex-antilinear part
has operator norm at most `b` is bounded below by `c - b`
(`TauCeti.sub_mul_norm_le_norm_apply_of_complexLinearPartContinuousLinearMap`). This is the case
of the general fact that adding an operator of norm at most `b` to one bounded below by `c` gives
one bounded below by `c - b` (`ContinuousLinearMap.sub_mul_norm_le_norm_add_apply`, in
`SymplecticGeometry/Analysis/Normed/Operator/LowerBound.lean`).
When `J` and `J'` do not increase norms, neither part increases operator norms
(`TauCeti.norm_complexLinearPartContinuousLinearMap_le`,
`TauCeti.norm_complexAntilinearPartContinuousLinearMap_le`).
When `J ∘L J = -1` and `J' ∘L J' = -1`, their values are complex linear and complex antilinear
for `J` and `J'` (`TauCeti.isComplexLinear_complexLinearPartContinuousLinearMap`,
`TauCeti.isComplexAntilinear_complexAntilinearPartContinuousLinearMap`, from Tau Ceti's
`TauCeti.isComplexLinear_complexLinearPart` and
`TauCeti.isComplexAntilinear_complexAntilinearPart`),
and each vanishes on the maps of the other kind
(`TauCeti.IsComplexLinear.complexAntilinearPartContinuousLinearMap_eq_zero`,
`TauCeti.IsComplexAntilinear.complexLinearPartContinuousLinearMap_eq_zero`), so a map of the
first kind is its own complex-linear part
(`TauCeti.IsComplexLinear.complexLinearPartContinuousLinearMap_eq`). More generally, if `F` is
complex linear for `J` and some `J₁` with `J₁ ∘L J₁ = -1`, its complex-linear part for `J` and
another `J₂` is `(1 + ½ (J₁ - J₂) J₁) F`
(`TauCeti.IsComplexLinear.complexLinearPartContinuousLinearMap_eq_comp`); so on a complete `W`
it is invertible when `F` is and `‖(J₁ - J₂) ∘L J₁‖ < 2`, by Mathlib's Neumann series
`isUnit_one_sub_of_norm_lt_one`
(`TauCeti.IsComplexLinear.isInvertible_complexLinearPartContinuousLinearMap`). Both parts commute
with composition, on either side, with a map that is complex linear for the structures there
(`TauCeti.IsComplexLinear.complexLinearPartContinuousLinearMap_comp`,
`TauCeti.IsComplexLinear.complexAntilinearPartContinuousLinearMap_comp` and their `_comp_right`
companions, from `TauCeti.IsComplexLinear.complexLinearPart_comp` and its companions in
`SymplecticGeometry.LinearAlgebra.Complex.LinearPart`); so an invertible `D` carries the
complex-linear part for `J` and `D⁻¹ ∘ J'' ∘ D` to that for `J` and `J''`
(`TauCeti.comp_complexLinearPartContinuousLinearMap_inverse_comp_comp`). The complex-linear part
of `F` is `½ (F - J' ∘ F ∘ J)`
(`TauCeti.complexLinearPartContinuousLinearMap_apply_eq_smul_sub`).
When `J'` is
multiplication by `i` on a complex normed space `W`, the same holds with the almost complex
structure `TauCeti.AlmostComplexStructure.ofComplexModule W` in place of `J'`
(`TauCeti.isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap`,
`TauCeti.isComplexAntilinear_ofComplexModule_complexAntilinearPartContinuousLinearMap`);
as real-linear maps, the two parts for `Complex.smulIEquiv W` are Tau Ceti's algebraic parts for
`TauCeti.AlmostComplexStructure.ofComplexModule W`
(`TauCeti.toLinearMap_complexLinearPartContinuousLinearMap_smulIEquiv_apply`,
`TauCeti.toLinearMap_complexAntilinearPartContinuousLinearMap_smulIEquiv_apply`), and each
vanishes on the maps of the other kind for that structure
(`TauCeti.IsComplexLinear.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq_zero`,
`TauCeti.IsComplexAntilinear.complexLinearPartContinuousLinearMap_smulIEquiv_eq_zero`), so a
complex-linear map for that structure is its own complex-linear part
(`TauCeti.IsComplexLinear.complexLinearPartContinuousLinearMap_smulIEquiv_eq`).
When `J` squares to `-1`, the complex-linear part `A` of an operator for `J` and `i` then
satisfies `A ∘L J = i • A`
(`TauCeti.complexLinearPartContinuousLinearMap_smulIEquiv_comp_eq_I_smul`).
With this `J'`, both parts have closed formulas: `½ (F - i • F ∘L J)` for the linear one and
`½ (F + i • F ∘L J)` for the antilinear one
(`TauCeti.complexLinearPartContinuousLinearMap_smulIEquiv_eq`,
`TauCeti.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq`); taking the linear part of a
real-bilinear map in each argument in turn gives
`¼ (H x y - i H (J x) y - i H x (J y) - H (J x) (J y))`
(`TauCeti.complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply`), which is symmetric
when `H` is (`TauCeti.complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply_comm`).
Both parts commute
with complex scalars (`TauCeti.complexLinearPartContinuousLinearMap_smulIEquiv_complex_smul`,
`TauCeti.complexAntilinearPartContinuousLinearMap_smulIEquiv_complex_smul`).
For multiplication by `i` on complex normed spaces,
`TauCeti.complexAntilinearPartContinuousLinearMap` is Tau Ceti's
`ContinuousLinearMap.complexAntilinearPartL`
(`ContinuousLinearMap.complexAntilinearPartL_eq_complexAntilinearPartContinuousLinearMap`).
When both endomorphisms vary continuously, at a point, within a set at a point, or everywhere,
so do the two part operators themselves
(`ContinuousAt.complexAntilinearPartContinuousLinearMap`,
`ContinuousAt.complexLinearPartContinuousLinearMap` and their `ContinuousWithinAt` and
`Continuous` forms), since they are built from `J` and `J'` by compositions.
For fields of endomorphisms and of operators that are `C^n` at a point, the
fields of their complex-antilinear and complex-linear parts are `C^n` there
(`ContDiffAt.complexAntilinearPartContinuousLinearMap`,
`ContDiffAt.complexLinearPartContinuousLinearMap`), and where the two fields are differentiable,
the derivative of the field of complex-linear parts at `x` sends `a` to the complex-linear part
of the derivative of the operators in the direction `a`, minus half of `J'` composed with the
operator and with the derivative of the endomorphisms in that direction
(`HasFDerivAt.complexLinearPartContinuousLinearMap`). Changing the endomorphism of the source
from `J₂` to `J₁` moves the value at `v` of Tau Ceti's `TauCeti.complexLinearPart` of a continuous
operator `F` by at most `½ ‖F‖ ‖J₁ - J₂‖ ‖v‖`, when the endomorphism of the target does not increase
norms (`TauCeti.norm_complexLinearPart_apply_sub_complexLinearPart_apply_le`), and so moves
`TauCeti.complexLinearPartContinuousLinearMap J₂ J' F` by at most `½ ‖F‖ ‖J₁ - J₂‖` in operator
norm (`TauCeti.norm_complexLinearPartContinuousLinearMap_sub_le`).

For topological complex modules whose real structure is compatible with the complex one, the
setting of Tau Ceti's versions for real scalars, both parts commute with complex scalars
(`ContinuousLinearMap.complexLinearPart_complex_smul`,
`ContinuousLinearMap.complexAntilinearPart_complex_smul`). In the normed compatible setting of
the first paragraph, their values at a fixed vector are as smooth as the operator
(`ContDiffOn.complexLinearPart_apply`, `ContDiffOn.complexAntilinearPart_apply`).

The last section is about forms with values in a complex line `L` whose norm comes from a real
inner product, such as a fibre of a Hermitian line bundle. If every value of a real-linear map `η`
is orthogonal to a nonzero `u`, its complex-linear and complex-antilinear parts have values of
equal norms, by `SymplecticGeometry.norm_add_I_smul_eq_norm_sub_I_smul`: for Tau Ceti's
algebraic parts `TauCeti.complexLinearPart` and `TauCeti.complexAntilinearPart`, for any
endomorphism `J` of the source
(`TauCeti.norm_complexLinearPart_apply_eq_norm_complexAntilinearPart_apply`), and for the
continuous parts of an operator on a complex normed space, with equal operator norms
(`ContinuousLinearMap.norm_complexLinearPart_eq_norm_complexAntilinearPart`). This is the
pointwise step of the bound on `|s|` at the critical points of `log |s|²` in [Donaldson1996].

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
-/

public section

namespace ContinuousLinearMap

section Module

variable {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [ContinuousConstSMul ℝ F] [ContinuousConstSMul ℂ F]

/-- The complex-linear part commutes with complex scalar multiplication. -/
@[simp]
theorem complexLinearPart_complex_smul (c : ℂ) (Ψ : E →L[ℝ] F) :
    (c • Ψ).complexLinearPart = c • Ψ.complexLinearPart := by
  ext v
  simp only [complexLinearPart_apply, smul_apply]
  rw [smul_comm Complex.I c]
  module

/-- The complex-antilinear part commutes with complex scalar multiplication. -/
@[simp]
theorem complexAntilinearPart_complex_smul (c : ℂ) (Ψ : E →L[ℝ] F) :
    (c • Ψ).complexAntilinearPart = c • Ψ.complexAntilinearPart := by
  ext v
  simp only [complexAntilinearPart_apply, smul_apply]
  rw [smul_comm Complex.I c]
  module

end Module

section CompatibleReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- The value of the complex-linear part of a real-linear operator `Ψ` at `v` has norm at most
`‖Ψ‖ * ‖v‖`. -/
theorem norm_complexLinearPart_apply_le (Ψ : E →L[ℝ] F) (v : E) :
    ‖Ψ.complexLinearPart v‖ ≤ ‖Ψ‖ * ‖v‖ := by
  rw [complexLinearPart_apply, sub_eq_add_neg]
  exact TauCeti.norm_two_inv_smul_add_le (Ψ.le_opNorm v)
    (by simpa [norm_smul] using Ψ.le_opNorm (Complex.I • v))

/-- The value of the complex-antilinear part of a real-linear operator `Ψ` at `v` has norm at
most `‖Ψ‖ * ‖v‖`. -/
theorem norm_complexAntilinearPart_apply_le (Ψ : E →L[ℝ] F) (v : E) :
    ‖Ψ.complexAntilinearPart v‖ ≤ ‖Ψ‖ * ‖v‖ := by
  rw [complexAntilinearPart_apply]
  exact TauCeti.norm_two_inv_smul_add_le (Ψ.le_opNorm v)
    (by simpa [norm_smul] using Ψ.le_opNorm (Complex.I • v))

/-- The complex-linear part of a real-linear operator has norm at most that of the operator. Unlike
Tau Ceti's `ContinuousLinearMap.norm_complexLinearPart_le`, the real structures of `E` and `F`
may be given separately from their complex ones. -/
theorem opNorm_complexLinearPart_le (Ψ : E →L[ℝ] F) :
    ‖Ψ.complexLinearPart‖ ≤ ‖Ψ‖ :=
  opNorm_le_bound _ (norm_nonneg Ψ) Ψ.norm_complexLinearPart_apply_le

/-- The complex-antilinear part of a real-linear operator has norm at most that of the operator.
Unlike Tau Ceti's `ContinuousLinearMap.norm_complexAntilinearPart_le`, the real structures of `E`
and `F` may be given separately from their complex ones. -/
theorem opNorm_complexAntilinearPart_le (Ψ : E →L[ℝ] F) :
    ‖Ψ.complexAntilinearPart‖ ≤ ‖Ψ‖ :=
  opNorm_le_bound _ (norm_nonneg Ψ) Ψ.norm_complexAntilinearPart_apply_le

/-- Tau Ceti's `ContinuousLinearMap.complexAntilinearPartL`, which sees the complex-antilinear part
of an operator as a real-linear operator, preserves its operator norm. -/
theorem norm_complexAntilinearPartL_apply (Ψ : E →L[ℝ] F) :
    ‖complexAntilinearPartL Ψ‖ = ‖Ψ.complexAntilinearPart‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  · rw [complexAntilinearPartL_apply_apply, ← complexAntilinearPart_apply]
    exact le_opNorm _ v
  · rw [complexAntilinearPart_apply, ← complexAntilinearPartL_apply_apply]
    exact le_opNorm _ v

/-- Tau Ceti's `ContinuousLinearMap.complexAntilinearPartL` has operator norm at most `1`. -/
theorem norm_complexAntilinearPartL_le :
    ‖(complexAntilinearPartL : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun Ψ ↦ by
    rw [one_mul, norm_complexAntilinearPartL_apply]
    exact opNorm_complexAntilinearPart_le Ψ

/-- The complex-antilinear part, as a continuous real-linear map from the real-linear operators
to the complex-antilinear ones. Tau Ceti's `ContinuousLinearMap.complexAntilinearPartL` is the
same map, with values seen as real-linear operators. -/
noncomputable def complexAntilinearPartCLM : (E →L[ℝ] F) →L[ℝ] E →L⋆[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := complexAntilinearPart
      map_add' := complexAntilinearPart_add
      map_smul' := complexAntilinearPart_smul }
    1 fun Ψ ↦ by simpa using opNorm_complexAntilinearPart_le Ψ

@[simp]
theorem complexAntilinearPartCLM_apply (Ψ : E →L[ℝ] F) :
    complexAntilinearPartCLM Ψ = Ψ.complexAntilinearPart :=
  (rfl)

/-- The complex-antilinear part, as a continuous real-linear map into the complex-antilinear
operators, has operator norm at most `1`. -/
theorem norm_complexAntilinearPartCLM_le :
    ‖(complexAntilinearPartCLM : (E →L[ℝ] F) →L[ℝ] E →L⋆[ℂ] F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Tau Ceti's `ContinuousLinearMap.complexLinearPartL`, the complex-linear part as a continuous
real-linear map into the complex-linear operators, has operator norm at most `1`. -/
theorem norm_complexLinearPartL_le :
    ‖(complexLinearPartL : (E →L[ℝ] F) →L[ℝ] E →L[ℂ] F)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun Ψ ↦ by
    simpa using opNorm_complexLinearPart_le Ψ

end CompatibleReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The inclusion of the continuous complex-antilinear operators into the continuous real-linear
ones, as a real-linear isometry: a complex-antilinear operator, being additive and continuous, is
real-linear (`AddMonoidHom.toRealLinearMap`), with the same operator norm. -/
noncomputable def restrictScalarsₛₗLI : (E →L⋆[ℂ] F) →ₗᵢ[ℝ] E →L[ℝ] F where
  toFun f := (f : E →+ F).toRealLinearMap f.continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem coe_restrictScalarsₛₗLI (f : E →L⋆[ℂ] F) : ⇑(restrictScalarsₛₗLI f) = f :=
  (rfl)

theorem restrictScalarsₛₗLI_apply (f : E →L⋆[ℂ] F) (v : E) : restrictScalarsₛₗLI f v = f v :=
  (rfl)

/-- Tau Ceti's `ContinuousLinearMap.complexAntilinearPartL` is
`ContinuousLinearMap.complexAntilinearPartCLM` followed by the inclusion of the
complex-antilinear operators into the real-linear ones. -/
theorem restrictScalarsₛₗLI_comp_complexAntilinearPartCLM :
    (restrictScalarsₛₗLI.toContinuousLinearMap.comp complexAntilinearPartCLM :
      (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) = complexAntilinearPartL := by
  ext Ψ v
  simp

/-- A complex-antilinear operator is its own complex-antilinear part. -/
@[simp]
theorem complexAntilinearPart_restrictScalarsₛₗLI (f : E →L⋆[ℂ] F) :
    (restrictScalarsₛₗLI f).complexAntilinearPart = f := by
  ext v
  simp only [complexAntilinearPart_apply, coe_restrictScalarsₛₗLI, map_smulₛₗ, Complex.conj_I,
    neg_smul, smul_neg, Complex.I_smul_I_smul, neg_neg]
  module

end ContinuousLinearMap

variable {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {f : G → E →L[ℝ] F} {s : Set G} {n : WithTop ℕ∞}

/-- If a family of real-linear operators is `C^n` on `s`, so is the value of its complex-linear
part at any vector. -/
theorem ContDiffOn.complexLinearPart_apply (hf : ContDiffOn ℝ n f s) (v : E) :
    ContDiffOn ℝ n (fun x ↦ (f x).complexLinearPart v) s := by
  simp only [ContinuousLinearMap.complexLinearPart_apply]
  exact ((hf.clm_apply contDiffOn_const).sub
    ((hf.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul _

/-- If a family of real-linear operators is `C^n` on `s`, so is the value of its
complex-antilinear part at any vector. -/
theorem ContDiffOn.complexAntilinearPart_apply (hf : ContDiffOn ℝ n f s) (v : E) :
    ContDiffOn ℝ n (fun x ↦ (f x).complexAntilinearPart v) s := by
  simp only [ContinuousLinearMap.complexAntilinearPart_apply]
  exact ((hf.clm_apply contDiffOn_const).add
    ((hf.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul _

/-! ### The algebraic complex-linear and complex-antilinear parts as continuous operators -/

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Tau Ceti's complex-antilinear part `F ↦ ½ (F + J' ∘ F ∘ J)`, for continuous real-linear
endomorphisms `J` of `V` and `J'` of `W`, as a continuous real-linear operator on the continuous
real-linear maps `V →L[ℝ] W` between real normed spaces. Unlike
`ContinuousLinearMap.complexAntilinearPartL`, it needs no complex structure on `V` or `W`. -/
noncomputable def complexAntilinearPartContinuousLinearMap (J : V →L[ℝ] V) (J' : W →L[ℝ] W) :
    (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W :=
  (2⁻¹ : ℝ) • (1 + (ContinuousLinearMap.compL ℝ V W W J').comp
    ((ContinuousLinearMap.compL ℝ V V W).flip J))

theorem complexAntilinearPartContinuousLinearMap_def (J : V →L[ℝ] V) (J' : W →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J J' = (2⁻¹ : ℝ) • (1 +
      (ContinuousLinearMap.compL ℝ V W W J').comp ((ContinuousLinearMap.compL ℝ V V W).flip J)) :=
  (rfl)

/-- `TauCeti.complexAntilinearPartContinuousLinearMap J J'` sends `F` and `v` to the value at `v`
of `TauCeti.complexAntilinearPart J J' F`. -/
@[simp]
theorem complexAntilinearPartContinuousLinearMap_apply_apply (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (F : V →L[ℝ] W) (v : V) :
    complexAntilinearPartContinuousLinearMap J J' F v =
      complexAntilinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) v := by
  simp [complexAntilinearPartContinuousLinearMap_def, complexAntilinearPart_apply]

/-- As a real-linear map, `TauCeti.complexAntilinearPartContinuousLinearMap J J' F` is
`TauCeti.complexAntilinearPart J J' F`. -/
theorem toLinearMap_complexAntilinearPartContinuousLinearMap_apply (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (F : V →L[ℝ] W) :
    (complexAntilinearPartContinuousLinearMap J J' F : V →ₗ[ℝ] W) =
      complexAntilinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) := by
  ext v
  simp

/-- On a finite-dimensional `V`, `TauCeti.complexAntilinearPartContinuousLinearMap J J'` sends `F`
to `TauCeti.complexAntilinearPart J J' F`, made continuous by `LinearMap.toContinuousLinearMap`. -/
theorem complexAntilinearPartContinuousLinearMap_apply [FiniteDimensional ℝ V] (J : V →L[ℝ] V)
    (J' : W →L[ℝ] W) (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J J' F = LinearMap.toContinuousLinearMap
      (complexAntilinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W)) := by
  ext v
  simp

/-- Tau Ceti's complex-linear part `F ↦ ½ (F - J' ∘ F ∘ J)`, for continuous real-linear
endomorphisms `J` of `V` and `J'` of `W`, as a continuous real-linear operator on the continuous
real-linear maps `V →L[ℝ] W` between real normed spaces. It is the complex-linear counterpart of
`TauCeti.complexAntilinearPartContinuousLinearMap`. -/
noncomputable def complexLinearPartContinuousLinearMap (J : V →L[ℝ] V) (J' : W →L[ℝ] W) :
    (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W :=
  (2⁻¹ : ℝ) • (1 - (ContinuousLinearMap.compL ℝ V W W J').comp
    ((ContinuousLinearMap.compL ℝ V V W).flip J))

theorem complexLinearPartContinuousLinearMap_def (J : V →L[ℝ] V) (J' : W →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J' = (2⁻¹ : ℝ) • (1 -
      (ContinuousLinearMap.compL ℝ V W W J').comp ((ContinuousLinearMap.compL ℝ V V W).flip J)) :=
  (rfl)

/-- `TauCeti.complexLinearPartContinuousLinearMap J J'` sends `F` and `v` to the value at `v` of
`TauCeti.complexLinearPart J J' F`. -/
@[simp]
theorem complexLinearPartContinuousLinearMap_apply_apply (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (F : V →L[ℝ] W) (v : V) :
    complexLinearPartContinuousLinearMap J J' F v =
      complexLinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) v := by
  simp [complexLinearPartContinuousLinearMap_def, complexLinearPart_apply]

/-- As a real-linear map, `TauCeti.complexLinearPartContinuousLinearMap J J' F` is
`TauCeti.complexLinearPart J J' F`. -/
theorem toLinearMap_complexLinearPartContinuousLinearMap_apply (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (F : V →L[ℝ] W) :
    (complexLinearPartContinuousLinearMap J J' F : V →ₗ[ℝ] W) =
      complexLinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) := by
  ext v
  simp

/-- On a finite-dimensional `V`, `TauCeti.complexLinearPartContinuousLinearMap J J'` sends `F` to
`TauCeti.complexLinearPart J J' F`, made continuous by `LinearMap.toContinuousLinearMap`. -/
theorem complexLinearPartContinuousLinearMap_apply [FiniteDimensional ℝ V] (J : V →L[ℝ] V)
    (J' : W →L[ℝ] W) (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J' F = LinearMap.toContinuousLinearMap
      (complexLinearPart (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W)) := by
  ext v
  simp

/-- `TauCeti.complexLinearPartContinuousLinearMap J J'` sends `F` to `½ (F - J' ∘ F ∘ J)`. -/
theorem complexLinearPartContinuousLinearMap_apply_eq_smul_sub (J : V →L[ℝ] V) (J' : W →L[ℝ] W)
    (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J' F = (2⁻¹ : ℝ) • (F - (J' ∘L F) ∘L J) := by
  ext v
  simp [complexLinearPart_apply]

/-- The continuous complex-linear and complex-antilinear parts add up to the identity: every
`F : V →L[ℝ] W` is the sum of its two parts. -/
@[simp]
theorem complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap
    (J : V →L[ℝ] V) (J' : W →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J' + complexAntilinearPartContinuousLinearMap J J' =
      1 := by
  rw [complexLinearPartContinuousLinearMap_def, complexAntilinearPartContinuousLinearMap_def]
  module

/-- Every `F : V →L[ℝ] W` is the sum of its continuous complex-linear and complex-antilinear
parts. -/
@[simp]
theorem complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply
    (J : V →L[ℝ] V) (J' : W →L[ℝ] W) (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J' F + complexAntilinearPartContinuousLinearMap J J' F =
      F := by
  rw [← add_apply,
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap,
    one_apply_eq_self]

/-- If the continuous complex-linear part of `F` is bounded below by `c` at `v`, so that
`c * ‖v‖ ≤ ‖complexLinearPartContinuousLinearMap J J' F v‖`, and its continuous
complex-antilinear part has operator norm at most `b`, then `F` is bounded below by `c - b`
at `v`: `(c - b) * ‖v‖ ≤ ‖F v‖`. -/
theorem sub_mul_norm_le_norm_apply_of_complexLinearPartContinuousLinearMap {J : V →L[ℝ] V}
    {J' : W →L[ℝ] W} {F : V →L[ℝ] W} {c b : ℝ} {v : V}
    (hc : c * ‖v‖ ≤ ‖complexLinearPartContinuousLinearMap J J' F v‖)
    (hb : ‖complexAntilinearPartContinuousLinearMap J J' F‖ ≤ b) :
    (c - b) * ‖v‖ ≤ ‖F v‖ := by
  simpa only [
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply]
    using ContinuousLinearMap.sub_mul_norm_le_norm_add_apply hc hb

/-- When `J` and `J'` do not increase norms, the continuous complex-linear part
`TauCeti.complexLinearPartContinuousLinearMap J J' F` has operator norm at most `‖F‖`. -/
theorem norm_complexLinearPartContinuousLinearMap_le {J : V →L[ℝ] V} {J' : W →L[ℝ] W}
    (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJ' : ∀ w, ‖J' w‖ ≤ ‖w‖) (F : V →L[ℝ] W) :
    ‖complexLinearPartContinuousLinearMap J J' F‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun v ↦ ?_
  rw [complexLinearPartContinuousLinearMap_apply_apply, complexLinearPart_apply, sub_eq_add_neg]
  refine norm_two_inv_smul_add_le (F.le_opNorm v) ?_
  rw [norm_neg]
  exact (hJ' _).trans (F.le_opNorm_of_le (hJ v))

/-- When `J` and `J'` do not increase norms, the continuous complex-antilinear part
`TauCeti.complexAntilinearPartContinuousLinearMap J J' F` has operator norm at most `‖F‖`. -/
theorem norm_complexAntilinearPartContinuousLinearMap_le {J : V →L[ℝ] V} {J' : W →L[ℝ] W}
    (hJ : ∀ v, ‖J v‖ ≤ ‖v‖) (hJ' : ∀ w, ‖J' w‖ ≤ ‖w‖) (F : V →L[ℝ] W) :
    ‖complexAntilinearPartContinuousLinearMap J J' F‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun v ↦ ?_
  rw [complexAntilinearPartContinuousLinearMap_apply_apply, complexAntilinearPart_apply]
  exact norm_two_inv_smul_add_le (F.le_opNorm v) ((hJ' _).trans (F.le_opNorm_of_le (hJ v)))

/-- The value at `F` of `TauCeti.complexLinearPartContinuousLinearMap J J'` is complex linear for
`J` and `J'`, when both square to `-1`. -/
theorem isComplexLinear_complexLinearPartContinuousLinearMap {J : V →L[ℝ] V} {J' : W →L[ℝ] W}
    (hJ : J ∘L J = -1) (hJ' : J' ∘L J' = -1) (F : V →L[ℝ] W) :
    IsComplexLinear (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W)
      (complexLinearPartContinuousLinearMap J J' F : V →ₗ[ℝ] W) := by
  rw [toLinearMap_complexLinearPartContinuousLinearMap_apply]
  exact isComplexLinear_complexLinearPart
    (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ)
    (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ') _

/-- The value at `F` of `TauCeti.complexAntilinearPartContinuousLinearMap J J'` is complex
antilinear for `J` and `J'`, when both square to `-1`. -/
theorem isComplexAntilinear_complexAntilinearPartContinuousLinearMap {J : V →L[ℝ] V}
    {J' : W →L[ℝ] W} (hJ : J ∘L J = -1) (hJ' : J' ∘L J' = -1) (F : V →L[ℝ] W) :
    IsComplexAntilinear (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W)
      (complexAntilinearPartContinuousLinearMap J J' F : V →ₗ[ℝ] W) := by
  rw [toLinearMap_complexAntilinearPartContinuousLinearMap_apply]
  exact isComplexAntilinear_complexAntilinearPart
    (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ)
    (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ') _

/-- A map that is complex linear for `J` and `J'` has zero continuous complex-antilinear part,
when `J'` squares to `-1`. -/
theorem IsComplexLinear.complexAntilinearPartContinuousLinearMap_eq_zero {J : V →L[ℝ] V}
    {J' : W →L[ℝ] W} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W))
    (hJ' : J' ∘L J' = -1) : complexAntilinearPartContinuousLinearMap J J' F = 0 :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
      h.complexAntilinearPart_eq_zero
        (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ'),
      ContinuousLinearMap.toLinearMap_zero]

/-- A map that is complex linear for `J` and `J'` is its own continuous complex-linear part,
when `J'` squares to `-1`. -/
theorem IsComplexLinear.complexLinearPartContinuousLinearMap_eq {J : V →L[ℝ] V}
    {J' : W →L[ℝ] W} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W))
    (hJ' : J' ∘L J' = -1) : complexLinearPartContinuousLinearMap J J' F = F := by
  simpa [h.complexAntilinearPartContinuousLinearMap_eq_zero hJ'] using
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply J J' F

/-- A map `F` that is complex linear for `J` and `J₁`, where `J₁ ∘L J₁ = -1`, has continuous
complex-linear part `(1 + ½ (J₁ - J₂) J₁) F` for `J` and any endomorphism `J₂` of `W`. -/
theorem IsComplexLinear.complexLinearPartContinuousLinearMap_eq_comp {J : V →L[ℝ] V}
    {J₁ J₂ : W →L[ℝ] W} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (J₁ : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W))
    (hJ₁ : J₁ ∘L J₁ = -1) :
    complexLinearPartContinuousLinearMap J J₂ F = (1 + (2⁻¹ : ℝ) • ((J₁ - J₂) ∘L J₁)) ∘L F := by
  ext v
  have hv : J₁ (J₁ (F v)) = -F v := by
    simpa using congr($hJ₁ (F v))
  have hJv : F (J v) = J₁ (F v) := h.apply v
  rw [complexLinearPartContinuousLinearMap_apply_apply, complexLinearPart_apply]
  simp [hJv, hv]
  module

/-- Let `F` be invertible and complex linear for `J` and `J₁`, where `J₁ ∘L J₁ = -1`, and let `J₂`
be an endomorphism of the complete space `W` with `‖(J₁ - J₂) ∘L J₁‖ < 2`. Then the continuous
complex-linear part of `F` for `J` and `J₂` is invertible. -/
theorem IsComplexLinear.isInvertible_complexLinearPartContinuousLinearMap [CompleteSpace W]
    {J : V →L[ℝ] V} {J₁ J₂ : W →L[ℝ] W} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (J₁ : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W))
    (hJ₁ : J₁ ∘L J₁ = -1) (hF : F.IsInvertible) (hJ₂ : ‖(J₁ - J₂) ∘L J₁‖ < 2) :
    (complexLinearPartContinuousLinearMap J J₂ F).IsInvertible := by
  rw [h.complexLinearPartContinuousLinearMap_eq_comp hJ₁]
  refine ContinuousLinearMap.IsInvertible.comp ?_ hF
  have hlt : ‖-((2⁻¹ : ℝ) • ((J₁ - J₂) ∘L J₁))‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  simpa [sub_neg_eq_add, ContinuousLinearMap.isInvertible_iff_isUnit] using
    isUnit_one_sub_of_norm_lt_one hlt

/-- A map that is complex antilinear for `J` and `J'` has zero continuous complex-linear part,
when `J'` squares to `-1`. -/
theorem IsComplexAntilinear.complexLinearPartContinuousLinearMap_eq_zero {J : V →L[ℝ] V}
    {J' : W →L[ℝ] W} {F : V →L[ℝ] W}
    (h : IsComplexAntilinear (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W))
    (hJ' : J' ∘L J' = -1) : complexLinearPartContinuousLinearMap J J' F = 0 :=
  ContinuousLinearMap.coe_injective <| by
    rw [toLinearMap_complexLinearPartContinuousLinearMap_apply,
      h.complexLinearPart_eq_zero
        (mul_self_map_of_mul_self_eq_neg_one ContinuousLinearMap.toLinearMapRingHom hJ'),
      ContinuousLinearMap.toLinearMap_zero]

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {J : V →L[ℝ] V} {J' : W →L[ℝ] W}
  {J'' : U →L[ℝ] U}

/-- Composing on the left with a complex-linear map commutes with taking the continuous
complex-linear part: `∂(G ∘ F) = G ∘ ∂F`. -/
theorem IsComplexLinear.complexLinearPartContinuousLinearMap_comp {G : W →L[ℝ] U}
    (hG : IsComplexLinear (J' : W →ₗ[ℝ] W) (J'' : U →ₗ[ℝ] U) (G : W →ₗ[ℝ] U)) (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J J'' (G ∘L F) =
      G ∘L complexLinearPartContinuousLinearMap J J' F :=
  ContinuousLinearMap.coe_injective (by
    rw [ContinuousLinearMap.toLinearMap_comp,
      toLinearMap_complexLinearPartContinuousLinearMap_apply,
      toLinearMap_complexLinearPartContinuousLinearMap_apply,
      ContinuousLinearMap.toLinearMap_comp]
    exact hG.complexLinearPart_comp (F : V →ₗ[ℝ] W))

/-- An invertible `D : W → U` is complex linear from `D⁻¹ ∘ J'' ∘ D` to `J''`, so composing on the
left with `D` carries the continuous complex-linear part for `J` and `D⁻¹ ∘ J'' ∘ D` to that for
`J` and `J''`. -/
theorem comp_complexLinearPartContinuousLinearMap_inverse_comp_comp {D : W →L[ℝ] U}
    (hD : D.IsInvertible) (F : V →L[ℝ] W) :
    D ∘L complexLinearPartContinuousLinearMap J (D.inverse ∘L J'' ∘L D) F =
      complexLinearPartContinuousLinearMap J J'' (D ∘L F) :=
  (IsComplexLinear.complexLinearPartContinuousLinearMap_comp
    (isComplexLinear_of_apply fun v ↦ by simp [hD.self_apply_inverse]) F).symm

/-- Composing on the left with a complex-linear map commutes with taking the continuous
complex-antilinear part: `∂̄(G ∘ F) = G ∘ ∂̄F`. -/
theorem IsComplexLinear.complexAntilinearPartContinuousLinearMap_comp {G : W →L[ℝ] U}
    (hG : IsComplexLinear (J' : W →ₗ[ℝ] W) (J'' : U →ₗ[ℝ] U) (G : W →ₗ[ℝ] U)) (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J J'' (G ∘L F) =
      G ∘L complexAntilinearPartContinuousLinearMap J J' F :=
  ContinuousLinearMap.coe_injective (by
    rw [ContinuousLinearMap.toLinearMap_comp,
      toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
      toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
      ContinuousLinearMap.toLinearMap_comp]
    exact hG.complexAntilinearPart_comp (F : V →ₗ[ℝ] W))

/-- Composing on the right with a complex-linear map commutes with taking the continuous
complex-linear part: `∂(F ∘ T) = ∂F ∘ T`. -/
theorem IsComplexLinear.complexLinearPartContinuousLinearMap_comp_right {T : U →L[ℝ] V}
    (hT : IsComplexLinear (J'' : U →ₗ[ℝ] U) (J : V →ₗ[ℝ] V) (T : U →ₗ[ℝ] V)) (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J'' J' (F ∘L T) =
      complexLinearPartContinuousLinearMap J J' F ∘L T :=
  ContinuousLinearMap.coe_injective (by
    rw [ContinuousLinearMap.toLinearMap_comp,
      toLinearMap_complexLinearPartContinuousLinearMap_apply,
      toLinearMap_complexLinearPartContinuousLinearMap_apply,
      ContinuousLinearMap.toLinearMap_comp]
    exact hT.complexLinearPart_comp_right (F : V →ₗ[ℝ] W))

/-- Composing on the right with a complex-linear map commutes with taking the continuous
complex-antilinear part: `∂̄(F ∘ T) = ∂̄F ∘ T`. -/
theorem IsComplexLinear.complexAntilinearPartContinuousLinearMap_comp_right {T : U →L[ℝ] V}
    (hT : IsComplexLinear (J'' : U →ₗ[ℝ] U) (J : V →ₗ[ℝ] V) (T : U →ₗ[ℝ] V)) (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J'' J' (F ∘L T) =
      complexAntilinearPartContinuousLinearMap J J' F ∘L T :=
  ContinuousLinearMap.coe_injective (by
    rw [ContinuousLinearMap.toLinearMap_comp,
      toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
      toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
      ContinuousLinearMap.toLinearMap_comp]
    exact hT.complexAntilinearPart_comp_right (F : V →ₗ[ℝ] W))

end Comp

section SmulI

variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

/-- For multiplication by `i` on a complex normed space `W`,
`TauCeti.complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W)` sends `F` and `v` to the
value at `v` of `TauCeti.complexLinearPart` of `F` for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W`. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_apply_apply (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) (v : V) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F v =
      complexLinearPart (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
        (F : V →ₗ[ℝ] W) v := by
  rw [complexLinearPartContinuousLinearMap_apply_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- For multiplication by `i` on a complex normed space `W`, the real-linear map underlying
`TauCeti.complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W) F` is
`TauCeti.complexLinearPart` of `F` for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W`. -/
theorem toLinearMap_complexLinearPartContinuousLinearMap_smulIEquiv_apply (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) :
    (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F : V →ₗ[ℝ] W) =
      complexLinearPart (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
        (F : V →ₗ[ℝ] W) := by
  rw [toLinearMap_complexLinearPartContinuousLinearMap_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- On a finite-dimensional `V`, for multiplication by `i` on a complex normed space `W`,
`TauCeti.complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W)` sends `F` to
`TauCeti.complexLinearPart` of `F` for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W`, made continuous by
`LinearMap.toContinuousLinearMap`. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_apply [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V) (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F =
      LinearMap.toContinuousLinearMap (complexLinearPart (J : V →ₗ[ℝ] V)
        (AlmostComplexStructure.ofComplexModule W).toLinearMap (F : V →ₗ[ℝ] W)) := by
  rw [complexLinearPartContinuousLinearMap_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- For multiplication by `i` on a complex normed space `W`,
`TauCeti.complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W)` sends `F` and `v` to
the value at `v` of `TauCeti.complexAntilinearPart` of `F` for `J` and the almost complex
structure `TauCeti.AlmostComplexStructure.ofComplexModule W`. -/
theorem complexAntilinearPartContinuousLinearMap_smulIEquiv_apply_apply (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) (v : V) :
    complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F v =
      complexAntilinearPart (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
        (F : V →ₗ[ℝ] W) v := by
  rw [complexAntilinearPartContinuousLinearMap_apply_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- For multiplication by `i` on a complex normed space `W`, the real-linear map underlying
`TauCeti.complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W) F` is
`TauCeti.complexAntilinearPart` of `F` for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W`. -/
theorem toLinearMap_complexAntilinearPartContinuousLinearMap_smulIEquiv_apply (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) :
    (complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F :
        V →ₗ[ℝ] W) =
      complexAntilinearPart (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
        (F : V →ₗ[ℝ] W) := by
  rw [toLinearMap_complexAntilinearPartContinuousLinearMap_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- On a finite-dimensional `V`, for multiplication by `i` on a complex normed space `W`,
`TauCeti.complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W)` sends `F` to
`TauCeti.complexAntilinearPart` of `F` for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W`, made continuous by
`LinearMap.toContinuousLinearMap`. -/
theorem complexAntilinearPartContinuousLinearMap_smulIEquiv_apply [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V) (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F =
      LinearMap.toContinuousLinearMap (complexAntilinearPart (J : V →ₗ[ℝ] V)
        (AlmostComplexStructure.ofComplexModule W).toLinearMap (F : V →ₗ[ℝ] W)) := by
  rw [complexAntilinearPartContinuousLinearMap_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- A map that is complex linear for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W` of a complex normed space `W` has zero
continuous complex-antilinear part for `J` and multiplication by `i`, `Complex.smulIEquiv W`. -/
theorem IsComplexLinear.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq_zero
    {J : V →L[ℝ] V} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
      (F : V →ₗ[ℝ] W)) :
    complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F = 0 := by
  rw [← Complex.toLinearMap_smulIEquiv_eq_ofComplexModule] at h
  exact h.complexAntilinearPartContinuousLinearMap_eq_zero (Complex.smulIEquiv_comp_smulIEquiv W)

/-- A map that is complex linear for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W` of a complex normed space `W` is its own
continuous complex-linear part for `J` and multiplication by `i`, `Complex.smulIEquiv W`. -/
theorem IsComplexLinear.complexLinearPartContinuousLinearMap_smulIEquiv_eq
    {J : V →L[ℝ] V} {F : V →L[ℝ] W}
    (h : IsComplexLinear (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
      (F : V →ₗ[ℝ] W)) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F = F := by
  simpa [h.complexAntilinearPartContinuousLinearMap_smulIEquiv_eq_zero] using
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply J
      (Complex.smulIEquiv W : W →L[ℝ] W) F

/-- A map that is complex antilinear for `J` and the almost complex structure
`TauCeti.AlmostComplexStructure.ofComplexModule W` of a complex normed space `W` has zero
continuous complex-linear part for `J` and multiplication by `i`, `Complex.smulIEquiv W`. -/
theorem IsComplexAntilinear.complexLinearPartContinuousLinearMap_smulIEquiv_eq_zero
    {J : V →L[ℝ] V} {F : V →L[ℝ] W}
    (h : IsComplexAntilinear (J : V →ₗ[ℝ] V)
      (AlmostComplexStructure.ofComplexModule W).toLinearMap (F : V →ₗ[ℝ] W)) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F = 0 := by
  rw [← Complex.toLinearMap_smulIEquiv_eq_ofComplexModule] at h
  exact h.complexLinearPartContinuousLinearMap_eq_zero (Complex.smulIEquiv_comp_smulIEquiv W)

/-- For multiplication by `i` on a complex normed space `W`, the value at `F` of
`TauCeti.complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W)` is complex linear for `J`
and the almost complex structure `TauCeti.AlmostComplexStructure.ofComplexModule W`, when `J`
squares to `-1`. -/
theorem isComplexLinear_ofComplexModule_complexLinearPartContinuousLinearMap {J : V →L[ℝ] V}
    (hJ : J ∘L J = -1) (F : V →L[ℝ] W) :
    IsComplexLinear (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
      (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F :
        V →ₗ[ℝ] W) := by
  rw [← Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]
  exact isComplexLinear_complexLinearPartContinuousLinearMap hJ
    (Complex.smulIEquiv_comp_smulIEquiv W) F

/-- For multiplication by `i` on a complex normed space `W` and `J` squaring to `-1`, the
continuous complex-linear part `A` of `F` for `J` satisfies `A ∘L J = i • A`. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_comp_eq_I_smul {J : V →L[ℝ] V}
    (hJ : J ∘L J = -1) (F : V →L[ℝ] W) :
    (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F).comp J =
      Complex.I • complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F := by
  ext v
  have h := LinearMap.congr_fun (isComplexLinear_iff.1 <|
    isComplexLinear_complexLinearPartContinuousLinearMap hJ
      (Complex.smulIEquiv_comp_smulIEquiv W) F) v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] at h
  rw [ContinuousLinearMap.comp_apply, smul_apply]
  exact h

/-- For multiplication by `i` on a complex normed space `W`, the value at `F` of
`TauCeti.complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W)` is complex antilinear
for `J` and the almost complex structure `TauCeti.AlmostComplexStructure.ofComplexModule W`, when
`J` squares to `-1`. -/
theorem isComplexAntilinear_ofComplexModule_complexAntilinearPartContinuousLinearMap
    {J : V →L[ℝ] V} (hJ : J ∘L J = -1) (F : V →L[ℝ] W) :
    IsComplexAntilinear (J : V →ₗ[ℝ] V) (AlmostComplexStructure.ofComplexModule W).toLinearMap
      (complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F :
        V →ₗ[ℝ] W) := by
  rw [← Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]
  exact isComplexAntilinear_complexAntilinearPartContinuousLinearMap hJ
    (Complex.smulIEquiv_comp_smulIEquiv W) F

/-- For multiplication by `i` on a complex normed space `W`, the continuous complex-linear
part of `F` for `J` is `½ (F - i • F ∘L J)`. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_eq (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F =
      (2⁻¹ : ℝ) • (F - Complex.I • F ∘L J) := by
  ext v
  simp [complexLinearPart_apply, Complex.smulIEquiv_apply]

/-- For multiplication by `i` on a complex normed space `W`, the continuous complex-antilinear
part of `F` for `J` is `½ (F + i • F ∘L J)`. -/
theorem complexAntilinearPartContinuousLinearMap_smulIEquiv_eq (J : V →L[ℝ] V)
    (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F =
      (2⁻¹ : ℝ) • (F + Complex.I • F ∘L J) := by
  ext v
  simp [complexAntilinearPart_apply, Complex.smulIEquiv_apply]

/-- For multiplication by `i` on `V →L[ℝ] W` and on `W`, taking the continuous complex-linear part
for `J` of a real-bilinear map `H` in its first argument and then of each `H x` in the second
gives `¼ (H x y - i H (J x) y - i H x (J y) - H (J x) (J y))`. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply (J : V →L[ℝ] V)
    (H : V →L[ℝ] V →L[ℝ] W) (x y : V) :
    (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W)).comp
        (complexLinearPartContinuousLinearMap J
          (Complex.smulIEquiv (V →L[ℝ] W) : (V →L[ℝ] W) →L[ℝ] _) H) x y =
      (4⁻¹ : ℝ) • (H x y - Complex.I • H (J x) y - Complex.I • H x (J y) - H (J x) (J y)) := by
  simp only [ContinuousLinearMap.comp_apply, complexLinearPartContinuousLinearMap_smulIEquiv_eq,
    smul_apply, sub_apply, smul_sub, Complex.I_smul_I_smul, map_smul, map_sub]
  module

/-- For multiplication by `i` on `V →L[ℝ] W` and on `W`, the part of a symmetric real-bilinear map
`H` that is complex linear for `J` in both arguments is symmetric. -/
theorem complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply_comm (J : V →L[ℝ] V)
    {H : V →L[ℝ] V →L[ℝ] W} (hH : ∀ x y, H x y = H y x) (x y : V) :
    (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W)).comp
        (complexLinearPartContinuousLinearMap J
          (Complex.smulIEquiv (V →L[ℝ] W) : (V →L[ℝ] W) →L[ℝ] _) H) x y =
      (complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W)).comp
        (complexLinearPartContinuousLinearMap J
          (Complex.smulIEquiv (V →L[ℝ] W) : (V →L[ℝ] W) →L[ℝ] _) H) y x := by
  simp only [complexLinearPartContinuousLinearMap_smulIEquiv_comp_apply_apply]
  rw [hH x y, hH (J x) y, hH x (J y), hH (J x) (J y)]
  abel_nf

/-- For multiplication by `i` on a complex normed space `W`, the continuous complex-linear
part for `J` commutes with complex scalars: the part of `c • F` is `c •` the part of `F`. -/
@[simp]
theorem complexLinearPartContinuousLinearMap_smulIEquiv_complex_smul (J : V →L[ℝ] V) (c : ℂ)
    (F : V →L[ℝ] W) :
    complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) (c • F) =
      c • complexLinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F := by
  rw [complexLinearPartContinuousLinearMap_smulIEquiv_eq,
    complexLinearPartContinuousLinearMap_smulIEquiv_eq, ContinuousLinearMap.smul_comp,
    smul_comm Complex.I c (F ∘L J), ← smul_sub, smul_comm (2⁻¹ : ℝ) c]

/-- For multiplication by `i` on a complex normed space `W`, the continuous complex-antilinear
part for `J` commutes with complex scalars: the part of `c • F` is `c •` the part of `F`. -/
@[simp]
theorem complexAntilinearPartContinuousLinearMap_smulIEquiv_complex_smul (J : V →L[ℝ] V)
    (c : ℂ) (F : V →L[ℝ] W) :
    complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) (c • F) =
      c • complexAntilinearPartContinuousLinearMap J (Complex.smulIEquiv W : W →L[ℝ] W) F := by
  rw [complexAntilinearPartContinuousLinearMap_smulIEquiv_eq,
    complexAntilinearPartContinuousLinearMap_smulIEquiv_eq, ContinuousLinearMap.smul_comp,
    smul_comm Complex.I c (F ∘L J), ← smul_add, smul_comm (2⁻¹ : ℝ) c]

end SmulI

/-- For a field `J` of continuous endomorphisms of `V` and a field `F` of operators `V →L[ℝ] W`,
both `C^n` at `x`, the field of complex-antilinear parts
`y ↦ TauCeti.complexAntilinearPartContinuousLinearMap (J y) J' (F y)` is `C^n` at `x`. -/
theorem _root_.ContDiffAt.complexAntilinearPartContinuousLinearMap {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {J : X → V →L[ℝ] V}
    {F : X → V →L[ℝ] W} {x : X} (J' : W →L[ℝ] W) (hJ : ContDiffAt ℝ n J x)
    (hF : ContDiffAt ℝ n F x) :
    ContDiffAt ℝ n (fun y ↦ complexAntilinearPartContinuousLinearMap (J y) J' (F y)) x := by
  have h := (hF.add ((contDiffAt_const (c := J')).clm_comp (hF.clm_comp hJ))).const_smul (2⁻¹ : ℝ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [complexAntilinearPart_apply]

/-- For a field `J` of continuous endomorphisms of `V` and a field `F` of operators `V →L[ℝ] W`,
both `C^n` at `x`, the field of complex-linear parts
`y ↦ TauCeti.complexLinearPartContinuousLinearMap (J y) J' (F y)` is `C^n` at `x`. -/
theorem _root_.ContDiffAt.complexLinearPartContinuousLinearMap {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {J : X → V →L[ℝ] V}
    {F : X → V →L[ℝ] W} {x : X} (J' : W →L[ℝ] W) (hJ : ContDiffAt ℝ n J x)
    (hF : ContDiffAt ℝ n F x) :
    ContDiffAt ℝ n (fun y ↦ complexLinearPartContinuousLinearMap (J y) J' (F y)) x := by
  have h := (hF.sub ((contDiffAt_const (c := J')).clm_comp (hF.clm_comp hJ))).const_smul (2⁻¹ : ℝ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp [complexLinearPart_apply]

section Continuity

variable {X : Type*} [TopologicalSpace X] {J : X → V →L[ℝ] V} {J' : X → W →L[ℝ] W} {s : Set X}
  {x : X}

/-- For fields `J` of continuous endomorphisms of `V` and `J'` of continuous endomorphisms of `W`,
both continuous within `s` at `x`, the field of complex-antilinear part operators
`y ↦ TauCeti.complexAntilinearPartContinuousLinearMap (J y) (J' y)` is continuous within `s` at
`x`. -/
@[fun_prop]
theorem _root_.ContinuousWithinAt.complexAntilinearPartContinuousLinearMap
    (hJ : ContinuousWithinAt J s x) (hJ' : ContinuousWithinAt J' s x) :
    ContinuousWithinAt (fun y ↦ complexAntilinearPartContinuousLinearMap (J y) (J' y)) s x := by
  simp only [complexAntilinearPartContinuousLinearMap_def]
  have hL :=
    (ContinuousLinearMap.compL ℝ V W W).continuous.continuousAt.comp_continuousWithinAt hJ'
  have hR :=
    (ContinuousLinearMap.compL ℝ V V W).flip.continuous.continuousAt.comp_continuousWithinAt hJ
  exact (continuousWithinAt_const.add (hL.clm_comp hR)).const_smul (2⁻¹ : ℝ)

/-- For fields `J` of continuous endomorphisms of `V` and `J'` of continuous endomorphisms of `W`,
both continuous within `s` at `x`, the field of complex-linear part operators
`y ↦ TauCeti.complexLinearPartContinuousLinearMap (J y) (J' y)` is continuous within `s` at
`x`. -/
@[fun_prop]
theorem _root_.ContinuousWithinAt.complexLinearPartContinuousLinearMap
    (hJ : ContinuousWithinAt J s x) (hJ' : ContinuousWithinAt J' s x) :
    ContinuousWithinAt (fun y ↦ complexLinearPartContinuousLinearMap (J y) (J' y)) s x := by
  simp only [complexLinearPartContinuousLinearMap_def]
  have hL :=
    (ContinuousLinearMap.compL ℝ V W W).continuous.continuousAt.comp_continuousWithinAt hJ'
  have hR :=
    (ContinuousLinearMap.compL ℝ V V W).flip.continuous.continuousAt.comp_continuousWithinAt hJ
  exact (continuousWithinAt_const.sub (hL.clm_comp hR)).const_smul (2⁻¹ : ℝ)

/-- For fields `J` of continuous endomorphisms of `V` and `J'` of continuous endomorphisms of `W`,
both continuous at `x`, the field of complex-antilinear part operators
`y ↦ TauCeti.complexAntilinearPartContinuousLinearMap (J y) (J' y)` is continuous at `x`. -/
@[fun_prop]
theorem _root_.ContinuousAt.complexAntilinearPartContinuousLinearMap (hJ : ContinuousAt J x)
    (hJ' : ContinuousAt J' x) :
    ContinuousAt (fun y ↦ complexAntilinearPartContinuousLinearMap (J y) (J' y)) x :=
  (continuousWithinAt_univ _ _).1 <|
    hJ.continuousWithinAt.complexAntilinearPartContinuousLinearMap hJ'.continuousWithinAt

/-- For fields `J` of continuous endomorphisms of `V` and `J'` of continuous endomorphisms of `W`,
both continuous at `x`, the field of complex-linear part operators
`y ↦ TauCeti.complexLinearPartContinuousLinearMap (J y) (J' y)` is continuous at `x`. -/
@[fun_prop]
theorem _root_.ContinuousAt.complexLinearPartContinuousLinearMap (hJ : ContinuousAt J x)
    (hJ' : ContinuousAt J' x) :
    ContinuousAt (fun y ↦ complexLinearPartContinuousLinearMap (J y) (J' y)) x :=
  (continuousWithinAt_univ _ _).1 <|
    hJ.continuousWithinAt.complexLinearPartContinuousLinearMap hJ'.continuousWithinAt

/-- For continuous fields `J` of continuous endomorphisms of `V` and `J'` of continuous
endomorphisms of `W`, the field of complex-antilinear part operators
`y ↦ TauCeti.complexAntilinearPartContinuousLinearMap (J y) (J' y)` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.complexAntilinearPartContinuousLinearMap (hJ : Continuous J)
    (hJ' : Continuous J') :
    Continuous (fun y ↦ complexAntilinearPartContinuousLinearMap (J y) (J' y)) :=
  continuous_iff_continuousAt.2 fun _ ↦
    hJ.continuousAt.complexAntilinearPartContinuousLinearMap hJ'.continuousAt

/-- For continuous fields `J` of continuous endomorphisms of `V` and `J'` of continuous
endomorphisms of `W`, the field of complex-linear part operators
`y ↦ TauCeti.complexLinearPartContinuousLinearMap (J y) (J' y)` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.complexLinearPartContinuousLinearMap (hJ : Continuous J)
    (hJ' : Continuous J') :
    Continuous (fun y ↦ complexLinearPartContinuousLinearMap (J y) (J' y)) :=
  continuous_iff_continuousAt.2 fun _ ↦
    hJ.continuousAt.complexLinearPartContinuousLinearMap hJ'.continuousAt

end Continuity

/-- **Derivative of the complex-linear part for varying structures.** For a field `J` of
continuous endomorphisms of `V` with derivative `J₁` at `x` and a field `F` of operators
`V →L[ℝ] W` with derivative `F₁` at `x`, the field of complex-linear parts
`y ↦ TauCeti.complexLinearPartContinuousLinearMap (J y) J' (F y)` has derivative at `x` sending `a`
to the complex-linear part of `F₁ a` for `J x` minus `½ J' ∘L F x ∘L J₁ a`. -/
theorem _root_.HasFDerivAt.complexLinearPartContinuousLinearMap {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {J : X → V →L[ℝ] V} {J₁ : X →L[ℝ] V →L[ℝ] V}
    {F : X → V →L[ℝ] W} {F₁ : X →L[ℝ] V →L[ℝ] W} {x : X} (J' : W →L[ℝ] W)
    (hJ : HasFDerivAt J J₁ x) (hF : HasFDerivAt F F₁ x) :
    HasFDerivAt (fun y ↦ complexLinearPartContinuousLinearMap (J y) J' (F y))
      (complexLinearPartContinuousLinearMap (J x) J' ∘L F₁ -
        (2⁻¹ : ℝ) • (ContinuousLinearMap.compL ℝ V V W (J' ∘L F x) ∘L J₁)) x := by
  -- The field is `½ (F - (J' ∘L F) ∘L J)`; differentiate the two compositions.
  have h := (hF.sub ((hasFDerivAt_const J' x).clm_comp hF |>.clm_comp hJ)).const_smul (2⁻¹ : ℝ)
  convert h using 1
  · funext y
    ext v
    simp [complexLinearPart_apply]
  · ext a v
    simp [complexLinearPart_apply, smul_sub]
    abel

end TauCeti

/-- Tau Ceti's `ContinuousLinearMap.complexAntilinearPartL` is
`TauCeti.complexAntilinearPartContinuousLinearMap` for multiplication by `i` on the source and on
the target. -/
theorem ContinuousLinearMap.complexAntilinearPartL_eq_complexAntilinearPartContinuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] :
    (complexAntilinearPartL : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F) =
      TauCeti.complexAntilinearPartContinuousLinearMap (Complex.smulIEquiv E : E →L[ℝ] E)
        (Complex.smulIEquiv F : F →L[ℝ] F) := by
  ext Ψ v
  simp [TauCeti.complexAntilinearPart_apply]

/-! ### Changing the source structure of the algebraic complex-linear part -/

section ChangeOfStructure

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Replacing the endomorphism `J₂` of the source by `J₁` moves the value at `v` of Tau Ceti's
complex-linear part `TauCeti.complexLinearPart J J' F = ½ (F - J' ∘ F ∘ J)` of a continuous
real-linear map `F` by at most `½ ‖F‖ ‖J₁ - J₂‖ ‖v‖`, when `J'` does not increase norms. -/
theorem TauCeti.norm_complexLinearPart_apply_sub_complexLinearPart_apply_le
    (J₁ J₂ : V →L[ℝ] V) {J' : W →ₗ[ℝ] W} (hJ' : ∀ w, ‖J' w‖ ≤ ‖w‖) (F : V →L[ℝ] W) (v : V) :
    ‖complexLinearPart (J₁ : V →ₗ[ℝ] V) J' (F : V →ₗ[ℝ] W) v -
        complexLinearPart (J₂ : V →ₗ[ℝ] V) J' (F : V →ₗ[ℝ] W) v‖ ≤
      2⁻¹ * (‖F‖ * ‖J₁ - J₂‖ * ‖v‖) := by
  have h : complexLinearPart (J₁ : V →ₗ[ℝ] V) J' (F : V →ₗ[ℝ] W) v -
      complexLinearPart (J₂ : V →ₗ[ℝ] V) J' (F : V →ₗ[ℝ] W) v =
        (2⁻¹ : ℝ) • -J' (F ((J₁ - J₂) v)) := by
    simp only [complexLinearPart_apply, ContinuousLinearMap.coe_coe, sub_apply, map_sub]
    module
  rw [h, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  gcongr
  calc ‖J' (F ((J₁ - J₂) v))‖ ≤ ‖F‖ * (‖J₁ - J₂‖ * ‖v‖) :=
        (hJ' _).trans (F.le_opNorm_of_le ((J₁ - J₂).le_opNorm v))
    _ = ‖F‖ * ‖J₁ - J₂‖ * ‖v‖ := by ring

/-- Replacing the endomorphism `J₂` of the source by `J₁` moves the continuous complex-linear part
`TauCeti.complexLinearPartContinuousLinearMap J J' F` of `F` by at most `½ ‖F‖ ‖J₁ - J₂‖` in
operator norm, when `J'` does not increase norms. -/
theorem TauCeti.norm_complexLinearPartContinuousLinearMap_sub_le {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J₁ J₂ : V →L[ℝ] V) {J' : W →L[ℝ] W} (hJ' : ∀ w, ‖J' w‖ ≤ ‖w‖) (F : V →L[ℝ] W) :
    ‖complexLinearPartContinuousLinearMap J₁ J' F - complexLinearPartContinuousLinearMap J₂ J' F‖ ≤
      2⁻¹ * (‖F‖ * ‖J₁ - J₂‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, complexLinearPartContinuousLinearMap_apply_apply,
    complexLinearPartContinuousLinearMap_apply_apply, mul_assoc 2⁻¹]
  exact norm_complexLinearPart_apply_sub_complexLinearPart_apply_le J₁ J₂ hJ' F v

end ChangeOfStructure

/-! ### Equal norms of the two parts of a form with values in a complex line -/

section ComplexLine

open scoped RealInnerProductSpace
open SymplecticGeometry

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]

/-- Let `η` be a real-linear map from a real vector space `T` with an endomorphism `J` (in
practice a complex structure) to a complex line `L` whose norm comes from a real inner product.
If every value of `η` is orthogonal to a nonzero `u`, then `TauCeti.complexLinearPart` and
`TauCeti.complexAntilinearPart` of `η`, for `J` and multiplication by `i`, take values of equal
norms. -/
theorem TauCeti.norm_complexLinearPart_apply_eq_norm_complexAntilinearPart_apply {T : Type*}
    [AddCommGroup T] [Module ℝ T] (J : T →ₗ[ℝ] T) (hL : Module.finrank ℂ L = 1) {u : L}
    (hu : u ≠ 0) {η : T →ₗ[ℝ] L} (hη : ∀ v, ⟪η v, u⟫ = 0) (v : T) :
    ‖complexLinearPart J (DistribSMul.toLinearMap ℝ L Complex.I) η v‖ =
      ‖complexAntilinearPart J (DistribSMul.toLinearMap ℝ L Complex.I) η v‖ := by
  simp only [complexLinearPart_apply, complexAntilinearPart_apply, DistribSMul.toLinearMap_apply,
    norm_smul, norm_add_I_smul_eq_norm_sub_I_smul hL hu (hη v) (hη (J v))]

namespace ContinuousLinearMap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- Let `Ψ` be a continuous real-linear operator from a complex normed space to a complex line
whose norm comes from a real inner product. If every value of `Ψ` is orthogonal to a nonzero `u`,
its complex-linear and complex-antilinear parts have values of equal norms. -/
theorem norm_complexLinearPart_apply_eq_norm_complexAntilinearPart_apply
    (hL : Module.finrank ℂ L = 1) {u : L} (hu : u ≠ 0) {Ψ : W →L[ℝ] L} (hΨ : ∀ v, ⟪Ψ v, u⟫ = 0)
    (v : W) : ‖Ψ.complexLinearPart v‖ = ‖Ψ.complexAntilinearPart v‖ := by
  rw [complexLinearPart_apply, complexAntilinearPart_apply, norm_smul, norm_smul,
    norm_add_I_smul_eq_norm_sub_I_smul hL hu (hΨ v) (hΨ _)]

/-- Let `Ψ` be a continuous real-linear operator from a complex normed space to a complex line
whose norm comes from a real inner product. If every value of `Ψ` is orthogonal to a nonzero `u`,
its complex-linear and complex-antilinear parts have equal operator norms. -/
theorem norm_complexLinearPart_eq_norm_complexAntilinearPart (hL : Module.finrank ℂ L = 1)
    {u : L} (hu : u ≠ 0) {Ψ : W →L[ℝ] L} (hΨ : ∀ v, ⟪Ψ v, u⟫ = 0) :
    ‖Ψ.complexLinearPart‖ = ‖Ψ.complexAntilinearPart‖ :=
  opNorm_ext _ _ (norm_complexLinearPart_apply_eq_norm_complexAntilinearPart_apply hL hu hΨ)

end ContinuousLinearMap

end ComplexLine

end
