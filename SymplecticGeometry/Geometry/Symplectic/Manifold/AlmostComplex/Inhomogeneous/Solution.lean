/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Solutions of the inhomogeneous Cauchy–Riemann equation at a point

Let `P` and `M` be manifolds with smooth almost complex structures `j` and `J`, and `ν` an
inhomogeneous term over `P × M`: one of Tau Ceti's `TauCeti.InhomogeneousTerm`, antilinear for
`j` and for the constant family of `J`. This file names the pointwise inhomogeneous
Cauchy–Riemann equation `∂bar_J f (x) + ν (x, f x) = 0` for a map `f : P → M`, with Tau Ceti's
Cauchy–Riemann section `TauCeti.cauchyRiemannSection`.

## Main definitions

* `SymplecticGeometry.SolvesInhomogeneousCauchyRiemannAt ν f x`: `f` solves
  `∂bar_J f + ν(·, f) = 0` at `x`.

## Main results

* `SymplecticGeometry.solvesInhomogeneousCauchyRiemannAt_iff`: the defining equation.
* `SymplecticGeometry.solvesInhomogeneousCauchyRiemannAt_zero_iff`: with `ν = 0`, a map
  differentiable at `x` solves the equation at `x` exactly when it is pseudoholomorphic there.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 8.1.
-/

public section

namespace SymplecticGeometry

open TauCeti
open scoped Manifold ContDiff

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}
  {j : SmoothAlmostComplexStructure IP P} {J : SmoothAlmostComplexStructure I M}

/-- **A solution of the inhomogeneous Cauchy–Riemann equation at a point.** A map `f : P → M`
solves `∂bar_J f + ν(·, f) = 0` at `x` when Tau Ceti's Cauchy–Riemann section
`∂bar_J f (x) = ½ (df_x + J df_x ∘ j)` plus `ν (x, f x)` is the zero map `T_x P → T_{f x} M`.
The sign of `ν` is the opposite of that in Tau Ceti's almost everywhere equation
`TauCeti.IsCauchyRiemannEquationAEOn`, which asks that `du + J du ∘ j = 2 ν`. Where `f` is not
differentiable at `x`, `mfderiv` is zero, so the condition reads `ν (x, f x) = 0`. -/
def SolvesInhomogeneousCauchyRiemannAt
    (ν : InhomogeneousTerm (j.toContMDiff n) (.const (J.toContMDiff n))) (f : P → M) (x : P) :
    Prop :=
  cauchyRiemannSection j J f x + ν.val.tangentHom (x, f x) = 0

/-- The definition of `SolvesInhomogeneousCauchyRiemannAt`. -/
theorem solvesInhomogeneousCauchyRiemannAt_iff
    (ν : InhomogeneousTerm (j.toContMDiff n) (.const (J.toContMDiff n))) (f : P → M) (x : P) :
    SolvesInhomogeneousCauchyRiemannAt ν f x ↔
      cauchyRiemannSection j J f x + ν.val.tangentHom (x, f x) = 0 :=
  Iff.rfl

/-- With the zero inhomogeneous term, a map differentiable at `x` solves the equation at `x`
exactly when it is pseudoholomorphic there. -/
theorem solvesInhomogeneousCauchyRiemannAt_zero_iff {f : P → M} {x : P}
    (hf : MDifferentiableAt IP I f x) :
    SolvesInhomogeneousCauchyRiemannAt
        (0 : InhomogeneousTerm (j.toContMDiff n) (.const (J.toContMDiff n))) f x ↔
      IsPseudoholomorphicAt j J f x := by
  rw [solvesInhomogeneousCauchyRiemannAt_iff, ← cauchyRiemannSection_eq_zero_iff hf]
  simp

end SymplecticGeometry

end
