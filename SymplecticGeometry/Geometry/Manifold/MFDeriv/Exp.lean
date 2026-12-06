/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The derivative of `e^{t f}`

For a real `C^n` function `f` on a manifold, with `n ≠ 0`, the derivative of Tau Ceti's bundled
function `ContMDiffMap.expMul f t = e^{t f}` is `e^{t f x} (t df_x)`
(`ContMDiffMap.mvfderiv_expMul_apply`), by Tau Ceti's chain rule `TauCeti.mvfderiv_exp`. So
`e^{t f} + d(e^{t f})(v) = e^{t f} (1 + t df(v))` (`ContMDiffMap.expMul_add_mvfderiv_expMul`),
the factor that appears when a form is rescaled by `e^{t f}`.
-/

public section

open scoped Manifold

open TauCeti

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- The derivative of `e^{t f}` at `x` is `v ↦ e^{t f x} (t df_x(v))`. -/
theorem mvfderiv_expMul_apply (f : C^n⟮I, M; ℝ⟯) (hn : n ≠ 0) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    mvfderiv I (expMul f t) x v = Real.exp (t * f x) * (t * mvfderiv I f x v) := by
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := f.contMDiff.mdifferentiableAt hn
  have he : ⇑(expMul f t) = fun y ↦ Real.exp (t • f y) := funext fun y ↦ expMul_apply f t y
  rw [he, mvfderiv_exp (g := fun y ↦ t • f y) (hf.const_smul t), mvfderiv_const_smul hf t,
    smul_apply, smul_apply, smul_eq_mul]
  -- The remaining `•` is that of `ℝ` on a tangent space of `ℝ`, which is multiplication.
  exact congrArg (Real.exp (t * f x) * ·) (smul_eq_mul _ _)

/-- `e^{t f} + d(e^{t f})(v) = e^{t f} (1 + t df(v))` at every point. -/
theorem expMul_add_mvfderiv_expMul (f : C^n⟮I, M; ℝ⟯) (hn : n ≠ 0) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    expMul f t x + mvfderiv I (expMul f t) x v =
      Real.exp (t * f x) * (1 + t * mvfderiv I f x v) := by
  rw [expMul_apply, mvfderiv_expMul_apply f hn]
  ring

end ContMDiffMap

end
