/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Smooth periodic functions of the argument, with values in a manifold

A `2π`-periodic map `g : ℝ → M` that is smooth gives a map `z ↦ g (arg z)` on `ℂ` that is smooth
away from the origin, although `arg` jumps across the negative real axis: near such a point,
`g (arg z) = g (arg (-z) + π)`, and `arg (-z)` is smooth there.

The proof is that of Tau Ceti's `ContDiff.contDiffAt_comp_arg`, which treats maps to a normed
space, for maps to a manifold.

The file also records how a `1`-periodic function reads on the circle through the normalized
argument `arg z / 2π`, the form in which a loop `ℝ → M` of period `1` meets such maps.

## Main results

* `contMDiffAt_comp_prodMk_arg`: a map of a parameter and the argument, `2π`-periodic in the
  argument, is smooth at a nonzero point where the parameter is smooth, if it is smooth at the
  parameter's value there for every argument.
* `ContMDiff.contMDiffAt_comp_prodMk_arg`: a smooth map of a parameter and the argument,
  `2π`-periodic in the argument, is smooth away from the origin wherever the parameter is.
* `ContMDiff.contMDiffAt_comp_arg`: a smooth `2π`-periodic map of the argument is smooth away
  from the origin.
* `Function.Periodic.apply_arg_circleExp_div`: a `1`-periodic function takes the same value at
  `t` and at `arg (exp (2πit)) / 2π`.
-/

public section

open Complex Function
open scoped Manifold ContDiff Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A map `G : F × ℝ → M`, `2π`-periodic in its second argument and smooth at `(r z, a)` for every
`a`, gives a map `w ↦ G (r w, arg w)` that is smooth at the nonzero complex number `z` if
`r : ℂ → F` is smooth at `z`. -/
theorem contMDiffAt_comp_prodMk_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {G : F × ℝ → M} (hper : ∀ p a, G (p, a + 2 * π) = G (p, a)) {r : ℂ → F}
    {z : ℂ} (hG : ∀ a, ContMDiffAt 𝓘(ℝ, F × ℝ) I n G (r z, a)) (hr : ContDiffAt ℝ n r z)
    (hz : z ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) I n (fun w ↦ G (r w, arg w)) z := by
  rcases mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact (hG _).comp z (hr.prodMk (contDiffAt_arg h)).contMDiffAt
  · have h' : ContDiffAt ℝ n (fun w : ℂ ↦ (r w, arg (-w) + π)) z :=
      hr.prodMk (((contDiffAt_arg h).comp z contDiff_neg.contDiffAt).add contDiffAt_const)
    refine ((hG _).comp z h'.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact Periodic.apply_arg_eq_apply_arg_neg_add_pi (g := fun a ↦ G (r w, a)) (hper _) hw

/-- A smooth map `G : F × ℝ → M`, `2π`-periodic in its second argument, gives a map
`w ↦ G (r w, arg w)` that is smooth at every nonzero complex number `z` at which `r : ℂ → F` is
smooth. -/
theorem ContMDiff.contMDiffAt_comp_prodMk_arg {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {G : F × ℝ → M} (hG : ContMDiff 𝓘(ℝ, F × ℝ) I n G)
    (hper : ∀ p a, G (p, a + 2 * π) = G (p, a)) {r : ℂ → F} {z : ℂ} (hr : ContDiffAt ℝ n r z)
    (hz : z ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) I n (fun w ↦ G (r w, arg w)) z :=
  _root_.contMDiffAt_comp_prodMk_arg hper (fun _ ↦ hG.contMDiffAt) hr hz

/-- A smooth `2π`-periodic map `g` from `ℝ` to a manifold gives a map `w ↦ g (arg w)` that is
smooth at every nonzero complex number. -/
theorem ContMDiff.contMDiffAt_comp_arg {n : WithTop ℕ∞} {g : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ) I n g) (hper : Periodic g (2 * π)) {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) I n (fun w ↦ g (arg w)) z :=
  ContMDiff.contMDiffAt_comp_prodMk_arg (G := fun q : ℝ × ℝ ↦ g q.2) (r := fun _ ↦ (0 : ℝ))
    (hg.comp contDiff_snd.contMDiff) (fun _ ↦ hper) contDiffAt_const hz

/-- A `1`-periodic function `g` on `ℝ` takes the same value at `t` and at the normalized argument
`arg (exp (2πit)) / 2π` of the point `exp (2πit)` of the circle. -/
theorem Function.Periodic.apply_arg_circleExp_div {α : Type*} {g : ℝ → α} (h : Periodic g 1)
    (t : ℝ) : g (arg (Circle.exp (2 * π * t)) / (2 * π)) = g t := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have h' : Periodic (fun a ↦ g (a / (2 * π))) (2 * π) := by
    simpa only [one_mul] using h.div_const (2 * π)
  rw [Circle.coe_exp, arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, h'.sub_zsmul_eq,
    mul_div_cancel_left₀ _ hπ]

end
