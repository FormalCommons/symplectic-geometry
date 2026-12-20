/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# The implicit function theorem with a topological parameter

Let `P` be a topological space, `E` a Banach space and `G` a normed space over `ℝ` or `ℂ`, and
let `f : P × E → G` vanish at `(p₀, x₀)`. Suppose that near `(p₀, x₀)` every slice
`x ↦ f (p, x)` has a derivative `f' (p, x)`, that `f' : P × E → (E →L[𝕜] G)` is continuous at
`(p₀, x₀)` with `f' (p₀, x₀)` invertible, and that `p ↦ f (p, x)` is continuous near `(p₀, x₀)`.
No differentiability in `p` is assumed, and `P` carries no linear or metric structure. Then on a
small closed ball `closedBall x₀ r` and for `p` in a small open neighbourhood `V` of `p₀`, the
equation `f (p, x) = 0` has exactly one solution `x = ζ p` in the ball, `ζ p₀ = x₀`, and `ζ` is
continuous on `V` (`SymplecticGeometry.exists_continuousOn_zero_continuation`). Every
sufficiently small radius `r` serves, and `V` can be taken inside any given neighbourhood of `p₀`.

The proof is the contraction argument of the implicit function theorem
[Dieudonne1960, (10.2.1)]. On a ball where `f' (p, x)` stays within `(2 C)⁻¹` of
`A = f' (p₀, x₀)`, `C` bounding `‖A⁻¹‖`, the mean value inequality
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`) shows that each slice approximates `A`,
so it has a unique zero in the ball once it is small at the centre (Tau Ceti's
`ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`). The same approximation gives, by Tau
Ceti's `ApproximatesLinearOn.one_sub_mul_norm_sub_le`, the estimate
`‖ζ p - ζ p₁‖ ≤ 2 C ‖f (p, ζ p₁)‖`, which tends to `0` as `p → p₁` by the continuity of
`f (·, ζ p₁)`; this is the a posteriori estimate by which Tau Ceti's
`TauCeti.continuousOn_of_forall_contractingWith` proves the continuity of the fixed points of a
uniformly contracting family. The smooth implicit function theorems of Mathlib
(`ContDiffAt.implicitFunction`) and Tau Ceti (`ContDiffAt.exists_contDiffAt_zero_continuation`)
need a normed space of parameters and joint differentiability.

## Main results

* `SymplecticGeometry.exists_continuousOn_zero_continuation`: existence, uniqueness in a closed
  ball, and continuity of the solution of `f (p, x) = 0` near `(p₀, x₀)`.

## References

* [J. Dieudonné, *Foundations of Modern Analysis*][Dieudonne1960], Chapter X, (10.2.1).
-/

public section

open Filter Metric Set Topology
open scoped NNReal Pointwise

namespace SymplecticGeometry

variable {𝕜 P E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The implicit function theorem with a topological parameter.** Let `P` be a topological
space and `f : P × E → G` with `f (p₀, x₀) = 0`. Suppose that near `(p₀, x₀)` the slice
`x ↦ f (p, x)` has derivative `f' (p, x)` at `x` and `p ↦ f (p, x)` is continuous at `p`, and
that `f'` is continuous at `(p₀, x₀)` with `f' (p₀, x₀)` invertible.

Then for every small enough `r > 0` and every neighbourhood `U` of `p₀` there are an open
neighbourhood `V ⊆ U` of `p₀` and a map `ζ : P → E`, continuous on `V`, with `ζ p₀ = x₀`, such
that for `p ∈ V` the point `ζ p` is the only `x ∈ closedBall x₀ r` with `f (p, x) = 0`.

Dieudonné [Dieudonne1960, (10.2.1)] proves the theorem for `f` continuously differentiable on an
open subset of a product of two Banach spaces, and also gives the derivative of the solution and
its uniqueness among continuous solutions on connected neighbourhoods. Here the parameters form
any topological space, `f` need only be continuous in `p` and `f'` only continuous at `(p₀, x₀)`,
the solution is unique among the points of a ball, and nothing is said about its derivative. -/
theorem exists_continuousOn_zero_continuation {f : P × E → G} {f' : P × E → E →L[𝕜] G}
    {p₀ : P} {x₀ : E} (hf₀ : f (p₀, x₀) = 0)
    (hf : ∀ᶠ q in 𝓝 (p₀, x₀), HasFDerivAt (fun x ↦ f (q.1, x)) (f' q) q.2)
    (hfc : ∀ᶠ q in 𝓝 (p₀, x₀), ContinuousAt (fun p ↦ f (p, q.2)) q.1)
    (hf' : ContinuousAt f' (p₀, x₀)) (hinv : (f' (p₀, x₀)).IsInvertible) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ ζ : P → E, ζ p₀ = x₀ ∧ ContinuousOn ζ V ∧ ∀ p ∈ V, ζ p ∈ closedBall x₀ r ∧
        f (p, ζ p) = 0 ∧ ∀ x ∈ closedBall x₀ r, f (p, x) = 0 → x = ζ p := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨L, hL⟩ := hinv
  -- `C` bounds the inverse of `A = f' (p₀, x₀)`, and `κ = (2 C)⁻¹` is the admissible distance of
  -- the derivatives from `A`.
  set C : ℝ := ‖(L.symm : G →L[𝕜] E)‖ + 1
  have hC : 0 < C := by positivity
  have hLsymm : ‖(L.symm : G →L[𝕜] E)‖ ≤ C := le_add_of_nonneg_right zero_le_one
  set κ : ℝ≥0 := (2 * C)⁻¹.toNNReal
  have hκC : (κ : ℝ) = (2 * C)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hκ : C * κ = 1 / 2 := by
    rw [hκC]
    field_simp
  have hclose : ∀ᶠ q in 𝓝 (p₀, x₀), ‖f' q - L‖₊ ≤ κ := by
    have hκ0 : (0 : ℝ) < κ := by rw [hκC]; positivity
    filter_upwards [hf'.eventually (closedBall_mem_nhds (f' (p₀, x₀)) hκ0)] with q hq
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← dist_eq_norm, hL]
    exact hq
  obtain ⟨pa, hpa, pb, hpb, hgood⟩ := eventually_prod_iff.1
    (nhds_prod_eq (x := p₀) (y := x₀) ▸ (hf.and (hfc.and hclose)))
  obtain ⟨r₀, hr₀, hr₀b⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr U hU
  have hball : ∀ x ∈ closedBall x₀ r, pb x := fun x hx ↦
    hr₀b x (lt_of_le_of_lt (mem_closedBall.1 hx) hr.2)
  -- For `p` near `p₀`, the slice `f (p, ·)` approximates `A` on the closed ball.
  have happrox : ∀ p, pa p →
      ApproximatesLinearOn (fun x ↦ f (p, x)) (L : E →L[𝕜] G) (closedBall x₀ r) κ :=
    fun p hp x hx y hy ↦ (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun x ↦ f (p, x))
      (fun z hz ↦ (hgood hp (hball z hz)).1.hasFDerivWithinAt)
      (fun z hz ↦ by exact_mod_cast (hgood hp (hball z hz)).2.2) hy hx
  -- The set of parameters at which the centre is small enough.
  have hsmall : {p | 2 * C * ‖f (p, x₀)‖ < r} ∈ 𝓝 p₀ := by
    have hcont : ContinuousAt (fun p ↦ 2 * C * ‖f (p, x₀)‖) p₀ :=
      continuousAt_const.mul (hgood (mem_of_mem_nhds hpa) (mem_of_mem_nhds hpb)).2.1.norm
    exact hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa [hf₀] using hr.1))
  obtain ⟨V, hVsub, hV, hp₀V⟩ := mem_nhds_iff.1 (inter_mem hU (inter_mem hpa hsmall))
  have hVa : ∀ p ∈ V, pa p := fun p hp ↦ (hVsub hp).2.1
  -- A unique zero in the ball for each `p ∈ V`.
  have hzero : ∀ p, ∃ z : E, p ∈ V → z ∈ closedBall x₀ r ∧ f (p, z) = 0 ∧
      ∀ x ∈ closedBall x₀ r, f (p, x) = 0 → x = z := by
    intro p
    by_cases hp : p ∈ V
    · obtain ⟨z, hz, hfz, huniq⟩ := (happrox p (hVa p hp)).exists_eq_zero_of_two_mul_norm_le
        hLsymm (by rw [mul_assoc, hκ]; norm_num) (hVsub hp).2.2.le
      exact ⟨z, fun _ ↦ ⟨closedBall_subset_closedBall (hVsub hp).2.2.le hz, hfz, huniq⟩⟩
    · exact ⟨x₀, fun h ↦ absurd h hp⟩
  choose ζ hζ using hzero
  -- The a posteriori estimate `‖x - ζ p‖ ≤ 2 C ‖f (p, x)‖` on the ball.
  -- Tau Ceti's absorption estimate, with no auxiliary map.
  have hest : ∀ p ∈ V, ∀ x ∈ closedBall x₀ r, ‖x - ζ p‖ ≤ 2 * C * ‖f (p, x)‖ := by
    intro p hp x hx
    obtain ⟨hζr, hfζ, -⟩ := hζ p hp
    have hbound : ∀ z ∈ closedBall x₀ r - closedBall x₀ r,
        ‖z‖ ≤ C * ‖(L : E →L[𝕜] G) z‖ + ‖(0 : E →+ E) z‖ := fun z _ ↦ by
      calc ‖z‖ = ‖(L.symm : G →L[𝕜] E) ((L : E →L[𝕜] G) z)‖ := by simp
        _ ≤ ‖(L.symm : G →L[𝕜] E)‖ * ‖(L : E →L[𝕜] G) z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖(L : E →L[𝕜] G) z‖ := by gcongr
        _ = C * ‖(L : E →L[𝕜] G) z‖ + ‖(0 : E →+ E) z‖ := by simp
    have h := (happrox p (hVa p hp)).one_sub_mul_norm_sub_le hC.le hbound hx hζr
    simp only [hfζ, sub_zero, AddMonoidHom.zero_apply, norm_zero, add_zero, hκ] at h
    linarith
  refine ⟨V, hV, hp₀V, fun p hp ↦ (hVsub hp).1, ζ, ?_, ?_, fun p hp ↦ hζ p hp⟩
  · exact ((hζ p₀ hp₀V).2.2 x₀ (mem_closedBall_self hr.1.le) hf₀).symm
  · refine fun p₁ hp₁ ↦ (ContinuousAt.continuousWithinAt ?_)
    obtain ⟨hζr, hfζ, -⟩ := hζ p₁ hp₁
    have hlim : Tendsto (fun p ↦ 2 * C * ‖f (p, ζ p₁)‖) (𝓝 p₁) (𝓝 0) := by
      simpa [hfζ] using
        ((hgood (hVa p₁ hp₁) (hball _ hζr)).2.1.norm.const_mul (2 * C)).tendsto
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hlim)
    filter_upwards [hV.mem_nhds hp₁] with p hp
    rw [dist_comm, dist_eq_norm]
    exact hest p hp _ hζr

end SymplecticGeometry

end
