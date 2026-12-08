/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Monotonicity along integral curves, and levels met at most once

First, a monotonicity criterion: if `f` is differentiable along an integral curve `γ` of `v` on a
convex set of times, and `df(v) ≥ 0` along `γ` at the interior times, then `f ∘ γ` is monotone
there (`IsMIntegralCurveOn.monotoneOn_comp`).

Then two results on how an integral curve `γ` of a vector field `v`, defined for all times, meets a
level `{f = c}` of a real function `f`.

If `f` decreases along `γ` (weakly), and is differentiable and transverse to `v` wherever `γ`
meets the level, then `γ` meets it at most once
(`IsMIntegralCurve.subsingleton_setOfPred_apply_eq`): two meetings would make `f` constant along
`γ` between them, so `df(v)` would vanish at a meeting point, by Tau Ceti's
`IsMIntegralCurveAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`.

If instead `df(v) > 0` at the points of `γ` on the level, and off it only the continuity of
`f ∘ γ` is known, then `γ` crosses the level only from `{f < c}` to `{f > c}`, hence at most once
(`IsMIntegralCurve.subsingleton_setOfPred_apply_eq_of_mvfderiv_pos`). The crossing statements
`IsMIntegralCurve.lt_apply_of_le_apply` and `IsMIntegralCurve.apply_lt_of_apply_le` are Tau
Ceti's `IsMIntegralCurveOn.lt_apply_of_le_apply` and `IsMIntegralCurveOn.apply_lt_of_apply_le`
on the set of all times.

## Main results

* `IsMIntegralCurve.subsingleton_setOfPred_apply_eq`: an integral curve along which `f` is antitone
  meets a level transverse to it at most once.
* `IsMIntegralCurve.lt_apply_of_le_apply`, `IsMIntegralCurve.apply_lt_of_apply_le`: an integral
  curve crosses a level on which `df(v) > 0` only upwards.
* `IsMIntegralCurve.subsingleton_setOfPred_apply_eq_of_mvfderiv_pos`: so it meets that level at most
  once.
* `IsMIntegralCurveOn.monotoneOn_comp`: `f` increases weakly along an integral curve on a convex
  set of times when `df(v) ≥ 0` along it. This is the weak, increasing form of Tau Ceti's
  `IsMIntegralCurveOn.strictAntiOn_comp`, and its proof follows that one.
* `IsMIntegralCurveOn.strictMonoOn_comp`: `f` increases strictly along an integral curve on a
  convex set of times when `df(v) > 0` along it. This is Tau Ceti's
  `IsMIntegralCurveOn.strictAntiOn_comp` applied to `-f`; no differentiability hypothesis is
  needed, since `df(v) ≠ 0` forces `f` to be differentiable.
-/

public section

open Filter
open scoped Manifold Topology

namespace IsMIntegralCurve

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {f : M → ℝ} {c : ℝ}

/-- **A transverse level is met at most once along an antitone orbit.** Let `γ` be an integral
curve of `v` with `f ∘ γ` antitone, and let `f` be differentiable with `df(v) ≠ 0` at each point
of `γ` on the level `{f = c}`. Then `γ` meets that level at most once. -/
theorem subsingleton_setOfPred_apply_eq (hγ : IsMIntegralCurve γ v) (hanti : Antitone (f ∘ γ))
    (hc : ∀ t, f (γ t) = c → MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧
      mvfderiv I f (γ t) (v (γ t)) ≠ 0) :
    {t | f (γ t) = c}.Subsingleton := by
  intro s hs t ht
  by_contra hne
  wlog hst : s < t generalizing s t
  · exact this ht hs (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hst) (Ne.symm hne))
  -- Between the two meetings `f ∘ γ` is constant, so its derivative vanishes on the level.
  have hconst : f ∘ γ =ᶠ[𝓝 ((s + t) / 2)] fun _ ↦ c := by
    filter_upwards [Ioo_mem_nhds (show s < (s + t) / 2 by linarith)
      (show (s + t) / 2 < t by linarith)] with u hu
    exact le_antisymm (hs ▸ hanti hu.1.le) (ht ▸ hanti hu.2.le)
  have hmid := hc _ hconst.eq_of_nhds
  exact hmid.2 ((hγ.isMIntegralCurveAt _).mfderiv_apply_eq_zero_of_eventuallyEq_const hmid.1
    hconst)

/-- **An integral curve crosses an upward level only upwards.** Let `γ` be an integral curve of
`v` with `f ∘ γ` continuous, and let `f` be differentiable with `df(v) > 0` at every point of `γ`
on the level `{f = c}`. If `c ≤ f (γ s)`, then `c < f (γ t)` for every `t > s`. -/
theorem lt_apply_of_le_apply (hγ : IsMIntegralCurve γ v) (hf : Continuous (f ∘ γ))
    (hvf : ∀ t, f (γ t) = c → MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧
      0 < mvfderiv I f (γ t) (v (γ t)))
    {s t : ℝ} (hs : c ≤ f (γ s)) (hst : s < t) : c < f (γ t) :=
  (hγ.isMIntegralCurveOn Set.univ).lt_apply_of_le_apply isOpen_univ (Set.subset_univ _)
    hf.continuousOn (fun u _ ↦ hvf u) hs ⟨hst, le_rfl⟩

/-- **An integral curve crosses an upward level only upwards, looking backwards.** Let `γ` be an
integral curve of `v` with `f ∘ γ` continuous, and let `f` be differentiable with `df(v) > 0` at
every point of `γ` on the level `{f = c}`. If `f (γ t) ≤ c`, then `f (γ s) < c` for every
`s < t`. -/
theorem apply_lt_of_apply_le (hγ : IsMIntegralCurve γ v) (hf : Continuous (f ∘ γ))
    (hvf : ∀ t, f (γ t) = c → MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧
      0 < mvfderiv I f (γ t) (v (γ t)))
    {s t : ℝ} (ht : f (γ t) ≤ c) (hst : s < t) : f (γ s) < c :=
  (hγ.isMIntegralCurveOn Set.univ).apply_lt_of_apply_le isOpen_univ (Set.subset_univ _)
    hf.continuousOn (fun u _ ↦ hvf u) ht ⟨le_rfl, hst⟩

/-- **An upward level is met at most once.** Let `γ` be an integral curve of `v` with `f ∘ γ`
continuous, and let `f` be differentiable with `df(v) > 0` at every point of `γ` on the level
`{f = c}`. Then `γ` meets that level at most once. Off the level, only the continuity of `f ∘ γ`
is assumed. -/
theorem subsingleton_setOfPred_apply_eq_of_mvfderiv_pos (hγ : IsMIntegralCurve γ v)
    (hf : Continuous (f ∘ γ))
    (hvf : ∀ t, f (γ t) = c → MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧
      0 < mvfderiv I f (γ t) (v (γ t))) :
    {t | f (γ t) = c}.Subsingleton := by
  intro s (hs : f (γ s) = c) t (ht : f (γ t) = c)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact (hγ.lt_apply_of_le_apply hf hvf hs.ge hst).ne' ht
  · exact (hγ.lt_apply_of_le_apply hf hvf ht.ge hts).ne' hs

end IsMIntegralCurve

namespace IsMIntegralCurveOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {f : M → ℝ} {s : Set ℝ}

/-- **Weak increase along an integral curve on a set of times.** If `f` is differentiable along
an integral curve `γ` of `v` on a convex set of times `s`, such as `[0, ∞)`, and `df(v) ≥ 0` at
the points of `γ` at interior times of `s`, then `f ∘ γ` is monotone on `s`. -/
theorem monotoneOn_comp (hγ : IsMIntegralCurveOn γ v s) (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t ∈ interior s, 0 ≤ mvfderiv I f (γ t) (v (γ t))) : MonotoneOn (f ∘ γ) s := by
  have hd (t : ℝ) (ht : t ∈ s) := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hf t ht) (hγ t ht)
  have hd' (t : ℝ) (ht : t ∈ interior s) :=
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  refine monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd' t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hd' t ht).deriv]
  exact hvf t ht

/-- **Strict increase along an integral curve on a set of times.** If `df(v) > 0` at the points
of an integral curve `γ` of `v` on a convex set of times `s`, then `f ∘ γ` is strictly monotone
on `s`. -/
theorem strictMonoOn_comp (hγ : IsMIntegralCurveOn γ v s) (hs : Convex ℝ s)
    (hvf : ∀ t ∈ s, 0 < mvfderiv I f (γ t) (v (γ t))) : StrictMonoOn (f ∘ γ) s := by
  -- Tau Ceti states the decreasing case; apply it to `-f`.
  have hneg := hγ.strictAntiOn_comp (f := -f) hs
    (fun t ht ↦ (TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (hvf t ht).ne').neg)
    fun t ht ↦ by
      rw [mvfderiv_neg, neg_apply, neg_lt_zero]
      exact hvf t (interior_subset ht)
  exact fun a ha b hb hab ↦ neg_lt_neg_iff.1 (hneg ha hb hab)

end IsMIntegralCurveOn

end
