/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primitives of functions on an open interval

Let `s ⊆ ℝ` be order-connected, `c ∈ s`, and `f : ℝ → E` a function into a complete real
normed space. This file studies the primitive `t ↦ ∫ u in c..t, f u` of `f` on `s`, where `f`
need not be continuous, or even defined in a useful way, outside `s`. For the derivative as a
function, `s` is moreover open (an open interval, possibly unbounded).

## Main results

* `ContinuousOn.integral_hasStrictDerivAt_of_ordConnected`: if `f` is continuous on `s`, the
  primitive has strict derivative `f t` at every `t` of which `s` is a neighbourhood.
* `ContinuousOn.eqOn_deriv_integral_of_ordConnected`: for open `s`, the derivative of the
  primitive is `f` on `s`.

These are the versions on an interval of Mathlib's `Continuous.integral_hasStrictDerivAt` and
`Continuous.deriv_integral`. The first one also contains Tau Ceti's
`ContinuousOn.integral_hasDerivAt_of_mem_Ioo`, the case `s = Icc a b`, `t ∈ Ioo a b`, and
Tau Ceti's `ContinuousOn.hasDerivAt_primitive`, with an ordinary derivative in place of a strict
one. For smoothness of the primitive, Tau Ceti's `ContDiffOn.contDiffOn_primitive` applies to any
order-connected `s`.
-/

public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E} {s : Set ℝ} {c t : ℝ}

/-- **FTC-1 on an order-connected set.** If `f` is continuous on an order-connected set `s`
containing `c`, and `s` is a neighbourhood of `t`, then `u ↦ ∫ x in c..u, f x` has strict
derivative `f t` at `t`. -/
theorem ContinuousOn.integral_hasStrictDerivAt_of_ordConnected (hf : ContinuousOn f s)
    (hs : s.OrdConnected) (hc : c ∈ s) (ht : s ∈ 𝓝 t) :
    HasStrictDerivAt (fun u ↦ ∫ x in c..u, f x) (f t) t :=
  intervalIntegral.integral_hasStrictDerivAt_right
    (hf.mono (hs.uIcc_subset hc (mem_of_mem_nhds ht))).intervalIntegrable
    ((hf.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t
      (mem_interior_iff_mem_nhds.2 ht))
    (hf.continuousAt ht)

/-- If `f` is continuous on an open order-connected set `s` and `c ∈ s`, then the derivative of
`u ↦ ∫ x in c..u, f x` is `f` on `s`. -/
theorem ContinuousOn.eqOn_deriv_integral_of_ordConnected (hf : ContinuousOn f s)
    (hs : IsOpen s) (hs' : s.OrdConnected) (hc : c ∈ s) :
    EqOn (deriv fun u ↦ ∫ x in c..u, f x) f s := fun _ ht ↦
  (hf.integral_hasStrictDerivAt_of_ordConnected hs' hc (hs.mem_nhds ht)).hasDerivAt.deriv

end
