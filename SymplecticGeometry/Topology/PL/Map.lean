/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.PL.Map
import TauCeti.Topology.PL.Product

/-!
# Sums and differences of piecewise-linear maps

Tau Ceti's predicate `TauCeti.IsPLOn` is closed under pairing (`TauCeti.IsPLOn.prodMk`) and
under composition with continuous affine maps. Composing a pair with addition or subtraction of
the target shows that the pointwise sum and difference of two maps piecewise linear on a set are
piecewise linear on it.

## Main results

* `TauCeti.IsPLOn.add`, `TauCeti.IsPLOn.sub`: the sum and the difference of two maps piecewise
  linear on `s` are piecewise linear on `s`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 1
-/

public section

open Set

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f g : E → F} {s : Set E}

/-- The pointwise sum of two maps piecewise linear on `s` is piecewise linear on `s`. -/
theorem IsPLOn.add [ContinuousAdd F] (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (fun x => f x + g x) s :=
  ((isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F F +
      ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap univ).comp (hf.prodMk hg)
    fun _ _ => mem_univ _).congr fun _ _ => by simp

/-- The pointwise difference of two maps piecewise linear on `s` is piecewise linear on `s`. -/
theorem IsPLOn.sub [IsTopologicalAddGroup F] (hf : IsPLOn f s) (hg : IsPLOn g s) :
    IsPLOn (fun x => f x - g x) s :=
  ((isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F F -
      ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap univ).comp (hf.prodMk hg)
    fun _ _ => mem_univ _).congr fun _ _ => by simp

end TauCeti

end
