/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Flow.Stable
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Pseudo-gradients that agree above or below a critical level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold. Since `f`
decreases along the flow, an orbit that tends to a point `b` in forward time stays in
`{x | f b ≤ f x}`, and one that tends to `a` in backward time stays in `{x | f x ≤ f a}`. So a
second adapted pseudo-gradient that agrees with `X` on the first set, and near `b`, gives `b` the
same stable set; and one that agrees with `X` on the second set, and near `a`, gives `a` the same
unstable set. Neither function needs to be Morse: the statements hold for pseudo-gradients adapted
in the Morse–Bott sense, and follow for adapted pseudo-gradients.

## Main results

* `TauCeti.IsBottAdaptedPseudoGradient.stableSet_eq_of_eqOn` and
  `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn`: two adapted pseudo-gradients that agree
  on `{x | f b ≤ f x}` and near `b` give `b` the same stable set.
* `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_eq_of_eqOn` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`: two adapted pseudo-gradients that agree
  on `{x | f x ≤ f a}` and near `a` give `a` the same unstable set.

## Implementation notes

The stable-set statement is `TauCeti.stableSet_globalFlow_eq_of_eqOn` for the global flows of the
two fields, with the bound on `f` along the stable set from
`Flow.le_of_mem_stableSet_of_antitone`. The unstable-set statement is the stable-set statement for
the fields `-X`, adapted to `-f`, whose flows are the reversed flows
(`TauCeti.IsBottAdaptedPseudoGradient.neg_flow`, `Flow.stableSet_reverse`). The statements
for adapted pseudo-gradients go through
`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient_flow`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f g : M → ℝ} {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsBottAdaptedPseudoGradient

/-- **Stable sets of adapted pseudo-gradients that agree above a level.** Let `X` be adapted to
`f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | f b ≤ f x}` and near `b`, then the stable set of `b` for the flow of `X'` is that for the
flow of `X`. -/
theorem stableSet_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {b : M} (hXX' : EqOn X' X {x | f b ≤ f x})
    (hb : X' =ᶠ[𝓝 b] X) :
    hX'.flow.stableSet b = hX.flow.stableSet b := by
  have hsub : EqOn X' X (hX.flow.stableSet b) := fun y hy ↦ hXX' <|
    Flow.le_of_mem_stableSet_of_antitone hy hX.mdifferentiable.continuous.continuousAt
      (hX.antitone_flow y)
  -- The flow of a Morse–Bott adapted pseudo-gradient is the global flow of its field.
  have hglob {h : M → ℝ} {Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hZ : IsBottAdaptedPseudoGradient h Z) :
      hZ.flow = globalFlow Z (hZ.contMDiff.of_le (by simp)) hZ.isCompleteVectorField :=
    Flow.ext fun t y ↦ by rw [hZ.flow_apply, globalFlow_apply]
  rw [hglob hX] at hsub ⊢
  rw [hglob hX']
  exact stableSet_globalFlow_eq_of_eqOn _ _ _ _ hsub hb

/-- **Unstable sets of adapted pseudo-gradients that agree below a level.** Let `X` be adapted to
`f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | f x ≤ f a}` and near `a`, then the unstable set of `a` for the flow of `X'` is that for the
flow of `X`. -/
theorem unstableSet_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {a : M} (hXX' : EqOn X' X {x | f x ≤ f a})
    (ha : X' =ᶠ[𝓝 a] X) :
    hX'.flow.unstableSet a = hX.flow.unstableSet a := by
  rw [← Flow.stableSet_reverse, ← Flow.stableSet_reverse, ← hX'.neg_flow, ← hX.neg_flow]
  exact hX.neg.stableSet_eq_of_eqOn hX'.neg
    (fun x hx ↦ by rw [Pi.neg_apply, Pi.neg_apply, hXX' (neg_le_neg_iff.1 hx)])
    (ha.mono fun x hx ↦ by rw [Pi.neg_apply, Pi.neg_apply, hx])

end IsBottAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

/-- **Stable sets of adapted pseudo-gradients that agree above a level.** Let `X` be adapted to
`f` and `X'` adapted to some function. If `X' = X` on `{x | f b ≤ f x}` and near `b`, then the
stable set of `b` for the flow of `X'` is that for the flow of `X`. -/
theorem stableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {b : M} (hXX' : EqOn X' X {x | f b ≤ f x})
    (hb : X' =ᶠ[𝓝 b] X) :
    hX'.flow.stableSet b = hX.flow.stableSet b := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.stableSet_eq_of_eqOn hX'.isBottAdaptedPseudoGradient hXX' hb

/-- **Unstable sets of adapted pseudo-gradients that agree below a level.** Let `X` be adapted to
`f` and `X'` adapted to some function. If `X' = X` on `{x | f x ≤ f a}` and near `a`, then the
unstable set of `a` for the flow of `X'` is that for the flow of `X`. -/
theorem unstableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {a : M} (hXX' : EqOn X' X {x | f x ≤ f a})
    (ha : X' =ᶠ[𝓝 a] X) :
    hX'.flow.unstableSet a = hX.flow.unstableSet a := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_eq_of_eqOn hX'.isBottAdaptedPseudoGradient hXX'
    ha

end IsAdaptedPseudoGradient

end TauCeti

end
