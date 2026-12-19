/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Algebra.BigOperators.Module
import SymplecticGeometry.Geometry.Manifold.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Perturbations below or above a critical level keep its stable and unstable sets

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold. Since `f`
decreases along the flow, an orbit that tends to a point `b` in forward time stays in
`{x | f b ≤ f x}`, and one that tends to `a` in backward time stays in `{x | f x ≤ f a}`. So a
second adapted pseudo-gradient that agrees with `X` on the first set, and near `b`, gives `b` the
same stable set; and one that agrees with `X` on the second set, and near `a`, gives `a` the same
unstable set.

This applies to the perturbations `X₀ + ∑ i, s i • Y i` of
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Basic`, whose fields
`Y i` vanish outside a closed set `K`: if `K` lies below the level of `b`, the stable set of `b`
does not change, and if `K` lies above the level of `a`, the unstable set of `a` does not change.
On a vector space, Tau Ceti proves the analogues for perturbations of the function instead of
the field, `TauCeti.unstableSet_perturb_eq` and `TauCeti.stableSet_perturb_eq`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn`: two adapted pseudo-gradients that agree
  on `{x | f b ≤ f x}` and near `b` give `b` the same stable set.
* `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`: for Morse functions, two adapted
  pseudo-gradients that agree on `{x | f x ≤ f a}` and near `a` give `a` the same unstable set.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq`: the case of the perturbation
  `X₀ + ∑ i, s i • Y i` supported in a closed set `K ⊆ {x | f x < f b}`, respectively
  `K ⊆ {x | f a < f x}`.

## Implementation notes

The stable-set statement is `TauCeti.stableSet_globalFlow_eq_of_eqOn` for the global flows of the
two fields (`TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow`), with the bound on `f` along
the stable set from `Flow.le_of_mem_stableSet_of_antitone`. The unstable-set statement is the
stable-set statement for the reversed fields `-X`, adapted to `-f`
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_stableSet_neg`); this is why it asks for the
functions to be Morse.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f g : M → ℝ} {X X' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Stable sets of adapted pseudo-gradients that agree above a level.** Let `X` be adapted to
`f` and `X'` adapted to some function. If `X' = X` on `{x | f b ≤ f x}` and near `b`, then the
stable set of `b` for the flow of `X'` is that for the flow of `X`. -/
theorem stableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {b : M} (hXX' : EqOn X' X {x | f b ≤ f x})
    (hb : X' =ᶠ[𝓝 b] X) :
    hX'.flow.stableSet b = hX.flow.stableSet b := by
  have hsub : EqOn X' X (hX.flow.stableSet b) := fun y hy ↦ hXX' <|
    Flow.le_of_mem_stableSet_of_antitone hy hX.mdifferentiable.continuous.continuousAt
      (hX.antitone_flow y)
  rw [hX.flow_eq_globalFlow] at hsub ⊢
  rw [hX'.flow_eq_globalFlow]
  exact stableSet_globalFlow_eq_of_eqOn _ _ _ _ hsub hb

/-- **Unstable sets of adapted pseudo-gradients that agree below a level.** Let `X` be adapted to
a Morse function `f` and `X'` adapted to a Morse function `g`. If `X' = X` on `{x | f x ≤ f a}`
and near `a`, then the unstable set of `a` for the flow of `X'` is that for the flow of `X`. -/
theorem unstableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X) (hf : IsMorse 𝓘(ℝ, E) f)
    (hX' : IsAdaptedPseudoGradient g X') (hg : IsMorse 𝓘(ℝ, E) g) {a : M}
    (hXX' : EqOn X' X {x | f x ≤ f a}) (ha : X' =ᶠ[𝓝 a] X) :
    hX'.flow.unstableSet a = hX.flow.unstableSet a := by
  rw [hX'.unstableSet_eq_stableSet_neg hg, hX.unstableSet_eq_stableSet_neg hf]
  refine (hX.neg hf).stableSet_eq_of_eqOn (hX'.neg hg)
    (fun x hx ↦ by rw [Pi.neg_apply, Pi.neg_apply, hXX' (neg_le_neg_iff.1 hx)])
    (ha.mono fun x hx ↦ by rw [Pi.neg_apply, Pi.neg_apply, hx])

variable {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x} {K : Set M} {s : ι → ℝ}

/-- **Perturbations below a level keep the stable set.** Let `X₀` be adapted to `f`, and let the
fields `Y i` vanish outside a closed set `K ⊆ {x | f x < f b}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), it gives `b` the same stable set as `X₀`. -/
theorem stableSet_add_sum_smul_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hK : IsClosed K)
    (hYK : ∀ i, ∀ x ∉ K, Y i x = 0) {b : M} (hKb : K ⊆ {x | f x < f b}) :
    hX.flow.stableSet b = hX₀.flow.stableSet b := by
  have hXK := Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s
  refine hX₀.stableSet_eq_of_eqOn hX (fun x (hx : f b ≤ f x) ↦ hXK fun hxK ↦ ?_)
    (hXK.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun hbK ↦ lt_irrefl (f b) (hKb hbK)))
  exact hx.not_gt (hKb hxK)

/-- **Perturbations above a level keep the unstable set.** Let `X₀` be adapted to a Morse
function `f`, and let the fields `Y i` vanish outside a closed set `K ⊆ {x | f a < f x}`. If
`X₀ + ∑ i, s i • Y i` is again a pseudo-gradient adapted to a Morse function, it gives `a` the
same unstable set as `X₀`. -/
theorem unstableSet_add_sum_smul_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f) (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i))
    (hg : IsMorse 𝓘(ℝ, E) g) (hK : IsClosed K) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0) {a : M}
    (hKa : K ⊆ {x | f a < f x}) :
    hX.flow.unstableSet a = hX₀.flow.unstableSet a := by
  have hXK := Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s
  refine hX₀.unstableSet_eq_of_eqOn hf hX hg (fun x (hx : f x ≤ f a) ↦ hXK fun hxK ↦ ?_)
    (hXK.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun haK ↦ lt_irrefl (f a) (hKa haK)))
  exact hx.not_gt (hKa hxK)

end IsAdaptedPseudoGradient

end TauCeti

end
