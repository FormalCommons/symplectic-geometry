/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Algebra.BigOperators.Module
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.InvariantSets

/-!
# Perturbations below or above a critical level keep its stable and unstable sets

Two adapted pseudo-gradients that agree above the level of a point `b`, and near `b`, give `b`
the same stable set, and two that agree below the level of a point `a`, and near `a`, give `a` the
same unstable set (`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.InvariantSets`).

This applies to the perturbations `X₀ + ∑ i, s i • Y i` of
`SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Basic`, whose fields
`Y i` vanish outside a closed set `K`: if `K` lies below the level of `b`, the stable set of `b`
does not change, and if `K` lies above the level of `a`, the unstable set of `a` does not change.
On a vector space, Tau Ceti proves the analogues for perturbations of the function instead of
the field, `TauCeti.unstableSet_perturb_eq` and `TauCeti.stableSet_perturb_eq`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq`: the case of the perturbation
  `X₀ + ∑ i, s i • Y i` supported in a closed set `K ⊆ {x | f x < f b}`, respectively
  `K ⊆ {x | f a < f x}`.

## Implementation notes

The perturbed field agrees with `X₀` off `K` (`Pi.eqOn_add_sum_smul_compl`), and the level
condition on `K` keeps the superlevel set of `b`, or the sublevel set of `a`, off `K`, so both
results are `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`.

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
  [CompactSpace M] [T2Space M] {f g : M → ℝ}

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

/-- **Perturbations above a level keep the unstable set.** Let `X₀` be adapted to `f`, and let
the fields `Y i` vanish outside a closed set `K ⊆ {x | f a < f x}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), it gives `a` the same unstable set as
`X₀`. -/
theorem unstableSet_add_sum_smul_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hK : IsClosed K)
    (hYK : ∀ i, ∀ x ∉ K, Y i x = 0) {a : M} (hKa : K ⊆ {x | f a < f x}) :
    hX.flow.unstableSet a = hX₀.flow.unstableSet a := by
  have hXK := Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s
  refine hX₀.unstableSet_eq_of_eqOn hX (fun x (hx : f x ≤ f a) ↦ hXK fun hxK ↦ ?_)
    (hXK.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun haK ↦ lt_irrefl (f a) (hKa haK)))
  exact hx.not_gt (hKa hxK)

end IsAdaptedPseudoGradient

end TauCeti

end
