/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Algebra.BigOperators.Module
import SymplecticGeometry.Geometry.Manifold.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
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

Where `K` lies above a level `c`, the two flows also agree on the forward orbits of the points
below `c`, which `X₀` keeps below `c`, so the two stable sets of any point meet `{x | f x < c}` in
the same set. Where `K` lies below `c`, the two flows agree on the backward orbits of the points
above `c`, and the two unstable sets meet `{x | c < f x}` in the same set. This is the case of a
perturbation supported in a slab `f ⁻¹' Ioo c₁ c₂`, with `c := c₁` for stable sets and `c := c₂`
for unstable sets.

On a vector space, Tau Ceti proves the analogues for perturbations of the function instead of
the field, `TauCeti.unstableSet_perturb_eq` and `TauCeti.stableSet_perturb_eq`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq`: the case of the perturbation
  `X₀ + ∑ i, s i • Y i` supported in a closed set `K ⊆ {x | f x < f b}`, respectively
  `K ⊆ {x | f a < f x}`.
* `TauCeti.IsAdaptedPseudoGradient.flow_add_sum_smul_apply_eq_of_lt` and
  `TauCeti.IsAdaptedPseudoGradient.flow_add_sum_smul_apply_eq_of_gt`: if `K ⊆ {x | c ≤ f x}`,
  the two flows agree at nonnegative times on the points of `{x | f x < c}`; if
  `K ⊆ {x | f x ≤ c}`, they agree at nonpositive times on the points of `{x | c < f x}`.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_inter_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_inter_eq`: the stable sets agree on
  `{x | f x < c}`, and the unstable sets on `{x | c < f x}`.

## Implementation notes

The perturbed field agrees with `X₀` off `K` (`Pi.eqOn_add_sum_smul_compl`), and the level
condition on `K` keeps the superlevel set of `b`, or the sublevel set of `a`, off `K`, so the first
two results are `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`.

For the comparisons on one side of a level, `f` is antitone along the flow of `X₀`
(`TauCeti.IsAdaptedPseudoGradient.antitone_flow`), so the forward orbit of a point below `c`, or
the backward orbit of a point above `c`, stays off `K`, where the two fields agree. That piece of
orbit is then one of the perturbed flow (`TauCeti.globalFlow_apply_eq_of_forall_eq`). Stable and
unstable sets depend only on forward and on backward orbits. This adapts the steps of Tau Ceti's
`TauCeti.negativeGradientFlow_perturb_apply_eq` and `TauCeti.mem_stableSet_perturb_iff`, for
negative gradients of perturbed functions on a vector space, to perturbed fields on a manifold.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Filter Set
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

/-- **Forward orbits below a level do not see the perturbation.** Let `X₀` be adapted to `f`, and
let the fields `Y i` vanish outside a set `K ⊆ {x | c ≤ f x}`. If `X₀ + ∑ i, s i • Y i` is again an
adapted pseudo-gradient (for some function), its flow agrees with that of `X₀` at every time
`t ≥ 0` at each point `x` with `f x < c`. -/
theorem flow_add_sum_smul_apply_eq_of_lt (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | c ≤ f x}) {x : M} (hx : f x < c) {t : ℝ} (ht : 0 ≤ t) :
    hX.flow t x = hX₀.flow t x := by
  have hXK := Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s
  have hlt (r : ℝ) (hr : r ∈ Ici 0) : f (hX₀.flow r x) < c :=
    ((hX₀.antitone_flow x) hr).trans_lt
      (by rwa [Flow.map_zero_apply] : f (hX₀.flow 0 x) < c)
  rw [hX₀.flow_eq_globalFlow] at hlt ⊢
  rw [hX.flow_eq_globalFlow]
  exact globalFlow_apply_eq_of_forall_eq _ _ _ _ isPreconnected_Ici self_mem_Ici
    (fun r hr ↦ hXK fun hK ↦ (hlt r hr).not_ge (hKc hK)) ht

/-- **Backward orbits above a level do not see the perturbation.** Let `X₀` be adapted to `f`,
and let the fields `Y i` vanish outside a set `K ⊆ {x | f x ≤ c}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), its flow agrees with that of `X₀` at every
time `t ≤ 0` at each point `x` with `c < f x`. -/
theorem flow_add_sum_smul_apply_eq_of_gt (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | f x ≤ c}) {x : M} (hx : c < f x) {t : ℝ} (ht : t ≤ 0) :
    hX.flow t x = hX₀.flow t x := by
  have hXK := Pi.eqOn_add_sum_smul_compl (g := X₀) (t := Finset.univ) (fun i _ ↦ hYK i) s
  have hlt (r : ℝ) (hr : r ∈ Iic 0) : c < f (hX₀.flow r x) :=
    (by rwa [Flow.map_zero_apply] : c < f (hX₀.flow 0 x)).trans_le ((hX₀.antitone_flow x) hr)
  rw [hX₀.flow_eq_globalFlow] at hlt ⊢
  rw [hX.flow_eq_globalFlow]
  exact globalFlow_apply_eq_of_forall_eq _ _ _ _ isPreconnected_Iic self_mem_Iic
    (fun r hr ↦ hXK fun hK ↦ (hlt r hr).not_ge (hKc hK)) ht

/-- **Perturbations above a level keep the stable sets below it.** Let `X₀` be adapted to `f`,
and let the fields `Y i` vanish outside a set `K ⊆ {x | c ≤ f x}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), then for every point `b`, its stable sets
for the perturbed flow and for the flow of `X₀` meet `{x | f x < c}` in the same set. -/
theorem stableSet_add_sum_smul_inter_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | c ≤ f x}) (b : M) :
    hX.flow.stableSet b ∩ {x | f x < c} = hX₀.flow.stableSet b ∩ {x | f x < c} := by
  ext x
  refine and_congr_left fun hx ↦ ?_
  simp only [Flow.mem_stableSet]
  exact tendsto_congr' (eventuallyEq_of_mem (Ici_mem_atTop 0) fun t ht ↦
    hX₀.flow_add_sum_smul_apply_eq_of_lt hX hYK hKc hx ht)

/-- **Perturbations below a level keep the unstable sets above it.** Let `X₀` be adapted to `f`,
and let the fields `Y i` vanish outside a set `K ⊆ {x | f x ≤ c}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), then for every point `a`, its unstable
sets for the perturbed flow and for the flow of `X₀` meet `{x | c < f x}` in the same set. -/
theorem unstableSet_add_sum_smul_inter_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | f x ≤ c}) (a : M) :
    hX.flow.unstableSet a ∩ {x | c < f x} = hX₀.flow.unstableSet a ∩ {x | c < f x} := by
  ext x
  refine and_congr_left fun hx ↦ ?_
  simp only [Flow.mem_unstableSet]
  exact tendsto_congr' (eventuallyEq_of_mem (Iic_mem_atBot 0) fun t ht ↦
    hX₀.flow_add_sum_smul_apply_eq_of_gt hX hYK hKc hx ht)

end IsAdaptedPseudoGradient

end TauCeti

end
