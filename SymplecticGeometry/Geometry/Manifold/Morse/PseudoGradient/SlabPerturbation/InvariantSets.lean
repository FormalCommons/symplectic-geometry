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

Likewise, two adapted pseudo-gradients that agree on `{x | f x < c}` give every point stable sets
that meet that set in the same set, and two that agree on `{x | c < f x}` give it unstable sets
that meet that set in the same set. So if `K` lies above a level `c`, the stable sets do not
change below `c`, and if `K` lies below `c`, the unstable sets do not change above `c`. This is
the case of a perturbation supported in a slab `f ⁻¹' Ioo c₁ c₂`, with `c := c₁` for stable sets
and `c := c₂` for unstable sets.

Finally, two fields adapted to `f` that agree on a band `f ⁻¹' Ioo c' c''` give each point of
level above `c'` stable sets that agree below `c''`, and each point of level below `c''` unstable
sets that agree above `c'`. So a perturbation that stays adapted to `f` and is supported off the
band keeps these sets, even when it reaches above the level of the point.

On a vector space, Tau Ceti proves the analogues for perturbations of the function instead of
the field, `TauCeti.unstableSet_perturb_eq` and `TauCeti.stableSet_perturb_eq`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq`: the case of the perturbation
  `X₀ + ∑ i, s i • Y i` supported in a closed set `K ⊆ {x | f x < f b}`, respectively
  `K ⊆ {x | f a < f x}`.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_inter_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_inter_eq`: for a perturbation
  supported in a set `K ⊆ {x | c ≤ f x}`, the stable sets agree on `{x | f x < c}`; for one
  supported in `K ⊆ {x | f x ≤ c}`, the unstable sets agree on `{x | c < f x}`.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_inter_eq_of_disjoint` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_inter_eq_of_disjoint`: for a
  perturbation adapted to `f` and supported off the band `f ⁻¹' Ioo c' c''`, the stable sets of a
  point `q` with `c' < f q` agree on `{x | f x < c''}`, and the unstable sets of a point `q` with
  `f q < c''` agree on `{x | c' < f x}`.

## Implementation notes

The perturbed field agrees with `X₀` off `K` (`Pi.eqOn_add_sum_smul_compl`), and the level
condition on `K` keeps the superlevel set of `b`, or the sublevel set of `a`, off `K`, so the first
two results are `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`.

The last two results are `TauCeti.IsAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn`, since the side of `c` that they
compare lies off `K`. Their flat-space counterparts, for perturbations of the function on a vector
space, are Tau Ceti's `TauCeti.stableSet_perturb_inter_preimage_Iic` and
`TauCeti.unstableSet_perturb_inter_preimage_Ici`, whose proofs the general statements adapt.

The band results are `TauCeti.IsAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn_Ioo` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn_Ioo`; their flat-space counterparts
are `TauCeti.stableSet_perturb_inter_preimage_Iio_of_abs_sub_le` and
`TauCeti.unstableSet_perturb_inter_preimage_Ioi_of_abs_sub_le`.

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

/-- **Perturbations above a level keep the stable sets below it.** Let `X₀` be adapted to `f`,
and let the fields `Y i` vanish outside a set `K ⊆ {x | c ≤ f x}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), then for every point `b`, its stable sets
for the perturbed flow and for the flow of `X₀` meet `{x | f x < c}` in the same set. -/
theorem stableSet_add_sum_smul_inter_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | c ≤ f x}) (b : M) :
    hX.flow.stableSet b ∩ {x | f x < c} = hX₀.flow.stableSet b ∩ {x | f x < c} :=
  hX₀.stableSet_inter_eq_of_eqOn hX (fun _ (hx : f _ < c) ↦
    Pi.eqOn_add_sum_smul_compl (t := Finset.univ) (fun i _ ↦ hYK i) s fun hK ↦
      hx.not_ge (hKc hK)) b

/-- **Perturbations below a level keep the unstable sets above it.** Let `X₀` be adapted to `f`,
and let the fields `Y i` vanish outside a set `K ⊆ {x | f x ≤ c}`. If `X₀ + ∑ i, s i • Y i` is
again an adapted pseudo-gradient (for some function), then for every point `a`, its unstable
sets for the perturbed flow and for the flow of `X₀` meet `{x | c < f x}` in the same set. -/
theorem unstableSet_add_sum_smul_inter_eq (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient g (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c : ℝ} (hKc : K ⊆ {x | f x ≤ c}) (a : M) :
    hX.flow.unstableSet a ∩ {x | c < f x} = hX₀.flow.unstableSet a ∩ {x | c < f x} :=
  hX₀.unstableSet_inter_eq_of_eqOn hX (fun _ (hx : c < f _) ↦
    Pi.eqOn_add_sum_smul_compl (t := Finset.univ) (fun i _ ↦ hYK i) s fun hK ↦
      hx.not_ge (hKc hK)) a

/-- **Perturbations off a band keep the stable sets of its points below its top.** Let `X₀` be
adapted to `f`, and let the fields `Y i` vanish outside a set `K` disjoint from the band
`f ⁻¹' Ioo c' c''`. If `X₀ + ∑ i, s i • Y i` is again adapted to `f`, then for every point `q`
with `c' < f q`, its stable sets for the perturbed flow and for the flow of `X₀` meet
`{x | f x < c''}` in the same set. -/
theorem stableSet_add_sum_smul_inter_eq_of_disjoint (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c' c'' : ℝ} (hKc : Disjoint K (f ⁻¹' Ioo c' c'')) {q : M} (hq : c' < f q) :
    hX.flow.stableSet q ∩ {x | f x < c''} = hX₀.flow.stableSet q ∩ {x | f x < c''} :=
  hX₀.stableSet_inter_eq_of_eqOn_Ioo hX (fun _ hx ↦
    Pi.eqOn_add_sum_smul_compl (t := Finset.univ) (fun i _ ↦ hYK i) s
      (hKc.notMem_of_mem_right hx)) hq

/-- **Perturbations off a band keep the unstable sets of its points above its bottom.** Let `X₀`
be adapted to `f`, and let the fields `Y i` vanish outside a set `K` disjoint from the band
`f ⁻¹' Ioo c' c''`. If `X₀ + ∑ i, s i • Y i` is again adapted to `f`, then for every point `q`
with `f q < c''`, its unstable sets for the perturbed flow and for the flow of `X₀` meet
`{x | c' < f x}` in the same set. -/
theorem unstableSet_add_sum_smul_inter_eq_of_disjoint (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i)) (hYK : ∀ i, ∀ x ∉ K, Y i x = 0)
    {c' c'' : ℝ} (hKc : Disjoint K (f ⁻¹' Ioo c' c'')) {q : M} (hq : f q < c'') :
    hX.flow.unstableSet q ∩ {x | c' < f x} = hX₀.flow.unstableSet q ∩ {x | c' < f x} :=
  hX₀.unstableSet_inter_eq_of_eqOn_Ioo hX (fun _ hx ↦
    Pi.eqOn_add_sum_smul_compl (t := Finset.univ) (fun i _ ↦ hYK i) s
      (hKc.notMem_of_mem_right hx)) hq

end IsAdaptedPseudoGradient

end TauCeti

end
