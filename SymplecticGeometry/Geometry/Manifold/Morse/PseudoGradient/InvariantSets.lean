/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Pseudo-gradients that agree above or below a level, or on a band

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold. Since `f`
decreases along the flow, an orbit that tends to a point `b` in forward time stays in
`{x | f b ≤ f x}`, and one that tends to `a` in backward time stays in `{x | f x ≤ f a}`. So a
second adapted pseudo-gradient that agrees with `X` on the first set, and near `b`, gives `b` the
same stable set; and one that agrees with `X` on the second set, and near `a`, gives `a` the same
unstable set. Neither function needs to be Morse: the statements hold for pseudo-gradients adapted
in the Morse–Bott sense, and follow for adapted pseudo-gradients.

The same argument gives local forms on one side of any level `c`. If the two fields agree on
`{x | f x < c}`, then the flow of `X` keeps the forward orbit of a point of that set inside it, so
the two flows agree there at nonnegative times, and the stable sets of any point meet
`{x | f x < c}` in the same set. If they agree on `{x | c < f x}`, the same holds for backward
orbits and unstable sets.

On a band `f ⁻¹' Ioo c' c''` a two-sided form holds. A forward orbit of the flow of `X` that
starts below `c''` and tends to a point `q` with `c' < f q` keeps `f` between `f q` and its
initial value, so it stays in the band, where the two fields agree. Hence each point of the stable
set of `q` for `X` below `c''` lies in the stable set of `q` for `X'`, and dually for unstable sets
of a point `q` with `f q < c''` above `c'`. When both fields are adapted to `f`, the two
inclusions give equalities.

## Main results

* `TauCeti.IsBottAdaptedPseudoGradient.stableSet_eq_of_eqOn` and
  `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_of_eqOn`: two adapted pseudo-gradients that agree
  on `{x | f b ≤ f x}` and near `b` give `b` the same stable set.
* `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_eq_of_eqOn` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_of_eqOn`: two adapted pseudo-gradients that agree
  on `{x | f x ≤ f a}` and near `a` give `a` the same unstable set.
* `TauCeti.IsBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_of_lt` and
  `TauCeti.IsBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_of_gt`, with their versions for
  adapted pseudo-gradients: two such fields that agree on `{x | f x < c}` have flows that agree at
  nonnegative times on that set; two that agree on `{x | c < f x}`, at nonpositive times on it.
* `TauCeti.IsBottAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn` and
  `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn`, with their versions for
  adapted pseudo-gradients: the stable sets then agree on `{x | f x < c}`, and the unstable sets on
  `{x | c < f x}`.
* `TauCeti.IsBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet` and
  `TauCeti.IsBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_Ioo_of_mem_unstableSet`, with their
  versions for adapted pseudo-gradients: two fields that agree on `f ⁻¹' Ioo c' c''` have flows
  that agree at nonnegative times on the points below `c''` of the stable set of a point `q` with
  `c' < f q`, and at nonpositive times on the points above `c'` of the unstable set of a point `q`
  with `f q < c''`.
* `TauCeti.IsBottAdaptedPseudoGradient.stableSet_inter_subset_of_eqOn_Ioo` and
  `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_inter_subset_of_eqOn_Ioo`, with their versions
  for adapted pseudo-gradients: the corresponding inclusions of stable and unstable sets.
* `TauCeti.IsBottAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn_Ioo` and
  `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn_Ioo`, with their versions for
  adapted pseudo-gradients: two fields adapted to `f` that agree on `f ⁻¹' Ioo c' c''` give a
  point `q` with `c' < f q` stable sets that agree on `{x | f x < c''}`, and a point `q` with
  `f q < c''` unstable sets that agree on `{x | c' < f x}`.
* `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_eq_of_eqOn_of_lt`,
  `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_inter_stableSet_eq_of_eqOn` and, in the same
  namespace, `span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn`,
  with their versions for adapted pseudo-gradients: two fields that agree on `{x | f x < c}` give
  a point `p` with `f p < c` the same unstable set and the same trajectories to any point `q`,
  and at each point of the unstable set of `p` the tangent cones of that set and of the stable
  set of `q` span the same subspace. The tangent cones of stable sets agree below `c`
  (`TauCeti.IsBottAdaptedPseudoGradient.mtangentConeAt_stableSet_eq_of_eqOn` and
  `TauCeti.IsAdaptedPseudoGradient.mtangentConeAt_stableSet_eq_of_eqOn`).

## Implementation notes

The stable-set statement is `TauCeti.stableSet_globalFlow_eq_of_eqOn` for the global flows of the
two fields, with the bound on `f` along the stable set from
`Flow.le_of_mem_stableSet_of_antitone`. The unstable-set statement is the stable-set statement for
the fields `-X`, adapted to `-f`, whose flows are the reversed flows
(`TauCeti.IsBottAdaptedPseudoGradient.neg_flow`, `Flow.stableSet_reverse`). The statements
for adapted pseudo-gradients go through
`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient_flow`.

For the local forms, `f` is antitone along the flow of `X`, and the orbit of a point of
`{x | f x < c}` at nonnegative times, which stays in that set, is one of the flow of `X'`
(`TauCeti.globalFlow_apply_eq_of_forall_eq`). The statements on `{x | c < f x}` again follow by
negation. These adapt Tau Ceti's `TauCeti.negativeGradientFlow_perturb_apply_eq`,
`TauCeti.mem_stableSet_perturb_iff`, `TauCeti.mem_unstableSet_perturb_iff`,
`TauCeti.stableSet_perturb_inter_preimage_Iic` and
`TauCeti.unstableSet_perturb_inter_preimage_Ici`, for negative gradients of perturbed functions
on a vector space, to two adapted pseudo-gradients on a manifold.

For the band, `TauCeti.IsBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet`
bounds `f` along a forward orbit in the stable set of `q` from below by
`Flow.le_of_mem_stableSet_of_antitone`, and from above by monotonicity, and then uses
`TauCeti.globalFlow_apply_eq_of_forall_eq` as before, and the backward-time statement follows by
negation. The equalities of stable and unstable sets apply the inclusions to each of the two
fields in turn, which is why both are adapted to `f`. This adapts Tau Ceti's
`TauCeti.stableSet_perturb_inter_preimage_Iio_of_abs_sub_le` and
`TauCeti.unstableSet_perturb_inter_preimage_Ioi_of_abs_sub_le`, for perturbations of the
function on a vector space; there `f` is not a Lyapunov function of the perturbed flow, so the
band has to shrink by the size of the perturbation, which is not needed here.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Filter Set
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
  rw [hX.flow_eq_globalFlow] at hsub ⊢
  rw [hX'.flow_eq_globalFlow]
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

/-- **Forward orbits below a level see only the field there.** Let `X` be adapted to `f` and `X'`
adapted to some function, both in the Morse–Bott sense. If `X' = X` on `{x | f x < c}`, then the
flows of `X'` and `X` agree at every time `t ≥ 0` at each point `x` with `f x < c`. -/
theorem flow_apply_eq_of_eqOn_of_lt (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {x : M}
    (hx : f x < c) {t : ℝ} (ht : 0 ≤ t) :
    hX'.flow t x = hX.flow t x := by
  have hlt (r : ℝ) (hr : r ∈ Ici 0) : f (hX.flow r x) < c :=
    (hX.antitone_flow x hr).trans_lt (by rwa [Flow.map_zero_apply] : f (hX.flow 0 x) < c)
  rw [hX.flow_eq_globalFlow] at hlt ⊢
  rw [hX'.flow_eq_globalFlow]
  exact globalFlow_apply_eq_of_forall_eq _ _ _ _ isPreconnected_Ici self_mem_Ici
    (fun r hr ↦ hXX' (hlt r hr)) ht

/-- **Backward orbits above a level see only the field there.** Let `X` be adapted to `f` and
`X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on `{x | c < f x}`, then
the flows of `X'` and `X` agree at every time `t ≤ 0` at each point `x` with `c < f x`. -/
theorem flow_apply_eq_of_eqOn_of_gt (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | c < f x}) {x : M}
    (hx : c < f x) {t : ℝ} (ht : t ≤ 0) :
    hX'.flow t x = hX.flow t x := by
  have h := hX.neg.flow_apply_eq_of_eqOn_of_lt hX'.neg (c := -c)
    (fun y hy ↦ by rw [Pi.neg_apply, Pi.neg_apply, hXX' (neg_lt_neg_iff.1 hy)])
    (neg_lt_neg hx) (neg_nonneg.2 ht)
  rwa [hX'.neg_flow, hX.neg_flow, Flow.reverse_apply, Flow.reverse_apply, neg_neg] at h

/-- **Stable sets of adapted pseudo-gradients that agree below a level, below it.** Let `X` be
adapted to `f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | f x < c}`, then for every point `b`, its stable sets for the flows of `X'` and of `X` meet
`{x | f x < c}` in the same set. -/
theorem stableSet_inter_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) (b : M) :
    hX'.flow.stableSet b ∩ {x | f x < c} = hX.flow.stableSet b ∩ {x | f x < c} := by
  ext x
  refine and_congr_left fun hx ↦ ?_
  simp only [Flow.mem_stableSet]
  exact tendsto_congr' (eventuallyEq_of_mem (Ici_mem_atTop 0) fun _ ht ↦
    hX.flow_apply_eq_of_eqOn_of_lt hX' hXX' hx ht)

/-- **Unstable sets of adapted pseudo-gradients that agree above a level, above it.** Let `X` be
adapted to `f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | c < f x}`, then for every point `a`, its unstable sets for the flows of `X'` and of `X` meet
`{x | c < f x}` in the same set. -/
theorem unstableSet_inter_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | c < f x}) (a : M) :
    hX'.flow.unstableSet a ∩ {x | c < f x} = hX.flow.unstableSet a ∩ {x | c < f x} := by
  have hc : {x | c < f x} = {x | (-f) x < -c} := by ext; simp
  rw [← Flow.stableSet_reverse, ← Flow.stableSet_reverse, ← hX'.neg_flow, ← hX.neg_flow, hc]
  exact hX.neg.stableSet_inter_eq_of_eqOn hX'.neg
    (fun y hy ↦ by rw [Pi.neg_apply, Pi.neg_apply, hXX' (hc ▸ hy)]) a

/-- **Forward orbits that tend to a point of a band stay in it.** Let `X` be adapted to `f` and
`X'` adapted to some function, both in the Morse–Bott sense, with `X' = X` on the band
`f ⁻¹' Ioo c' c''`. If `x` lies in the stable set of `q` for the flow of `X`, with `c' < f q` and
`f x < c''`, then the flows of `X'` and `X` agree at every time `t ≥ 0` at `x`. -/
theorem flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q x : M} (hq : c' < f q) (hxq : x ∈ hX.flow.stableSet q) (hx : f x < c'') {t : ℝ}
    (ht : 0 ≤ t) :
    hX'.flow t x = hX.flow t x := by
  have hmem (r : ℝ) (hr : r ∈ Ici 0) : hX.flow r x ∈ f ⁻¹' Ioo c' c'' :=
    ⟨hq.trans_le <| Flow.le_of_mem_stableSet_of_antitone
        ((Flow.apply_mem_stableSet_iff _ r).2 hxq) hX.mdifferentiable.continuous.continuousAt
        (hX.antitone_flow _),
      (hX.antitone_flow x hr).trans_lt (by rwa [Flow.map_zero_apply] : f (hX.flow 0 x) < c'')⟩
  rw [hX.flow_eq_globalFlow] at hmem ⊢
  rw [hX'.flow_eq_globalFlow]
  exact globalFlow_apply_eq_of_forall_eq _ _ _ _ isPreconnected_Ici self_mem_Ici
    (fun r hr ↦ hXX' (hmem r hr)) ht

/-- **Backward orbits that tend to a point of a band stay in it.** Let `X` be adapted to `f` and
`X'` adapted to some function, both in the Morse–Bott sense, with `X' = X` on the band
`f ⁻¹' Ioo c' c''`. If `x` lies in the unstable set of `q` for the flow of `X`, with `f q < c''`
and `c' < f x`, then the flows of `X'` and `X` agree at every time `t ≤ 0` at `x`. -/
theorem flow_apply_eq_of_eqOn_Ioo_of_mem_unstableSet (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q x : M} (hq : f q < c'') (hxq : x ∈ hX.flow.unstableSet q) (hx : c' < f x) {t : ℝ}
    (ht : t ≤ 0) :
    hX'.flow t x = hX.flow t x := by
  have h := hX.neg.flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet hX'.neg (c' := -c'') (c'' := -c')
    (fun y hy ↦ by
      simp only [mem_preimage, mem_Ioo, Pi.neg_apply, neg_lt_neg_iff] at hy
      rw [Pi.neg_apply, Pi.neg_apply, hXX' ⟨hy.2, hy.1⟩])
    (neg_lt_neg hq) (by rwa [hX.neg_flow, Flow.stableSet_reverse]) (neg_lt_neg hx)
    (neg_nonneg.2 ht)
  rwa [hX'.neg_flow, hX.neg_flow, Flow.reverse_apply, Flow.reverse_apply, neg_neg] at h

/-- **Stable sets on a band, one inclusion.** Let `X` be adapted to `f` and `X'` adapted to some
function, both in the Morse–Bott sense, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for
every point `q` with `c' < f q`, each point `x` with `f x < c''` of the stable set of `q` for the
flow of `X` lies in the stable set of `q` for the flow of `X'`. -/
theorem stableSet_inter_subset_of_eqOn_Ioo (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : c' < f q) :
    hX.flow.stableSet q ∩ {x | f x < c''} ⊆ hX'.flow.stableSet q :=
  fun _ ⟨hxq, hx⟩ ↦ Flow.mem_stableSet.2 <| (Flow.mem_stableSet.1 hxq).congr'
    (eventuallyEq_of_mem (Ici_mem_atTop 0) fun _ ht ↦
      (hX.flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet hX' hXX' hq hxq hx ht).symm)

/-- **Unstable sets on a band, one inclusion.** Let `X` be adapted to `f` and `X'` adapted to
some function, both in the Morse–Bott sense, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then
for every point `q` with `f q < c''`, each point `x` with `c' < f x` of the unstable set of `q` for
the flow of `X` lies in the unstable set of `q` for the flow of `X'`. -/
theorem unstableSet_inter_subset_of_eqOn_Ioo (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : f q < c'') :
    hX.flow.unstableSet q ∩ {x | c' < f x} ⊆ hX'.flow.unstableSet q :=
  fun _ ⟨hxq, hx⟩ ↦ Flow.mem_unstableSet.2 <| (Flow.mem_unstableSet.1 hxq).congr'
    (eventuallyEq_of_mem (Iic_mem_atBot 0) fun _ ht ↦
      (hX.flow_apply_eq_of_eqOn_Ioo_of_mem_unstableSet hX' hXX' hq hxq hx ht).symm)

/-- **Stable sets of adapted pseudo-gradients that agree on a band.** Let `X` and `X'` be adapted
to `f` in the Morse–Bott sense, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for every
point `q` with `c' < f q`, its stable sets for the flows of `X'` and of `X` meet
`{x | f x < c''}` in the same set. -/
theorem stableSet_inter_eq_of_eqOn_Ioo (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient f X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : c' < f q) :
    hX'.flow.stableSet q ∩ {x | f x < c''} = hX.flow.stableSet q ∩ {x | f x < c''} :=
  inter_congr_right (hX.stableSet_inter_subset_of_eqOn_Ioo hX' hXX' hq)
    (hX'.stableSet_inter_subset_of_eqOn_Ioo hX hXX'.symm hq)

/-- **Unstable sets of adapted pseudo-gradients that agree on a band.** Let `X` and `X'` be
adapted to `f` in the Morse–Bott sense, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for
every point `q` with `f q < c''`, its unstable sets for the flows of `X'` and of `X` meet
`{x | c' < f x}` in the same set. -/
theorem unstableSet_inter_eq_of_eqOn_Ioo (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient f X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : f q < c'') :
    hX'.flow.unstableSet q ∩ {x | c' < f x} = hX.flow.unstableSet q ∩ {x | c' < f x} :=
  inter_congr_right (hX.unstableSet_inter_subset_of_eqOn_Ioo hX' hXX' hq)
    (hX'.unstableSet_inter_subset_of_eqOn_Ioo hX hXX'.symm hq)

/-- **Unstable sets of points below a level, for fields that agree below it.** Let `X` be adapted
to `f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | f x < c}` and `f p < c`, then the unstable set of `p` for the flow of `X'` is that for
the flow of `X`. -/
theorem unstableSet_eq_of_eqOn_of_lt (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {p : M}
    (hp : f p < c) :
    hX'.flow.unstableSet p = hX.flow.unstableSet p :=
  hX.unstableSet_eq_of_eqOn hX' (hXX'.mono fun x hx ↦ (show f x ≤ f p from hx).trans_lt hp)
    (eventuallyEq_of_mem ((isOpen_lt hX.mdifferentiable.continuous continuous_const).mem_nhds hp)
      hXX')

/-- **Trajectories from below a level, for fields that agree below it.** Let `X` be adapted to
`f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X` on
`{x | f x < c}` and `f p < c`, then for every point `q`, the unstable set of `p` meets the
stable set of `q` in the same set for the flows of `X'` and of `X`. -/
theorem unstableSet_inter_stableSet_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {p : M}
    (hp : f p < c) (q : M) :
    hX'.flow.unstableSet p ∩ hX'.flow.stableSet q =
      hX.flow.unstableSet p ∩ hX.flow.stableSet q := by
  have hfc : Continuous f := hX.mdifferentiable.continuous
  have hu := hX.unstableSet_eq_of_eqOn_of_lt hX' hXX' hp
  have hs := Set.ext_iff.1 (hX.stableSet_inter_eq_of_eqOn hX' hXX' q)
  have hlt : ∀ y ∈ hX.flow.unstableSet p, f y < c := fun y hy ↦
    (Flow.le_of_mem_unstableSet_of_antitone hy hfc.continuousAt (hX.antitone_flow y)).trans_lt hp
  rw [hu]
  ext y
  exact ⟨fun hy ↦ ⟨hy.1, ((hs y).1 ⟨hy.2, hlt y hy.1⟩).1⟩,
    fun hy ↦ ⟨hy.1, ((hs y).2 ⟨hy.2, hlt y hy.1⟩).1⟩⟩

/-- **Tangent cones of stable sets below a level, for fields that agree below it.** Let `X` be
adapted to `f` and `X'` adapted to some function, both in the Morse–Bott sense. If `X' = X`
on `{x | f x < c}`, then at every point `y` with `f y < c`, the stable sets of any point `q`
for the flows of `X'` and of `X` have the same tangent cone. -/
theorem mtangentConeAt_stableSet_eq_of_eqOn (hX : IsBottAdaptedPseudoGradient f X)
    (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) (q : M)
    {y : M} (hy : f y < c) :
    mtangentConeAt 𝓘(ℝ, E) (hX'.flow.stableSet q) y =
      mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) y := by
  have hU : {x | f x < c} ∈ 𝓝 y :=
    (isOpen_lt hX.mdifferentiable.continuous continuous_const).mem_nhds hy
  rw [← mtangentConeAt_inter_nhds hU, hX.stableSet_inter_eq_of_eqOn hX' hXX' q,
    mtangentConeAt_inter_nhds hU]

/-- **Transversality from below a level depends only on the field below it.** Let `X` be adapted
to `f` and `X'` adapted to some function, both in the Morse–Bott sense, with `X' = X` on
`{x | f x < c}`, and let `f p < c`. At every point `y` of the unstable set of `p` for the flow of
`X'`, the tangent cones of the unstable set of `p` and of the stable set of any point `q` span the
same subspace for the flows of `X'` and of `X`. -/
theorem span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn
    (hX : IsBottAdaptedPseudoGradient f X) (hX' : IsBottAdaptedPseudoGradient g X') {c : ℝ}
    (hXX' : EqOn X' X {x | f x < c}) {p : M} (hp : f p < c) (q : M) {y : M}
    (hy : y ∈ hX'.flow.unstableSet p) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX'.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX'.flow.stableSet q) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) y) := by
  have hfc : Continuous f := hX.mdifferentiable.continuous
  have hu := hX.unstableSet_eq_of_eqOn_of_lt hX' hXX' hp
  rw [hu] at hy ⊢
  rw [hX.mtangentConeAt_stableSet_eq_of_eqOn hX' hXX' q
    ((Flow.le_of_mem_unstableSet_of_antitone hy hfc.continuousAt (hX.antitone_flow y)).trans_lt hp)]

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

/-- **Forward orbits below a level see only the field there.** Let `X` be adapted to `f` and `X'`
adapted to some function. If `X' = X` on `{x | f x < c}`, then the flows of `X'` and `X` agree at
every time `t ≥ 0` at each point `x` with `f x < c`. -/
theorem flow_apply_eq_of_eqOn_of_lt (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {x : M}
    (hx : f x < c) {t : ℝ} (ht : 0 ≤ t) :
    hX'.flow t x = hX.flow t x := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_of_lt hX'.isBottAdaptedPseudoGradient
    hXX' hx ht

/-- **Backward orbits above a level see only the field there.** Let `X` be adapted to `f` and
`X'` adapted to some function. If `X' = X` on `{x | c < f x}`, then the flows of `X'` and `X`
agree at every time `t ≤ 0` at each point `x` with `c < f x`. -/
theorem flow_apply_eq_of_eqOn_of_gt (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | c < f x}) {x : M}
    (hx : c < f x) {t : ℝ} (ht : t ≤ 0) :
    hX'.flow t x = hX.flow t x := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_of_gt hX'.isBottAdaptedPseudoGradient
    hXX' hx ht

/-- **Stable sets of adapted pseudo-gradients that agree below a level, below it.** Let `X` be
adapted to `f` and `X'` adapted to some function. If `X' = X` on `{x | f x < c}`, then for every
point `b`, its stable sets for the flows of `X'` and of `X` meet `{x | f x < c}` in the same
set. -/
theorem stableSet_inter_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) (b : M) :
    hX'.flow.stableSet b ∩ {x | f x < c} = hX.flow.stableSet b ∩ {x | f x < c} := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn hX'.isBottAdaptedPseudoGradient
    hXX' b

/-- **Unstable sets of adapted pseudo-gradients that agree above a level, above it.** Let `X` be
adapted to `f` and `X'` adapted to some function. If `X' = X` on `{x | c < f x}`, then for every
point `a`, its unstable sets for the flows of `X'` and of `X` meet `{x | c < f x}` in the same
set. -/
theorem unstableSet_inter_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | c < f x}) (a : M) :
    hX'.flow.unstableSet a ∩ {x | c < f x} = hX.flow.unstableSet a ∩ {x | c < f x} := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn
    hX'.isBottAdaptedPseudoGradient hXX' a

/-- **Forward orbits that tend to a point of a band stay in it.** Let `X` be adapted to `f` and
`X'` adapted to some function, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. If `x` lies in the
stable set of `q` for the flow of `X`, with `c' < f q` and `f x < c''`, then the flows of `X'`
and `X` agree at every time `t ≥ 0` at `x`. -/
theorem flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q x : M} (hq : c' < f q) (hxq : x ∈ hX.flow.stableSet q) (hx : f x < c'') {t : ℝ}
    (ht : 0 ≤ t) :
    hX'.flow t x = hX.flow t x := by
  rw [← hX.isBottAdaptedPseudoGradient_flow] at hxq
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_Ioo_of_mem_stableSet
    hX'.isBottAdaptedPseudoGradient hXX' hq hxq hx ht

/-- **Backward orbits that tend to a point of a band stay in it.** Let `X` be adapted to `f` and
`X'` adapted to some function, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. If `x` lies in the
unstable set of `q` for the flow of `X`, with `f q < c''` and `c' < f x`, then the flows of `X'`
and `X` agree at every time `t ≤ 0` at `x`. -/
theorem flow_apply_eq_of_eqOn_Ioo_of_mem_unstableSet (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q x : M} (hq : f q < c'') (hxq : x ∈ hX.flow.unstableSet q) (hx : c' < f x) {t : ℝ}
    (ht : t ≤ 0) :
    hX'.flow t x = hX.flow t x := by
  rw [← hX.isBottAdaptedPseudoGradient_flow] at hxq
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.flow_apply_eq_of_eqOn_Ioo_of_mem_unstableSet
    hX'.isBottAdaptedPseudoGradient hXX' hq hxq hx ht

/-- **Stable sets on a band, one inclusion.** Let `X` be adapted to `f` and `X'` adapted to some
function, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for every point `q` with
`c' < f q`, each point `x` with `f x < c''` of the stable set of `q` for the flow of `X` lies in
the stable set of `q` for the flow of `X'`. -/
theorem stableSet_inter_subset_of_eqOn_Ioo (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : c' < f q) :
    hX.flow.stableSet q ∩ {x | f x < c''} ⊆ hX'.flow.stableSet q := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.stableSet_inter_subset_of_eqOn_Ioo
    hX'.isBottAdaptedPseudoGradient hXX' hq

/-- **Unstable sets on a band, one inclusion.** Let `X` be adapted to `f` and `X'` adapted to
some function, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for every point `q` with
`f q < c''`, each point `x` with `c' < f x` of the unstable set of `q` for the flow of `X` lies in
the unstable set of `q` for the flow of `X'`. -/
theorem unstableSet_inter_subset_of_eqOn_Ioo (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : f q < c'') :
    hX.flow.unstableSet q ∩ {x | c' < f x} ⊆ hX'.flow.unstableSet q := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_inter_subset_of_eqOn_Ioo
    hX'.isBottAdaptedPseudoGradient hXX' hq

/-- **Stable sets of adapted pseudo-gradients that agree on a band.** Let `X` and `X'` be adapted
to `f`, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for every point `q` with `c' < f q`,
its stable sets for the flows of `X'` and of `X` meet `{x | f x < c''}` in the same set. -/
theorem stableSet_inter_eq_of_eqOn_Ioo (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient f X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : c' < f q) :
    hX'.flow.stableSet q ∩ {x | f x < c''} = hX.flow.stableSet q ∩ {x | f x < c''} := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.stableSet_inter_eq_of_eqOn_Ioo
    hX'.isBottAdaptedPseudoGradient hXX' hq

/-- **Unstable sets of adapted pseudo-gradients that agree on a band.** Let `X` and `X'` be
adapted to `f`, with `X' = X` on the band `f ⁻¹' Ioo c' c''`. Then for every point `q` with
`f q < c''`, its unstable sets for the flows of `X'` and of `X` meet `{x | c' < f x}` in the same
set. -/
theorem unstableSet_inter_eq_of_eqOn_Ioo (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient f X') {c' c'' : ℝ} (hXX' : EqOn X' X (f ⁻¹' Ioo c' c''))
    {q : M} (hq : f q < c'') :
    hX'.flow.unstableSet q ∩ {x | c' < f x} = hX.flow.unstableSet q ∩ {x | c' < f x} := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_inter_eq_of_eqOn_Ioo
    hX'.isBottAdaptedPseudoGradient hXX' hq

/-- **Unstable sets of points below a level, for fields that agree below it.** Let `X` be adapted
to `f` and `X'` adapted to some function. If `X' = X` on `{x | f x < c}` and `f p < c`, then the
unstable set of `p` for the flow of `X'` is that for the flow of `X`. -/
theorem unstableSet_eq_of_eqOn_of_lt (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {p : M}
    (hp : f p < c) :
    hX'.flow.unstableSet p = hX.flow.unstableSet p := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_eq_of_eqOn_of_lt
    hX'.isBottAdaptedPseudoGradient hXX' hp

/-- **Trajectories from below a level, for fields that agree below it.** Let `X` be adapted to
`f` and `X'` adapted to some function. If `X' = X` on `{x | f x < c}` and `f p < c`, then for
every point `q`, the unstable set of `p` meets the stable set of `q` in the same set for the
flows of `X'` and of `X`. -/
theorem unstableSet_inter_stableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) {p : M}
    (hp : f p < c) (q : M) :
    hX'.flow.unstableSet p ∩ hX'.flow.stableSet q =
      hX.flow.unstableSet p ∩ hX.flow.stableSet q := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.unstableSet_inter_stableSet_eq_of_eqOn
    hX'.isBottAdaptedPseudoGradient hXX' hp q

/-- **Tangent cones of stable sets below a level, for fields that agree below it.** Let `X` be
adapted to `f` and `X'` adapted to some function. If `X' = X` on `{x | f x < c}`, then at
every point `y` with `f y < c`, the stable sets of any point `q` for the flows of `X'` and of
`X` have the same tangent cone. -/
theorem mtangentConeAt_stableSet_eq_of_eqOn (hX : IsAdaptedPseudoGradient f X)
    (hX' : IsAdaptedPseudoGradient g X') {c : ℝ} (hXX' : EqOn X' X {x | f x < c}) (q : M)
    {y : M} (hy : f y < c) :
    mtangentConeAt 𝓘(ℝ, E) (hX'.flow.stableSet q) y =
      mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) y := by
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.mtangentConeAt_stableSet_eq_of_eqOn
    hX'.isBottAdaptedPseudoGradient hXX' q hy

/-- **Transversality from below a level depends only on the field below it.** Let `X` be adapted
to `f` and `X'` adapted to some function, with `X' = X` on `{x | f x < c}`, and let `f p < c`.
At every point `y` of the unstable set of `p` for the flow of `X'`, the tangent cones of the
unstable set of `p` and of the stable set of any point `q` span the same subspace for the flows of
`X'` and of `X`. -/
theorem span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn
    (hX : IsAdaptedPseudoGradient f X) (hX' : IsAdaptedPseudoGradient g X') {c : ℝ}
    (hXX' : EqOn X' X {x | f x < c}) {p : M} (hp : f p < c) (q : M) {y : M}
    (hy : y ∈ hX'.flow.unstableSet p) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX'.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX'.flow.stableSet q) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) y) := by
  rw [← hX'.isBottAdaptedPseudoGradient_flow] at hy
  rw [← hX.isBottAdaptedPseudoGradient_flow, ← hX'.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient
    |>.span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_of_eqOn
      hX'.isBottAdaptedPseudoGradient hXX' hp q hy

end IsAdaptedPseudoGradient

end TauCeti

end
