/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Analysis.Normed.Operator.Restrict
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Dynamics.Flow.Chart
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Tangent spaces and orientations of the unstable sets of a negative gradient flow

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M`, `f` a `C²` function
and `p` a point of `M`. The tangent space of the unstable set `W^u(p)` of `p` under the negative
gradient flow at a point `z` is the span of the tangent cone of `W^u(p)` at `z`, as in
`SymplecticGeometry.unstableTangent`. This file gives the linear isomorphism from that tangent
space at `z` onto the one at the image of `z` by the flow at time `t`, induced by the differential
of the time-`t` map. It is the step from which the unstable manifolds are oriented: an orientation
at a point is carried along its orbit by these isomorphisms.

It also reads these tangent spaces in a box chart at `p`: a chart `q` of the maximal `C^n` atlas,
`n ≥ 1`, with `q p = 0`, and a radius `ρ` such that, on the closed ball of radius `ρ`, a point
`w` is sent by `q.symm` into the unstable set of `p` exactly when `P w = 0`, for a linear map `P`
of `E`. At a point `z` of the chart's source with `P (q z) = 0` and `‖q z‖ < ρ`, the differential
of `q` carries the tangent space of the unstable set at `z` onto `ker P`, and so does the
differential at `p` for `unstableTangent g hf p`; the first followed by the inverse of the second
identifies the tangent space at `z` with `unstableTangent g hf p`. At `z = p` this is the
identity. Near `p`, two box charts at `p` give isomorphisms that carry orientations alike, so
that the orientations read through a box chart do not depend on the chart.

Finally, at a nondegenerate critical point `p`, an orientation `o` of `unstableTangent g hf p`
orients the unstable manifold: at a point `z` of the unstable set, flow `z` back until its orbit
stays in the ball of a box chart, and pull `o` back to the tangent space at `z` by the transport
followed by the box-chart isomorphism. The result depends neither on the time nor on the chart,
is `o` at `p`, changes sign with `o`, and is carried along orbits by the transport.

## Main declarations

* `SymplecticGeometry.UnstableTangent.normedAddCommGroup`,
  `SymplecticGeometry.UnstableTangent.normedSpace`: scoped instances that give
  `unstableTangent g hf p` the norm of the model `E`;
* `SymplecticGeometry.unstableSetTangentEquiv g hf p t z`: the differential at `z` of the
  negative gradient flow at time `t`, as a linear isomorphism between the tangent spaces of the
  unstable set of `p` at `z` and at its image;
* `SymplecticGeometry.unstableSetTangentEquiv_apply`: its value is that differential;
* `SymplecticGeometry.unstableSetTangentEquiv_zero_apply`: at time `0` it is the identity;
* `SymplecticGeometry.unstableSetTangentEquiv_add_apply`: the chain rule, at time `s + t`;
* `SymplecticGeometry.unstableSetTangentEquiv_apply_mem_unstableTangent`: at a critical point `p`,
  which the flow fixes, it maps the unstable tangent space `unstableTangent g hf p` into itself;
* `SymplecticGeometry.unstableSetChartKerEquiv`: in a box chart `q`, the differential of `q` at
  `z`, as a linear isomorphism from the tangent space of the unstable set at `z` onto `ker P`;
* `SymplecticGeometry.unstableTangentChartKerEquiv`: at `z = p`, the differential of `q` at `p`
  as a linear isomorphism from `unstableTangent g hf p` onto `ker P`;
* `SymplecticGeometry.unstableSetBoxChartEquiv`: the linear isomorphism from the tangent space of
  the unstable set at `z` onto `unstableTangent g hf p` that the box chart gives, the reading at
  `z` followed by the inverse of `SymplecticGeometry.unstableTangentChartKerEquiv`;
* `SymplecticGeometry.mfderiv_unstableSetBoxChartEquiv_apply`: its formula, through the
  differentials of `q` at `p` and at `z`;
* `SymplecticGeometry.unstableSetBoxChartEquiv_self_apply`,
  `SymplecticGeometry.unstableSetBoxChartEquiv_self`: at `z = p`, read through
  `SymplecticGeometry.unstableTangent_def`, it is the identity of `unstableTangent g hf p`;
* `SymplecticGeometry.orientation_map_unstableSetBoxChartEquiv_self`: so at `z = p` it sends each
  orientation of `unstableTangent g hf p` to itself;
* `SymplecticGeometry.map_chart_negGradientFlow_eq_zero`: if the image of such a `z` by the flow
  is again in the source of `q` and read in the closed ball, `P` vanishes on that reading;
* `SymplecticGeometry.mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply`: on `ker P`, the
  differential of the flow at time `t`, read in `q` at `z` and at its image, is the transport
  `unstableSetTangentEquiv g hf p t z` read through `SymplecticGeometry.unstableSetChartKerEquiv`
  at both ends;
* `SymplecticGeometry.orientation_map_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv`,
  `SymplecticGeometry.orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv`: if
  the orbit of `z` stays in the open ball of the chart between the times `0` and `s`, the
  transport `unstableSetTangentEquiv g hf p s z` followed by the box-chart isomorphism at the
  image of `z` carries each orientation as the box-chart isomorphism at `z` does, both onto
  `ker P` and onto `unstableTangent g hf p`;
* `SymplecticGeometry.eventually_orientation_map_unstableSetBoxChartEquiv_eq`: near `p`, the
  box-chart isomorphisms of two charts send each orientation to the same orientation;
* `SymplecticGeometry.unstableSetBoxChartEquiv_apply_congr`,
  `SymplecticGeometry.unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_add`: the box-chart
  isomorphism depends only on the base point, and composes with the transport by the chain rule;
* `SymplecticGeometry.orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq`,
  `orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq_of_forall_le`:
  two times, and two box charts at times far enough back, give the same orientations;
* `SymplecticGeometry.unstableSetOrientation g hf hp o hz`: the orientation of the unstable
  manifold at a point `z` of the unstable set of `p`, indexed by `Fin` of the Morse index;
* `SymplecticGeometry.orientation_map_unstableSetOrientation`: it is read through any box chart
  from any time before which the orbit of `z` stays in the chart's ball;
* `SymplecticGeometry.unstableSetOrientation_self`: at `z = p` it is `o`;
* `SymplecticGeometry.unstableSetOrientation_neg`: it changes sign with `o`;
* `SymplecticGeometry.orientation_map_unstableSetTangentEquiv_unstableSetOrientation`: the transport
  for the time `t` carries it at `z` to it at the image of `z`;
* `SymplecticGeometry.orientation_map_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv`:
  if the backward orbit of `z` stays in the open ball of a box chart, the inverse of the reading at
  `z` on `ker P`, followed by the transport for the time `t`, carries the orientation of `ker P`
  that `SymplecticGeometry.unstableTangentChartKerEquiv` gives to `o` to the orientation of the
  unstable manifold at the image of `z`.

## Implementation notes

The isomorphism is the general `Flow.spanMTangentConeAtEquiv`, for any set invariant under a flow
with `C^n` time maps, `n ≠ 0`, applied to the unstable set, which is invariant
(`Flow.isInvariant_unstableSet`), and to the time maps of the negative gradient flow, which are
`C¹` since `f` is `C²` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`).

The box-chart isomorphisms take their base point `z` in `M`, not its image `q z` in the chart, so
that their domain is the tangent space at `z` itself: they compose with `unstableSetTangentEquiv`
without casts, and the isomorphisms of two charts at `z` have the same domain. The chart's
properties are hypotheses, those of
`SymplecticGeometry.span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap_ker`
(`Morse/Gradient/Box/Tangent.lean`), so that any chart with them can be used, such as that of a
`SymplecticGeometry.NegGradientBoxChart`.

The compatibility with the flow follows Tau Ceti's
`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_family_eq_id`
(`TauCeti.Geometry.Manifold.Orientation.Family`), which shows that a jointly `C¹` family of maps
starting at the identity preserves orientations. Here the family is that of the differentials of
the time-`u` maps, for `u` between `0` and `s`, read in `q` at both ends and restricted to
`ker P`, which they preserve
(`SymplecticGeometry.mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply`). They depend
continuously on `u` (`continuousOn_mfderiv_comp_mfderiv_comp_inverse_of_mem_maximalAtlas`, also
the continuity step of `Flow.det_mapQ_mfderiv_comp_inverse_pos` for the stable sets), are
injective, and are the identity at `u = 0` (`Flow.mfderiv_comp_mfderiv_zero_comp_inverse`), so the
library's `Orientation.map_eq_map_of_continuous` applies to them.

Two box charts `q₁` and `q₂` are compared on the local unstable disc, which `q₁` reads as the
points of `ker P₁` of norm less than some `r > 0`, a convex and hence preconnected set. Read on
`ker P₁` through `q₁`, the box-chart isomorphism of `q₂` followed by the inverse of that of `q₁`
is the derivative of the transition map `q₁.symm.trans q₂` at the point of the disc, followed by
the inverse of its derivative at `0`. This continuous family of injective maps preserves `ker P₁`
and is the identity at `0`, so `Orientation.map_eq_map_of_continuous` applies, as in
`SymplecticGeometry.unstableOrientationLineChartEquiv_trans_negativeChange`
(`Morse/Gradient/Cochain/OrientationLine.lean`).

The orientation of the unstable manifold follows the pattern of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.unstableFrame` (`TauCeti.Geometry.Manifold.Morse.Stable.Frame`)
and `TauCeti.IsAdaptedPseudoGradient.unstableFrameOrientation`
(`TauCeti.Geometry.Manifold.Morse.Stable.Orientation.Basic`): read the tangent space at a point of
the unstable manifold in a chart at `p` after flowing the point into it. There the field is linear
in a Morse chart, so the reading is explicit; here the negative gradient is not, and the reading
is the transport followed by the box-chart isomorphism. The chart is chosen once, among those
that `SymplecticGeometry.exists_isNegGradientBallChart` (`Morse/Gradient/Box/Tangent.lean`)
gives, and the time for each point among those that
`Flow.eventually_atBot_mem_source_norm_lt_of_mem_unstableSet` (`Dynamics/Flow/Chart.lean`)
gives; private definitions name these choices, so that the proofs use the chart through the
fields of `SymplecticGeometry.IsNegGradientBallChart` and the time through one lemma.
`SymplecticGeometry.orientation_map_unstableSetOrientation` shows that any other choice gives the
same orientation, by the compatibility with the flow in one chart and the comparison of two charts
near `p`, so that statements about the orientation need not unfold the choice.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

namespace UnstableTangent

/-! ### A norm on the unstable tangent space

The tangent space at `p` is the model `E` as a type, with the topology of `E`, but carries no norm
instance. These scoped instances give `unstableTangent g hf p` the norm of `E` restricted to it,
for results that need a normed space, such as convergence of bases. They are scoped, so that they
do not compete with the norms that a Riemannian metric gives the tangent spaces; open them with
`open scoped SymplecticGeometry.UnstableTangent`. -/

/-- The norm of the model `E`, restricted to the unstable tangent space at `p`. -/
noncomputable scoped instance normedAddCommGroup (p : M) :
    NormedAddCommGroup (unstableTangent g hf p) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (NormedAddCommGroup E)
  Submodule.normedAddCommGroup _

/-- The unstable tangent space at `p`, with the norm of the model `E`, is a normed real space. -/
noncomputable scoped instance normedSpace (p : M) : NormedSpace ℝ (unstableTangent g hf p) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (NormedSpace ℝ E)
  Submodule.normedSpace _

end UnstableTangent

/-- The **differential of the negative gradient flow between tangent spaces of an unstable set**:
for a point `p`, a time `t` and a point `z`, the differential at `z` of the time-`t` map of the
negative gradient flow, as a linear isomorphism from the span of the tangent cone of the unstable
set of `p` at `z` onto the span of its tangent cone at the image of `z`. -/
noncomputable def unstableSetTangentEquiv (p : M) (t : ℝ) (z : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p)
        (negGradientFlow g hf t z)) :=
  Flow.spanMTangentConeAtEquiv (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf)
    (by simp) (Flow.isInvariant_unstableSet _ p) t z

/-- The defining formula of `SymplecticGeometry.unstableSetTangentEquiv`. -/
theorem unstableSetTangentEquiv_def (p : M) (t : ℝ) (z : M) :
    unstableSetTangentEquiv g hf p t z =
      Flow.spanMTangentConeAtEquiv (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf)
        (by simp) (Flow.isInvariant_unstableSet _ p) t z :=
  (rfl)

/-- The isomorphism `unstableSetTangentEquiv g hf p t z` is the differential at `z` of the
negative gradient flow at time `t`. -/
@[simp]
theorem unstableSetTangentEquiv_apply (p : M) (t : ℝ) (z : M)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetTangentEquiv g hf p t z v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) z (v : E) := by
  rw [unstableSetTangentEquiv_def, Flow.spanMTangentConeAtEquiv_apply]

/-- At time `0`, the isomorphism `unstableSetTangentEquiv` is the identity, the flow at time `0`
fixing `z`. -/
theorem unstableSetTangentEquiv_zero_apply (p z : M)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetTangentEquiv g hf p 0 z v : E) = v := by
  rw [unstableSetTangentEquiv_def, Flow.spanMTangentConeAtEquiv_zero_apply]

/-- **The chain rule for `unstableSetTangentEquiv`.** The isomorphism at time `s + t` is the one
at time `t`, followed by the one at time `s` at the image of `z` by the flow at time `t`. -/
theorem unstableSetTangentEquiv_add_apply (p : M) (s t : ℝ) (z : M)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetTangentEquiv g hf p (s + t) z v : E) =
      unstableSetTangentEquiv g hf p s (negGradientFlow g hf t z)
        (unstableSetTangentEquiv g hf p t z v) := by
  simp only [unstableSetTangentEquiv_def]
  exact Flow.spanMTangentConeAtEquiv_add_apply _ _ _ s t z v

/-- **At a critical point the isomorphism preserves the unstable tangent space.** If `p` is a
critical point of `f`, which the negative gradient flow fixes, then the isomorphism
`unstableSetTangentEquiv g hf p t p`, whose domain is `unstableTangent g hf p`, takes its values in
`unstableTangent g hf p`. -/
theorem unstableSetTangentEquiv_apply_mem_unstableTangent {p : M}
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) (t : ℝ)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p)) :
    (unstableSetTangentEquiv g hf p t p v : E) ∈ unstableTangent g hf p := by
  have h := (unstableSetTangentEquiv g hf p t p v).property
  generalize (unstableSetTangentEquiv g hf p t p v : E) = w at h ⊢
  rwa [negGradientFlow_eq_self g hf hp t, ← unstableTangent_def] at h

/-! ### The tangent spaces of an unstable set in a box chart -/

section BoxChart

variable {p : M} {P : E →L[ℝ] E} {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
  (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
  (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
  (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
    (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))

/-- **The tangent space of an unstable set read in a box chart.** At a point `z` of the source of
`q` with `‖q z‖ < ρ` and `P (q z) = 0`, the differential of `q` at `z`, as a linear isomorphism
from the span of the tangent cone of the unstable set of `p` at `z` onto `ker P`. -/
noncomputable def unstableSetChartKerEquiv {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ)
    (hPz : P (q z) = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
      LinearMap.ker (P : E →ₗ[ℝ] E) :=
  (Submodule.equivMapOfInjective ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).toLinearMap : E →ₗ[ℝ] E)
      (isInvertible_mfderiv_chart
        (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq) hz).injective _).trans
    (LinearEquiv.ofEq _ _ (q.left_inv hz ▸
      map_span_mtangentConeAt_unstableSet_negGradientFlow_eq_ker g hf hn hq hρq hU hzρ hPz))

/-- The value of `SymplecticGeometry.unstableSetChartKerEquiv` is the differential of the chart. -/
@[simp]
theorem coe_unstableSetChartKerEquiv_apply {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ)
    (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z (v : E) :=
  (rfl)

/-- The inverse of `SymplecticGeometry.unstableSetChartKerEquiv` is the inverse of the
differential of the chart. -/
@[simp]
theorem coe_unstableSetChartKerEquiv_symm_apply {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ)
    (hPz : P (q z) = 0) (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).symm v : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse (v : E) := by
  have hv := coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hz hzρ hPz
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).symm v)
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [hv]
  exact ((isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq) hz).inverse_apply_self _).symm

/-- **The unstable tangent space read in a box chart.** If `p` lies in the source of `q`, with
`q p = 0`, and `0 < ρ`, the differential of `q` at `p`, as a linear isomorphism from
`unstableTangent g hf p` onto `ker P`: the identification
`SymplecticGeometry.unstableTangent_def` of `unstableTangent g hf p` with the span of the tangent
cone of the unstable set at `p`, followed by `SymplecticGeometry.unstableSetChartKerEquiv` at
`p`. -/
noncomputable def unstableTangentChartKerEquiv (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0) :
    unstableTangent g hf p ≃ₗ[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
  (LinearEquiv.ofEq (unstableTangent g hf p)
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E))
      (unstableTangent_def g hf p)).trans
    (unstableSetChartKerEquiv g hf hn hq hρq hU hp (by simpa [hp0]) (by simp [hp0]))

/-- The defining formula of `SymplecticGeometry.unstableTangentChartKerEquiv`. -/
theorem unstableTangentChartKerEquiv_def (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0) :
    unstableTangentChartKerEquiv g hf hn hq hρq hU hρ hp hp0 =
      (LinearEquiv.ofEq (unstableTangent g hf p)
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E))
          (unstableTangent_def g hf p)).trans
        (unstableSetChartKerEquiv g hf hn hq hρq hU hp (by simpa [hp0]) (by simp [hp0])) :=
  (rfl)

/-- The value of `SymplecticGeometry.unstableTangentChartKerEquiv` is the differential of the
chart at `p`. -/
@[simp]
theorem coe_unstableTangentChartKerEquiv_apply (hρ : 0 < ρ) (hp : p ∈ q.source)
    (hp0 : q p = 0) (v : unstableTangent g hf p) :
    (unstableTangentChartKerEquiv g hf hn hq hρq hU hρ hp hp0 v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p (v : TangentSpace 𝓘(ℝ, E) p) :=
  (rfl)

/-- **The box-chart isomorphism onto the unstable tangent space.** Let `q` be a chart of the
maximal `C^n` atlas, `n ≥ 1`, with `p` in its source and `q p = 0`, and `ρ` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in it, `q.symm w` lies in the
unstable set of `p` exactly when `P w = 0`. For a point `z` of the source of `q` with
`‖q z‖ < ρ` and `P (q z) = 0`, this is the linear isomorphism from the span of the tangent cone of
the unstable set at `z` onto `unstableTangent g hf p` given by the differential of `q` at `z`,
onto `ker P`, followed by the inverse of the differential of `q` at `p`, from `ker P` back onto
`unstableTangent g hf p`, the inverse of `SymplecticGeometry.unstableTangentChartKerEquiv`. -/
noncomputable def unstableSetBoxChartEquiv (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
      unstableTangent g hf p :=
  (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).trans
    (unstableTangentChartKerEquiv g hf hn hq hρq hU ((norm_nonneg _).trans_lt hzρ) hp hp0).symm

/-- The defining formula of `SymplecticGeometry.unstableSetBoxChartEquiv`. -/
theorem unstableSetBoxChartEquiv_def (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz =
      (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).trans
        (unstableTangentChartKerEquiv g hf hn hq hρq hU ((norm_nonneg _).trans_lt hzρ) hp
          hp0).symm :=
  (rfl)

/-- The value of `SymplecticGeometry.unstableSetBoxChartEquiv`, as a vector: the image under the
inverse of `SymplecticGeometry.unstableTangentChartKerEquiv` of the image of `v` under
`SymplecticGeometry.unstableSetChartKerEquiv` at `z`. -/
theorem coe_unstableSetBoxChartEquiv_apply (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz v :
        TangentSpace 𝓘(ℝ, E) p) =
      ((unstableTangentChartKerEquiv g hf hn hq hρq hU ((norm_nonneg _).trans_lt hzρ) hp
          hp0).symm (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz v) :
        TangentSpace 𝓘(ℝ, E) p) :=
  (rfl)

/-- **The formula of the box-chart isomorphism.** The differential of `q` at `p` sends the image
of `v` by `SymplecticGeometry.unstableSetBoxChartEquiv` to the image of `v` by the differential
of `q` at `z`. Since the differential at `p` is injective, this determines the image. -/
theorem mfderiv_unstableSetBoxChartEquiv_apply (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz v :
        TangentSpace 𝓘(ℝ, E) p) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z (v : E) := by
  rw [coe_unstableSetBoxChartEquiv_apply,
    ← coe_unstableTangentChartKerEquiv_apply g hf hn hq hρq hU ((norm_nonneg _).trans_lt hzρ)
      hp hp0,
    LinearEquiv.apply_symm_apply, coe_unstableSetChartKerEquiv_apply]

/-- **The box-chart isomorphism at the critical point is the identity**, on the underlying
vectors: at `z = p`, `SymplecticGeometry.unstableSetBoxChartEquiv` sends each vector to itself. -/
theorem unstableSetBoxChartEquiv_self_apply (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p)) :
    (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hp (by simpa [hp0]) (by simp [hp0]) v :
      TangentSpace 𝓘(ℝ, E) p) = (v : E) :=
  (isInvertible_mfderiv_chart (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq)
    hp).injective (mfderiv_unstableSetBoxChartEquiv_apply g hf hn hq hρq hU hp hp0 hp _ _ v)

/-- **The box-chart isomorphism at the critical point is the identity**: at `z = p`,
`SymplecticGeometry.unstableSetBoxChartEquiv`, preceded by the identification of
`unstableTangent g hf p` with the span of the tangent cone of the unstable set at `p`
(`SymplecticGeometry.unstableTangent_def`), is the identity of `unstableTangent g hf p`. -/
theorem unstableSetBoxChartEquiv_self (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0) :
    (LinearEquiv.ofEq (unstableTangent g hf p)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E))
        (unstableTangent_def g hf p)).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hp (by simpa [hp0]) (by simp [hp0])) =
      LinearEquiv.refl ℝ (unstableTangent g hf p) := by
  ext v
  -- `rw [LinearEquiv.trans_apply]` does not match: the two sides carry the module structures of `E`
  -- and of `TangentSpace 𝓘(ℝ, E) p`, which agree only up to unfolding.
  exact (congrArg Subtype.val (LinearEquiv.trans_apply v)).trans
    ((unstableSetBoxChartEquiv_self_apply g hf hn hq hρq hU hρ hp hp0 _).trans
      ((LinearEquiv.coe_ofEq_apply _ v).trans
        (congrArg Subtype.val (LinearEquiv.refl_apply v)).symm))

/-- **At the critical point, the box-chart isomorphism fixes every orientation**: at `z = p`,
`SymplecticGeometry.unstableSetBoxChartEquiv`, preceded by the identification of
`unstableTangent g hf p` with the span of the tangent cone of the unstable set at `p`, sends each
orientation of `unstableTangent g hf p` to itself under `Orientation.map`. -/
theorem orientation_map_unstableSetBoxChartEquiv_self (hρ : 0 < ρ) (hp : p ∈ q.source)
    (hp0 : q p = 0) {ι : Type*} (o : Orientation ℝ (unstableTangent g hf p) ι) :
    Orientation.map ι
      ((LinearEquiv.ofEq (unstableTangent g hf p)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E))
        (unstableTangent_def g hf p)).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hp (by simpa [hp0]) (by simp [hp0])))
      o = o := by
  rw [unstableSetBoxChartEquiv_self g hf hn hq hρq hU hρ hp hp0, Orientation.map_refl,
    Equiv.refl_apply]

include hU in
/-- **The box chart sees the flow stay in the unstable set.** If `z` and its image by the negative
gradient flow at time `t` both lie in the source of `q` and are sent by `q` into the closed ball
of radius `ρ`, and `P (q z) = 0`, then also `P` vanishes at the image of the flowed point by `q`:
the unstable set is invariant under the flow. -/
theorem map_chart_negGradientFlow_eq_zero {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ ≤ ρ)
    (hPz : P (q z) = 0) {t : ℝ} (hzt : negGradientFlow g hf t z ∈ q.source)
    (hztρ : ‖q (negGradientFlow g hf t z)‖ ≤ ρ) :
    P (q (negGradientFlow g hf t z)) = 0 := by
  have hzU := (hU (q z) (by simpa using hzρ)).2 hPz
  rw [q.left_inv hz] at hzU
  exact apply_chart_eq_zero_of_mem_unstableSet hU (Flow.isInvariant_unstableSet _ p t hzU) hzt hztρ

/-- **On `ker P`, the differential of the flow read in the box chart is the transport of unstable
tangent vectors.** Let `z` be a point of the source of `q` with `‖q z‖ < ρ` and `P (q z) = 0`, and
`t` a time such that the image of `z` by the negative gradient flow at time `t` lies in the
source of `q` and is sent by `q` into the open ball of radius `ρ`. For `v ∈ ker P`, the
differential at `z` of the flow at time `t`, read in `q` at `z` and at the image of `z`, sends `v`
to the image of `v` under the inverse of `SymplecticGeometry.unstableSetChartKerEquiv` at `z`,
then `SymplecticGeometry.unstableSetTangentEquiv`, then
`SymplecticGeometry.unstableSetChartKerEquiv` at the image of `z`. -/
theorem mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply {z : M} (hz : z ∈ q.source)
    (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) {t : ℝ} (hzt : negGradientFlow g hf t z ∈ q.source)
    (hztρ : ‖q (negGradientFlow g hf t z)‖ < ρ) (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (negGradientFlow g hf t z) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) z ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse : E →L[ℝ] E) v =
      unstableSetChartKerEquiv g hf hn hq hρq hU hzt hztρ
        (map_chart_negGradientFlow_eq_zero g hf hU hz hzρ.le hPz hzt hztρ.le)
        (unstableSetTangentEquiv g hf p t z
          ((unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).symm v)) := by
  rw [coe_unstableSetChartKerEquiv_apply, unstableSetTangentEquiv_apply,
    coe_unstableSetChartKerEquiv_symm_apply]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
  exact ContinuousLinearMap.comp_apply _ _ _

/-- **The flow is compatible with the reading of the unstable tangent spaces in a box chart, on
orientations.** Let `z` be a point of the source of `q` with `‖q z‖ < ρ` and `P (q z) = 0`, and
`s` a time such that, for every `u` between `0` and `s`, the image of `z` by the negative gradient
flow at time `u` lies in the source of `q` and is sent by `q` into the open ball of radius `ρ`.
Then `SymplecticGeometry.unstableSetTangentEquiv` from `z` to its image at time `s`, followed by
`SymplecticGeometry.unstableSetChartKerEquiv` at that image, sends each orientation of the
tangent space of the unstable set at `z`, indexed by a type whose cardinality is its dimension, to
the same orientation of `ker P` as `SymplecticGeometry.unstableSetChartKerEquiv` at `z`. -/
theorem orientation_map_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv {z : M}
    (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) {s : ℝ}
    (hsrc : ∀ u ∈ Set.uIcc 0 s,
      negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ)
    {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)))
    (o : Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) ι) :
    Orientation.map ι ((unstableSetTangentEquiv g hf p s z).trans
        (unstableSetChartKerEquiv g hf hn hq hρq hU (hsrc s Set.right_mem_uIcc).1
          (hsrc s Set.right_mem_uIcc).2
          (map_chart_negGradientFlow_eq_zero g hf hU hz hzρ.le hPz (hsrc s Set.right_mem_uIcc).1
            (hsrc s Set.right_mem_uIcc).2.le))) o =
      Orientation.map ι (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz) o := by
  have hq1 : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq
  set Kz := unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz
  -- the reading in `q` of the differential at `z` of the flow at time `u`, restricted to `ker P`
  let L (u : Set.uIcc (0 : ℝ) s) :
      LinearMap.ker (P : E →ₗ[ℝ] E) →L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q (negGradientFlow g hf u z) ∘L
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf u) z ∘L
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse : E →L[ℝ] E).restrict fun v hv ↦
      (congrArg (· ∈ LinearMap.ker (P : E →ₗ[ℝ] E))
        (mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply g hf hn hq hρq hU hz hzρ hPz
          (hsrc u u.prop).1 (hsrc u u.prop).2 ⟨v, hv⟩)).mpr (Submodule.coe_mem _)
  have hL (u : Set.uIcc (0 : ℝ) s) (v : LinearMap.ker (P : E →ₗ[ℝ] E)) :
      L u v = unstableSetChartKerEquiv g hf hn hq hρq hU (hsrc u u.prop).1 (hsrc u u.prop).2
        (map_chart_negGradientFlow_eq_zero g hf hU hz hzρ.le hPz (hsrc u u.prop).1
          (hsrc u u.prop).2.le) (unstableSetTangentEquiv g hf p u z (Kz.symm v)) := by
    ext
    simp only [L, ContinuousLinearMap.coe_restrict_apply]
    exact mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply g hf hn hq hρq hU hz hzρ hPz
      (hsrc u u.prop).1 (hsrc u u.prop).2 v
  have hLc : Continuous L := ContinuousLinearMap.continuous_restrict
    (continuousOn_mfderiv_comp_mfderiv_comp_inverse_of_mem_maximalAtlas
      (G := ⇑(negGradientFlow g hf))
      (fun u _ ↦ contMDiff_negGradientFlow_uncurry g hf le_rfl (by exact_mod_cast hf) (u, z)) hq1
      fun u hu ↦ (hsrc u hu).1).domRestrict _
  have hinj (u : Set.uIcc (0 : ℝ) s) : Function.Injective (L u) := fun a b h ↦ by
    rw [hL, hL] at h
    exact Kz.symm.injective ((unstableSetTangentEquiv g hf p u z).injective
      ((unstableSetChartKerEquiv g hf hn hq hρq hU _ _ _).injective h))
  have h0 : (L ⟨0, Set.left_mem_uIcc⟩ : _ →ₗ[ℝ] _) =
      (LinearEquiv.refl ℝ (LinearMap.ker (P : E →ₗ[ℝ] E))).toLinearMap := by
    ext v
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrict_apply,
      Flow.mfderiv_comp_mfderiv_zero_comp_inverse hq1 hz, ContinuousLinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.refl_apply]
  have hs : (L ⟨s, Set.right_mem_uIcc⟩ : _ →ₗ[ℝ] _) =
      (Kz.symm.trans ((unstableSetTangentEquiv g hf p s z).trans
        (unstableSetChartKerEquiv g hf hn hq hρq hU (hsrc s Set.right_mem_uIcc).1
          (hsrc s Set.right_mem_uIcc).2
          (map_chart_negGradientFlow_eq_zero g hf hU hz hzρ.le hPz (hsrc s Set.right_mem_uIcc).1
            (hsrc s Set.right_mem_uIcc).2.le)))).toLinearMap := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, hL, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply]
  have : PreconnectedSpace (Set.uIcc (0 : ℝ) s) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  have h := Orientation.map_eq_map_of_continuous hLc hinj h0 hs (hι.trans Kz.finrank_eq)
    (Orientation.map ι Kz o)
  rw [Orientation.map_refl, Equiv.refl_apply, ← Orientation.map_trans, ← LinearEquiv.trans_assoc,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_trans] at h
  exact h.symm

/-- **The flow is compatible with the box-chart isomorphism onto the unstable tangent space, on
orientations.** Let `p` lie in the source of `q` with `q p = 0`, `z` be a point of the source of
`q` with `‖q z‖ < ρ` and `P (q z) = 0`, and `s` a time such that, for every `u` between `0` and
`s`, the image of `z` by the negative gradient flow at time `u` lies in the source of `q` and is
sent by `q` into the open ball of radius `ρ`. Then `SymplecticGeometry.unstableSetTangentEquiv`
from `z` to its image at time `s`, followed by `SymplecticGeometry.unstableSetBoxChartEquiv` at
that image, sends each orientation of the tangent space of the unstable set at `z`, indexed by a
type whose cardinality is its dimension, to the same orientation of `unstableTangent g hf p` as
`SymplecticGeometry.unstableSetBoxChartEquiv` at `z`. -/
theorem orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv (hp : p ∈ q.source)
    (hp0 : q p = 0) {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) {s : ℝ}
    (hsrc : ∀ u ∈ Set.uIcc 0 s,
      negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ)
    {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)))
    (o : Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) ι) :
    Orientation.map ι ((unstableSetTangentEquiv g hf p s z).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 (hsrc s Set.right_mem_uIcc).1
          (hsrc s Set.right_mem_uIcc).2
          (map_chart_negGradientFlow_eq_zero g hf hU hz hzρ.le hPz (hsrc s Set.right_mem_uIcc).1
            (hsrc s Set.right_mem_uIcc).2.le))) o =
      Orientation.map ι (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz) o := by
  rw [unstableSetBoxChartEquiv_def, unstableSetBoxChartEquiv_def, ← LinearEquiv.trans_assoc,
    Orientation.map_trans ((unstableSetTangentEquiv g hf p s z).trans _) _ o,
    Orientation.map_trans (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz) _ o,
    orientation_map_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv g hf hn hq hρq hU hz
      hzρ hPz hsrc hι]

/-- **The box-chart isomorphism depends only on the base point and the vector.** For two base
points `z = z'`, two vectors with the same underlying element of `E`, and any two smoothness
classes of the maximal atlas containing `q`, the box-chart isomorphisms send them to the same
vector of `unstableTangent g hf p`. -/
theorem unstableSetBoxChartEquiv_apply_congr {m : ℕ} (hm : 1 ≤ m)
    (hq' : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) m M) (hp : p ∈ q.source) (hp0 : q p = 0)
    {z z' : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) (hz' : z' ∈ q.source)
    (hzρ' : ‖q z'‖ < ρ) (hPz' : P (q z') = 0) (hzz : z = z')
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z))
    (v' : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z'))
    (hv : (v : E) = v') :
    unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz v =
      unstableSetBoxChartEquiv g hf hm hq' hρq hU hp hp0 hz' hzρ' hPz' v' := by
  subst hzz
  refine Subtype.ext ((isInvertible_mfderiv_chart
    (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq) hp).injective ?_)
  rw [mfderiv_unstableSetBoxChartEquiv_apply, mfderiv_unstableSetBoxChartEquiv_apply, hv]

/-- **The transport and the box-chart isomorphism compose along the flow.** The transport from `z`
for the time `s`, then the transport from its image for the time `t`, followed by the box-chart
isomorphism at the image of `z` at time `t + s`, is the transport from `z` for the time `t + s`
followed by the box-chart isomorphism there. -/
theorem unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_add (hp : p ∈ q.source)
    (hp0 : q p = 0) {z : M} (s t : ℝ)
    (h₁ : negGradientFlow g hf t (negGradientFlow g hf s z) ∈ q.source)
    (h₁ρ : ‖q (negGradientFlow g hf t (negGradientFlow g hf s z))‖ < ρ)
    (h₁P : P (q (negGradientFlow g hf t (negGradientFlow g hf s z))) = 0)
    (h₂ : negGradientFlow g hf (t + s) z ∈ q.source)
    (h₂ρ : ‖q (negGradientFlow g hf (t + s) z)‖ < ρ)
    (h₂P : P (q (negGradientFlow g hf (t + s) z)) = 0) :
    (unstableSetTangentEquiv g hf p s z).trans ((unstableSetTangentEquiv g hf p t
        (negGradientFlow g hf s z)).trans
          (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 h₁ h₁ρ h₁P)) =
      (unstableSetTangentEquiv g hf p (t + s) z).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 h₂ h₂ρ h₂P) :=
  LinearEquiv.ext fun v ↦ unstableSetBoxChartEquiv_apply_congr g hf hn hq hρq hU hn hq hp hp0
    h₁ h₁ρ h₁P h₂ h₂ρ h₂P (Flow.map_add _ t s z).symm _ _
    (unstableSetTangentEquiv_add_apply g hf p t s z v).symm

/-- **Two times in one box chart give the same orientations.** Let `s₁` and `s₂` be times such
that, for every `u` between them, the image of `z` by the negative gradient flow at time `u` lies
in the source of `q` and is sent by `q` into the open ball of radius `ρ`, and `P` vanishes at the
readings of the images at the times `s₁` and `s₂`. Then the transport from `z` for the time `s₁`
followed by the box-chart isomorphism there, and the same for `s₂`, send each orientation of the
tangent space of the unstable set at `z`, indexed by a type of cardinality the dimension of
`unstableTangent g hf p`, to the same orientation of `unstableTangent g hf p`. -/
theorem orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq
    (hp : p ∈ q.source) (hp0 : q p = 0) {z : M} {s₁ s₂ : ℝ}
    (hsrc : ∀ u ∈ Set.uIcc s₁ s₂,
      negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ)
    (hP₁ : P (q (negGradientFlow g hf s₁ z)) = 0) (hP₂ : P (q (negGradientFlow g hf s₂ z)) = 0)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ (unstableTangent g hf p))
    (o : Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) ι) :
    Orientation.map ι ((unstableSetTangentEquiv g hf p s₁ z).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 (hsrc s₁ Set.left_mem_uIcc).1
          (hsrc s₁ Set.left_mem_uIcc).2 hP₁)) o =
      Orientation.map ι ((unstableSetTangentEquiv g hf p s₂ z).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 (hsrc s₂ Set.right_mem_uIcc).1
          (hsrc s₂ Set.right_mem_uIcc).2 hP₂)) o := by
  obtain ⟨d, rfl⟩ : ∃ d, s₂ = d + s₁ := ⟨s₂ - s₁, by ring⟩
  have hy := hsrc s₁ Set.left_mem_uIcc
  have hsrc' : ∀ u ∈ Set.uIcc 0 d, negGradientFlow g hf u (negGradientFlow g hf s₁ z) ∈ q.source ∧
      ‖q (negGradientFlow g hf u (negGradientFlow g hf s₁ z))‖ < ρ := by
    intro u hu
    rw [← Flow.map_add]
    exact hsrc _ (by simpa using Set.mem_image_of_mem (· + s₁) hu)
  have h := orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv g hf hn hq hρq
    hU hp hp0 hy.1 hy.2 hP₁ hsrc'
    (hι.trans (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hy.1 hy.2 hP₁).finrank_eq.symm)
    (Orientation.map ι (unstableSetTangentEquiv g hf p s₁ z) o)
  rw [← Orientation.map_trans, ← Orientation.map_trans,
    unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_add g hf hn hq hρq hU hp hp0 s₁ d _ _ _
      (hsrc _ Set.right_mem_uIcc).1 (hsrc _ Set.right_mem_uIcc).2 hP₂] at h
  exact h.symm


end BoxChart

/-! ### Two box charts give the same orientations near the critical point -/

section TwoBoxCharts

variable {p : M} {n : ℕ} (hn : 1 ≤ n) {P₁ P₂ : E →L[ℝ] E} {q₁ q₂ : OpenPartialHomeomorph M E}
  (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
  {ρ₁ ρ₂ : ℝ} (hρq₁ : Metric.closedBall (0 : E) ρ₁ ⊆ q₁.target)
  (hρq₂ : Metric.closedBall (0 : E) ρ₂ ⊆ q₂.target)
  (hU₁ : ∀ w ∈ Metric.closedBall (0 : E) ρ₁,
    (q₁.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P₁ w = 0))
  (hU₂ : ∀ w ∈ Metric.closedBall (0 : E) ρ₂,
    (q₂.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P₂ w = 0))

include hq₁ in
/-- The box-chart isomorphism of `q₂` read in the chart `q₁`: the derivative of the transition map
from `q₁` to `q₂` at `q₁ z`, applied to the image of `v` by the derivative of `q₁` at `z`, is its
derivative at `0` applied to the image under the derivative of `q₁` at `p` of the image of `v`
by the box-chart isomorphism of `q₂`. -/
private theorem fderiv_symm_trans_mfderiv_eq (hp₁ : p ∈ q₁.source) (hp₁0 : q₁ p = 0)
    (hp₂ : p ∈ q₂.source) (hp₂0 : q₂ p = 0) {z : M} (hz₁ : z ∈ q₁.source)
    (hz₂ : z ∈ q₂.source) (hzρ₂ : ‖q₂ z‖ < ρ₂) (hPz₂ : P₂ (q₂ z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    fderiv ℝ (q₁.symm.trans q₂) (q₁ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ z (v : E)) =
      fderiv ℝ (q₁.symm.trans q₂) 0 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ p
        (unstableSetBoxChartEquiv g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂ hzρ₂ hPz₂ v :
          TangentSpace 𝓘(ℝ, E) p)) := by
  have hchain {y : M} (hy : y ∈ q₁.source) :=
    mfderiv_eq_fderiv_comp_of_eqOn (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq₁)
      (f := q₂) (h := q₁.symm.trans q₂) (fun x hx ↦ by simp [q₁.left_inv hx]) hy
  have h₁ := DFunLike.congr_fun (hchain hz₁) v.val
  have h₂ := DFunLike.congr_fun (hchain hp₁)
    (unstableSetBoxChartEquiv g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂ hzρ₂ hPz₂ v).val
  rw [hp₁0] at h₂
  exact h₁.symm.trans ((mfderiv_unstableSetBoxChartEquiv_apply g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂
    hzρ₂ hPz₂ v).symm.trans h₂)

/-- **The box-chart orientations do not depend on the chart.** Let `q₁` and `q₂` be two box charts
at the same point `p`, each as in `SymplecticGeometry.unstableSetBoxChartEquiv`, with projections
`P₁`, `P₂` and radii `ρ₁`, `ρ₂`. Then every point `z` of some neighbourhood of `p`, in both chart
sources with `‖q₁ z‖ < ρ₁`, `P₁ (q₁ z) = 0`, `‖q₂ z‖ < ρ₂` and `P₂ (q₂ z) = 0`, has this
property: the box-chart isomorphisms of `q₁` and of `q₂` at `z` send each orientation of the
tangent space of the unstable set of `p` at `z`, indexed by a type of cardinality the dimension of
`unstableTangent g hf p`, to the same orientation of `unstableTangent g hf p`. -/
theorem eventually_orientation_map_unstableSetBoxChartEquiv_eq (hp₁ : p ∈ q₁.source)
    (hp₁0 : q₁ p = 0) (hp₂ : p ∈ q₂.source) (hp₂0 : q₂ p = 0) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ (unstableTangent g hf p)) :
    ∀ᶠ z in 𝓝 p, ∀ (hz₁ : z ∈ q₁.source) (hzρ₁ : ‖q₁ z‖ < ρ₁) (hPz₁ : P₁ (q₁ z) = 0)
      (hz₂ : z ∈ q₂.source) (hzρ₂ : ‖q₂ z‖ < ρ₂) (hPz₂ : P₂ (q₂ z) = 0)
      (o : Orientation ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) ι),
      Orientation.map ι (unstableSetBoxChartEquiv g hf hn hq₁ hρq₁ hU₁ hp₁ hp₁0 hz₁ hzρ₁ hPz₁) o =
        Orientation.map ι
          (unstableSetBoxChartEquiv g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂ hzρ₂ hPz₂) o := by
  -- If a radius is not positive, no point satisfies the hypotheses.
  rcases le_or_gt ρ₂ 0 with hρ₂ | hρ₂
  · exact Filter.Eventually.of_forall fun z _ _ _ _ hzρ₂ ↦
      absurd ((norm_nonneg _).trans_lt hzρ₂) hρ₂.not_gt
  rcases le_or_gt ρ₁ 0 with hρ₁ | hρ₁
  · exact Filter.Eventually.of_forall fun z _ hzρ₁ ↦
      absurd ((norm_nonneg _).trans_lt hzρ₁) hρ₁.not_gt
  set τ := q₁.symm.trans q₂ with hτ
  have hp₁s : q₁.symm 0 = p := by rw [← hp₁0, q₁.left_inv hp₁]
  have h0τ : (0 : E) ∈ τ.source := by
    simp only [hτ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, hp₁s]
    exact ⟨hp₁0 ▸ q₁.map_source hp₁, hp₂⟩
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨A₀, hA₀⟩ := exists_hasFDerivAt_symm_trans hn0 hq₁ hq₂ h0τ
  -- A ball around `0` on which the transition map is defined and lands in the ball of radius `ρ₂`.
  have hO := τ.isOpen_inter_preimage (Metric.isOpen_ball (x := (0 : E)) (ε := ρ₂))
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO 0
    ⟨h0τ, by simpa [hτ, hp₁s, hp₂0] using hρ₂⟩
  set r' := min r ρ₁
  have hr' : 0 < r' := lt_min hr hρ₁
  set K := LinearMap.ker (P₁ : E →ₗ[ℝ] E)
  set S : Set E := (K : Set E) ∩ Metric.ball 0 r'
  -- The facts on a point `w` of the local unstable disc `S` that the proof uses.
  have hS {w : E} (hw : w ∈ S) : w ∈ τ.source ∧ w ∈ q₁.target ∧ q₁.symm w ∈ q₂.source ∧
      ‖q₂ (q₁.symm w)‖ < ρ₂ ∧ P₂ (q₂ (q₁.symm w)) = 0 ∧ ‖q₁ (q₁.symm w)‖ < ρ₁ ∧
      P₁ (q₁ (q₁.symm w)) = 0 := by
    have hwO := hrO (Metric.ball_subset_ball (min_le_left r ρ₁) hw.2)
    have hwt : w ∈ q₁.target := by
      simpa only [hτ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm] using hwO.1.1
    have hP₁ : P₁ w = 0 := hw.1
    have hwρ₁ : ‖w‖ < ρ₁ := (mem_ball_zero_iff.1 hw.2).trans_le (min_le_right r ρ₁)
    have hw₂ : q₁.symm w ∈ q₂.source := hwO.1.2
    have hwρ₂ : ‖q₂ (q₁.symm w)‖ < ρ₂ := mem_ball_zero_iff.1 hwO.2
    refine ⟨hwO.1, hwt, hw₂, hwρ₂, ?_, by rwa [q₁.right_inv hwt], by rwa [q₁.right_inv hwt]⟩
    refine (hU₂ _ (Metric.mem_closedBall.2 (by simpa using hwρ₂.le))).1 ?_
    rw [q₂.left_inv hw₂]
    exact (hU₁ w (Metric.mem_closedBall.2 (by simpa using hwρ₁.le))).2 hP₁
  -- The family of linear maps `A₀⁻¹ ∘ dτ_w` over `S`, which preserves `K`.
  let L (x : S) : E →L[ℝ] E := (A₀.symm : E →L[ℝ] E).comp (fderiv ℝ τ x)
  have hL (x : S) (u : E) : L x u = A₀.symm (fderiv ℝ τ x u) := rfl
  -- On the image of `v` by the derivative of `q₁` at `z`, the map at `q₁ z` is the derivative of
  -- `q₁` at `p` after the box-chart isomorphism of `q₂`.
  have hLz {z : M} (hz₁ : z ∈ q₁.source) (hz₂ : z ∈ q₂.source)
      (hzρ₂ : ‖q₂ z‖ < ρ₂) (hPz₂ : P₂ (q₂ z) = 0)
      (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
      A₀.symm (fderiv ℝ τ (q₁ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ z (v : E))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ p
          (unstableSetBoxChartEquiv g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂ hzρ₂ hPz₂ v :
            TangentSpace 𝓘(ℝ, E) p) := by
    rw [fderiv_symm_trans_mfderiv_eq g hf hn hq₁ hq₂ hρq₂ hU₂ hp₁ hp₁0 hp₂ hp₂0 hz₁ hz₂ hzρ₂
      hPz₂ v, hA₀.fderiv]
    exact A₀.symm_apply_apply _
  have hK {u : TangentSpace 𝓘(ℝ, E) p} (hu : u ∈ unstableTangent g hf p) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ p u ∈ K := by
    rw [unstableTangent_def] at hu
    rw [← coe_unstableSetChartKerEquiv_apply g hf hn hq₁ hρq₁ hU₁ hp₁ (by simpa [hp₁0])
      (by simp [hp₁0]) ⟨u, hu⟩]
    exact Subtype.property _
  have hLK (x : S) : ∀ k ∈ K, L x k ∈ K := by
    intro k hk
    obtain ⟨w, hw⟩ := x
    obtain ⟨-, hwt, hw₂, hwρ₂, hPw₂, hwρ₁, hPw₁⟩ := hS hw
    set v :=
      (unstableSetChartKerEquiv g hf hn hq₁ hρq₁ hU₁ (q₁.map_target hwt) hwρ₁ hPw₁).symm ⟨k, hk⟩
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q₁ (q₁.symm w) (v : E) = k := by
      rw [← coe_unstableSetChartKerEquiv_apply g hf hn hq₁ hρq₁ hU₁ (q₁.map_target hwt) hwρ₁ hPw₁,
        LinearEquiv.apply_symm_apply]
    have h := hLz (q₁.map_target hwt) hw₂ hwρ₂ hPw₂ v
    simp only [hv, q₁.right_inv hwt] at h
    rw [hL]
    dsimp only
    rw [h]
    exact hK (Subtype.property _)
  let L' (x : S) : K →L[ℝ] K := (L x).restrict (hLK x)
  -- The family `L'` is continuous and injective.
  have hLc : Continuous L := by
    have h := (contDiffOn_symm_trans_of_mem_maximalAtlas hq₁ hq₂).continuousOn_fderiv_of_isOpen
      τ.open_source (by exact_mod_cast hn)
    exact continuous_const.clm_comp
      (h.comp_continuous continuous_subtypeVal fun x ↦ (hS x.property).1)
  have hL'c : Continuous L' := ContinuousLinearMap.continuous_restrict hLc hLK
  have hinj (x : S) : Function.Injective (L' x) := by
    intro a b hab
    obtain ⟨B, hB⟩ := exists_hasFDerivAt_symm_trans hn0 hq₁ hq₂ (hS x.property).1
    have h := congrArg Subtype.val hab
    rw [ContinuousLinearMap.coe_restrict_apply, ContinuousLinearMap.coe_restrict_apply, hL, hL,
      hB.fderiv] at h
    exact Subtype.ext (B.injective (A₀.symm.injective h))
  -- The local unstable disc `S` is convex, hence preconnected.
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1
    ((Submodule.convex K).inter (convex_ball 0 r')).isPreconnected
  filter_upwards [(q₁.continuousAt hp₁).preimage_mem_nhds (Metric.ball_mem_nhds (q₁ p) hr')]
    with z hzS hz₁ hzρ₁ hPz₁ hz₂ hzρ₂ hPz₂ o
  rw [Set.mem_preimage, hp₁0] at hzS
  have hzS' : q₁ z ∈ S := ⟨hPz₁, hzS⟩
  set K₁ := unstableSetChartKerEquiv g hf hn hq₁ hρq₁ hU₁ hz₁ hzρ₁ hPz₁
  set C := unstableTangentChartKerEquiv g hf hn hq₁ hρq₁ hU₁ hρ₁ hp₁ hp₁0
  have hC := coe_unstableTangentChartKerEquiv_apply g hf hn hq₁ hρq₁ hU₁ hρ₁ hp₁ hp₁0
  set A₂ := unstableSetBoxChartEquiv g hf hn hq₂ hρq₂ hU₂ hp₂ hp₂0 hz₂ hzρ₂ hPz₂
  have h₁ :
      (unstableSetBoxChartEquiv g hf hn hq₁ hρq₁ hU₁ hp₁ hp₁0 hz₁ hzρ₁ hPz₁).trans C = K₁ := by
    ext v
    rw [LinearEquiv.trans_apply, hC, mfderiv_unstableSetBoxChartEquiv_apply,
      coe_unstableSetChartKerEquiv_apply]
  have h := Orientation.map_eq_map_of_continuous hL'c hinj (x₀ := ⟨0, K.zero_mem, by simpa⟩)
    (x₁ := ⟨q₁ z, hzS'⟩) (S := LinearEquiv.refl ℝ K) (T := K₁.symm.trans (A₂.trans C))
    (LinearMap.ext fun k ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrict_apply, hL, hA₀.fderiv]
      simp)
    (LinearMap.ext fun k ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrict_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.trans_apply, hL, hC, ← hLz hz₁ hz₂ hzρ₂ hPz₂,
        ← coe_unstableSetChartKerEquiv_apply g hf hn hq₁ hρq₁ hU₁ hz₁ hzρ₁ hPz₁,
        LinearEquiv.apply_symm_apply])
    (hι.trans C.finrank_eq) (Orientation.map ι K₁ o)
  rw [Orientation.map_refl, Equiv.refl_apply] at h
  apply (Orientation.map ι C).injective
  rw [← Orientation.map_trans, ← Orientation.map_trans, h₁, h, ← Orientation.map_trans,
    ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]

end TwoBoxCharts

/-! ### The orientations of the unstable manifolds -/

section Orientation

variable {p : M}

/-- **Box charts at `p` and times far enough back give the same orientations.** Let `z` lie in the
unstable set of `p`, and take two box charts `q₁` and `q₂` at `p`, each as in
`SymplecticGeometry.unstableSetBoxChartEquiv`, and times `s₁` and `s₂` such that the orbit of `z`
lies in the open ball of `q₁` at every time `u ≤ s₁`, and in that of `q₂` at every time
`u ≤ s₂`. Then the transport from `z` for the time `s₁` followed by the box-chart isomorphism of
`q₁`, and the same for `s₂` and `q₂`, send each orientation of the tangent space of the unstable
set at `z`, indexed by a type of cardinality the dimension of `unstableTangent g hf p`, to the same
orientation of `unstableTangent g hf p`. -/
theorem orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq_of_forall_le
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {P₁ P₂ : E →L[ℝ] E}
    {q₁ q₂ : OpenPartialHomeomorph M E}
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n₁ M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n₂ M)
    {ρ₁ ρ₂ : ℝ} (hρq₁ : Metric.closedBall (0 : E) ρ₁ ⊆ q₁.target)
    (hρq₂ : Metric.closedBall (0 : E) ρ₂ ⊆ q₂.target)
    (hU₁ : ∀ w ∈ Metric.closedBall (0 : E) ρ₁,
      (q₁.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P₁ w = 0))
    (hU₂ : ∀ w ∈ Metric.closedBall (0 : E) ρ₂,
      (q₂.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P₂ w = 0))
    (hp₁ : p ∈ q₁.source) (hp₁0 : q₁ p = 0) (hp₂ : p ∈ q₂.source) (hp₂0 : q₂ p = 0)
    {s₁ s₂ : ℝ}
    (hs₁ : ∀ u ≤ s₁, negGradientFlow g hf u z ∈ q₁.source ∧ ‖q₁ (negGradientFlow g hf u z)‖ < ρ₁)
    (hs₂ : ∀ u ≤ s₂, negGradientFlow g hf u z ∈ q₂.source ∧ ‖q₂ (negGradientFlow g hf u z)‖ < ρ₂)
    (hP₁ : P₁ (q₁ (negGradientFlow g hf s₁ z)) = 0) (hP₂ : P₂ (q₂ (negGradientFlow g hf s₂ z)) = 0)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ (unstableTangent g hf p))
    (o : Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) ι) :
    Orientation.map ι ((unstableSetTangentEquiv g hf p s₁ z).trans
        (unstableSetBoxChartEquiv g hf hn₁ hq₁ hρq₁ hU₁ hp₁ hp₁0 (hs₁ s₁ le_rfl).1
          (hs₁ s₁ le_rfl).2 hP₁)) o =
      Orientation.map ι ((unstableSetTangentEquiv g hf p s₂ z).trans
        (unstableSetBoxChartEquiv g hf hn₂ hq₂ hρq₂ hU₂ hp₂ hp₂0 (hs₂ s₂ le_rfl).1
          (hs₂ s₂ le_rfl).2 hP₂)) o := by
  have hq₁' : q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn₁) hq₁
  have hq₂' : q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn₂) hq₂
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.1 ((Flow.mem_unstableSet.1 hz).eventually
    (eventually_orientation_map_unstableSetBoxChartEquiv_eq g hf le_rfl hq₁' hq₂' hρq₁ hρq₂ hU₁
      hU₂ hp₁ hp₁0 hp₂ hp₂0 hι))
  set T := min T₀ (min s₁ s₂)
  have hT₁ : T ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hT₂ : T ≤ s₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hy₁ := hs₁ T hT₁
  have hy₂ := hs₂ T hT₂
  have hyU := Flow.isInvariant_unstableSet _ p T hz
  have hPy₁ := apply_chart_eq_zero_of_mem_unstableSet hU₁ hyU hy₁.1 hy₁.2.le
  have hPy₂ := apply_chart_eq_zero_of_mem_unstableSet hU₂ hyU hy₂.1 hy₂.2.le
  have hle {s : ℝ} (hTs : T ≤ s) {u : ℝ} (hu : u ∈ Set.uIcc s T) : u ≤ s := by
    rw [Set.uIcc_of_ge hTs] at hu
    exact hu.2
  rw [orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq g hf hn₁ hq₁
      hρq₁ hU₁ hp₁ hp₁0 (s₂ := T) (fun u hu ↦ hs₁ u (hle hT₁ hu)) hP₁ hPy₁ hι,
    orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq g hf hn₂ hq₂
      hρq₂ hU₂ hp₂ hp₂0 (s₂ := T) (fun u hu ↦ hs₂ u (hle hT₂ hu)) hP₂ hPy₂ hι,
    Orientation.map_trans, Orientation.map_trans]
  have e₁ : unstableSetBoxChartEquiv g hf hn₁ hq₁ hρq₁ hU₁ hp₁ hp₁0 hy₁.1 hy₁.2 hPy₁ =
      unstableSetBoxChartEquiv g hf le_rfl hq₁' hρq₁ hU₁ hp₁ hp₁0 hy₁.1 hy₁.2 hPy₁ :=
    LinearEquiv.ext fun v ↦ unstableSetBoxChartEquiv_apply_congr g hf hn₁ hq₁ hρq₁ hU₁ le_rfl hq₁'
      hp₁ hp₁0 _ _ _ _ _ _ rfl v v rfl
  have e₂ : unstableSetBoxChartEquiv g hf hn₂ hq₂ hρq₂ hU₂ hp₂ hp₂0 hy₂.1 hy₂.2 hPy₂ =
      unstableSetBoxChartEquiv g hf le_rfl hq₂' hρq₂ hU₂ hp₂ hp₂0 hy₂.1 hy₂.2 hPy₂ :=
    LinearEquiv.ext fun v ↦ unstableSetBoxChartEquiv_apply_congr g hf hn₂ hq₂ hρq₂ hU₂ le_rfl hq₂'
      hp₂ hp₂0 _ _ _ _ _ _ rfl v v rfl
  rw [e₁, e₂]
  exact hT₀ T (min_le_left _ _) hy₁.1 hy₁.2 hPy₁ hy₂.1 hy₂.2 hPy₂ _

variable (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)

/-! The box chart at `p`, and for each point of the unstable set the time, with which
`SymplecticGeometry.unstableSetOrientation` is defined. They are chosen once, here; the rest of
the file uses them only through the lemmas below, and the orientation does not depend on them
(`SymplecticGeometry.orientation_map_unstableSetOrientation`). -/

/-- The box chart at `p` with which `SymplecticGeometry.unstableSetOrientation` is defined. -/
private noncomputable def unstableSetOrientationChart : OpenPartialHomeomorph M E :=
  (exists_isNegGradientBallChart (g := g) (hf := hf) hp).choose

/-- The projection of `SymplecticGeometry.unstableSetOrientationChart`. -/
private noncomputable def unstableSetOrientationProj : E →L[ℝ] E :=
  (exists_isNegGradientBallChart (g := g) (hf := hf) hp).choose_spec.choose

/-- The radius of `SymplecticGeometry.unstableSetOrientationChart`. -/
private noncomputable def unstableSetOrientationRadius : ℝ :=
  (exists_isNegGradientBallChart (g := g) (hf := hf) hp).choose_spec.choose_spec.choose

private theorem unstableSetOrientationChart_spec :
    IsNegGradientBallChart g hf p (unstableSetOrientationChart g hf hp)
      (unstableSetOrientationProj g hf hp) (unstableSetOrientationRadius g hf hp) :=
  (exists_isNegGradientBallChart (g := g) (hf := hf) hp).choose_spec.choose_spec.choose_spec

/-- A time before which the orbit of a point `z` of the unstable set of `p` stays in the ball of
`SymplecticGeometry.unstableSetOrientationChart`. -/
private noncomputable def unstableSetOrientationTime {z : M}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p) : ℝ :=
  (Filter.eventually_atBot.1
    ((negGradientFlow g hf).eventually_atBot_mem_source_norm_lt_of_mem_unstableSet hz
      (unstableSetOrientationChart_spec g hf hp).mem_source
      (unstableSetOrientationChart_spec g hf hp).apply_self
      (unstableSetOrientationChart_spec g hf hp).pos)).choose

private theorem forall_le_unstableSetOrientationTime {z : M}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p) :
    ∀ u ≤ unstableSetOrientationTime g hf hp hz,
      negGradientFlow g hf u z ∈ (unstableSetOrientationChart g hf hp).source ∧
        ‖unstableSetOrientationChart g hf hp (negGradientFlow g hf u z)‖ <
          unstableSetOrientationRadius g hf hp :=
  (Filter.eventually_atBot.1
    ((negGradientFlow g hf).eventually_atBot_mem_source_norm_lt_of_mem_unstableSet hz
      (unstableSetOrientationChart_spec g hf hp).mem_source
      (unstableSetOrientationChart_spec g hf hp).apply_self
      (unstableSetOrientationChart_spec g hf hp).pos)).choose_spec

/-- **The orientation of an unstable manifold.** Let `p` be a nondegenerate critical point of `f`
and `o` an orientation of `unstableTangent g hf p`, indexed by `Fin` of the Morse index of `p`. For
a point `z` of the unstable set of `p`, this is the orientation of the tangent space of the
unstable set at `z` (the span of its tangent cone) obtained by flowing `z` backward until its orbit
stays in the ball of a box chart at `p`, and pulling `o` back along the transport
`SymplecticGeometry.unstableSetTangentEquiv` followed by the box-chart isomorphism
`SymplecticGeometry.unstableSetBoxChartEquiv`. It depends on no choice: see
`SymplecticGeometry.orientation_map_unstableSetOrientation`. -/
noncomputable def unstableSetOrientation
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) :
    Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z))
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) :=
  have hs := forall_le_unstableSetOrientationTime g hf hp hz _ le_rfl
  (Orientation.map _
    ((unstableSetTangentEquiv g hf p (unstableSetOrientationTime g hf hp hz) z).trans
    (unstableSetBoxChartEquiv g hf le_rfl
      (unstableSetOrientationChart_spec g hf hp).mem_maximalAtlas
      (unstableSetOrientationChart_spec g hf hp).closedBall_subset_target
      (unstableSetOrientationChart_spec g hf hp).mem_unstableSet_iff
      (unstableSetOrientationChart_spec g hf hp).mem_source
      (unstableSetOrientationChart_spec g hf hp).apply_self hs.1 hs.2
      (apply_chart_eq_zero_of_mem_unstableSet
        (unstableSetOrientationChart_spec g hf hp).mem_unstableSet_iff
        (Flow.isInvariant_unstableSet _ p _ hz) hs.1 hs.2.le)))).symm o

/-- **The orientation of an unstable manifold is read through any box chart.** Let `q` be a box
chart at `p`, as in `SymplecticGeometry.unstableSetBoxChartEquiv`, and `s` a time such that the
orbit of `z` lies in the open ball of `q` at every time `u ≤ s`. Then the transport from `z` for the
time `s`, followed by the box-chart isomorphism of `q` there, sends
`SymplecticGeometry.unstableSetOrientation g hf hp o hz` to `o`. -/
theorem orientation_map_unstableSetOrientation
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) {n : ℕ} (hn : 1 ≤ n)
    {P : E →L[ℝ] E} {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    {ρ : ℝ} (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
      (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))
    (hpq : p ∈ q.source) (hp0 : q p = 0) {s : ℝ}
    (hs : ∀ u ≤ s, negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ) :
    Orientation.map _ ((unstableSetTangentEquiv g hf p s z).trans
        (unstableSetBoxChartEquiv g hf hn hq hρq hU hpq hp0 (hs s le_rfl).1 (hs s le_rfl).2
          (apply_chart_eq_zero_of_mem_unstableSet hU (Flow.isInvariant_unstableSet _ p s hz)
            (hs s le_rfl).1 (hs s le_rfl).2.le)))
      (unstableSetOrientation g hf hp o hz) = o :=
  (orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_eq_of_forall_le g hf
    hz hn le_rfl hq (unstableSetOrientationChart_spec g hf hp).mem_maximalAtlas hρq
    (unstableSetOrientationChart_spec g hf hp).closedBall_subset_target hU
    (unstableSetOrientationChart_spec g hf hp).mem_unstableSet_iff hpq hp0
    (unstableSetOrientationChart_spec g hf hp).mem_source
    (unstableSetOrientationChart_spec g hf hp).apply_self hs
    (forall_le_unstableSetOrientationTime g hf hp hz) _ _
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hp) _).trans
    (Equiv.apply_symm_apply _ o)

/-- **The orientation of an unstable manifold at the critical point** is the given orientation `o`,
read through the identification of `unstableTangent g hf p` with the span of the tangent cone of
the unstable set at `p` (`SymplecticGeometry.unstableTangent_def`). -/
theorem unstableSetOrientation_self
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (hpp : p ∈ (negGradientFlow g hf).unstableSet p) :
    unstableSetOrientation g hf hp o hpp =
      Orientation.map _ (LinearEquiv.ofEq (unstableTangent g hf p)
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E))
        (unstableTangent_def g hf p)) o := by
  obtain ⟨q, P, ρ, hc⟩ :=
    exists_isNegGradientBallChart (g := g) (hf := hf) hp
  have hs (u : ℝ) (_ : u ≤ 0) :
      negGradientFlow g hf u p ∈ q.source ∧ ‖q (negGradientFlow g hf u p)‖ < ρ := by
    rw [negGradientFlow_eq_self g hf hp.mem_criticalPoints u, hc.apply_self, norm_zero]
    exact ⟨hc.mem_source, hc.pos⟩
  have h := orientation_map_unstableSetOrientation g hf hp o hpp le_rfl hc.mem_maximalAtlas
    hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self hs
  rw [orientation_map_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv g hf le_rfl
    hc.mem_maximalAtlas hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source
    hc.apply_self hc.mem_source (by simpa [hc.apply_self] using hc.pos)
    (by simp [hc.apply_self])
    (fun u hu ↦ hs u (by rw [Set.uIcc_self, Set.mem_singleton_iff] at hu; exact hu.le))
    ((card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hp).trans
      (congrArg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) (unstableTangent_def g hf p)))] at h
  apply (Orientation.map _ (unstableSetBoxChartEquiv g hf le_rfl hc.mem_maximalAtlas
    hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self hc.mem_source
    (by simpa [hc.apply_self] using hc.pos) (by simp [hc.apply_self]))).injective
  rw [h]
  exact ((Orientation.map_trans _ _ o).symm.trans
    (orientation_map_unstableSetBoxChartEquiv_self g hf le_rfl hc.mem_maximalAtlas
      hc.closedBall_subset_target hc.mem_unstableSet_iff hc.pos hc.mem_source hc.apply_self
      o)).symm

/-- **Reversing the orientation at the critical point reverses the orientation of the unstable
manifold** at every point `z` of the unstable set. -/
@[simp]
theorem unstableSetOrientation_neg
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) :
    unstableSetOrientation g hf hp (-o) hz = -unstableSetOrientation g hf hp o hz := by
  simp only [unstableSetOrientation, Orientation.map_symm]
  exact Orientation.map_neg _ o

/-- **The flow carries the orientation of an unstable manifold.** The transport
`SymplecticGeometry.unstableSetTangentEquiv g hf p t z`, the differential of the negative gradient
flow at time `t`, sends the orientation of the unstable manifold at `z` to its orientation at the
image of `z` at time `t`. -/
@[simp]
theorem orientation_map_unstableSetTangentEquiv_unstableSetOrientation
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) (t : ℝ) :
    Orientation.map _ (unstableSetTangentEquiv g hf p t z) (unstableSetOrientation g hf hp o hz) =
      unstableSetOrientation g hf hp o (Flow.isInvariant_unstableSet _ p t hz) := by
  obtain ⟨q, P, ρ, hc⟩ :=
    exists_isNegGradientBallChart (g := g) (hf := hf) hp
  obtain ⟨T, hT⟩ := Filter.eventually_atBot.1
    ((negGradientFlow g hf).eventually_atBot_mem_source_norm_lt_of_mem_unstableSet hz hc.mem_source
      hc.apply_self hc.pos)
  have hzt := Flow.isInvariant_unstableSet _ p t hz
  have hsy (u : ℝ) (hu : u ≤ T - t) :
      negGradientFlow g hf u (negGradientFlow g hf t z) ∈ q.source ∧
        ‖q (negGradientFlow g hf u (negGradientFlow g hf t z))‖ < ρ := by
    rw [← Flow.map_add]
    exact hT _ (by linarith)
  have hsz (u : ℝ) (hu : u ≤ T - t + t) :
      negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ :=
    hT u (by linarith)
  have hy := orientation_map_unstableSetOrientation g hf hp o hzt le_rfl hc.mem_maximalAtlas
    hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self hsy
  have hz' := orientation_map_unstableSetOrientation g hf hp o hz le_rfl hc.mem_maximalAtlas
    hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self hsz
  apply (Orientation.map _
    ((unstableSetTangentEquiv g hf p (T - t) (negGradientFlow g hf t z)).trans
    (unstableSetBoxChartEquiv g hf le_rfl hc.mem_maximalAtlas hc.closedBall_subset_target
      hc.mem_unstableSet_iff hc.mem_source hc.apply_self (hsy _ le_rfl).1 (hsy _ le_rfl).2
      (apply_chart_eq_zero_of_mem_unstableSet hc.mem_unstableSet_iff
        (Flow.isInvariant_unstableSet _ p _ hzt) (hsy _ le_rfl).1 (hsy _ le_rfl).2.le)))).injective
  rw [hy, ← Orientation.map_trans,
    unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv_add g hf le_rfl hc.mem_maximalAtlas
      hc.closedBall_subset_target hc.mem_unstableSet_iff hc.mem_source hc.apply_self t
      (T - t) _ _ _ (hsz _ le_rfl).1 (hsz _ le_rfl).2
      (apply_chart_eq_zero_of_mem_unstableSet hc.mem_unstableSet_iff
        (Flow.isInvariant_unstableSet _ p _ hz) (hsz _ le_rfl).1 (hsz _ le_rfl).2.le), hz']

/-- **The unstable orientation read on `ker P`, carried by the flow.** Let `q` be a box chart at
`p`, as in `SymplecticGeometry.unstableSetBoxChartEquiv`, and `z` a point of the unstable set of
`p` whose orbit lies in the open ball of `q` at every time `u ≤ 0`. Then the inverse of the reading
`SymplecticGeometry.unstableSetChartKerEquiv` of the tangent space of the unstable set at `z` on
`ker P`, followed by the transport `SymplecticGeometry.unstableSetTangentEquiv` for a time `t`,
sends the orientation of `ker P` that `SymplecticGeometry.unstableTangentChartKerEquiv` gives to
`o` to the orientation `SymplecticGeometry.unstableSetOrientation g hf hp o` at the image of `z`
at time `t`. -/
theorem orientation_map_unstableSetChartKerEquiv_symm_trans_unstableSetTangentEquiv
    (o : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {z : M} (hz : z ∈ (negGradientFlow g hf).unstableSet p) {n : ℕ} (hn : 1 ≤ n)
    {P : E →L[ℝ] E} {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    {ρ : ℝ} (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
    (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
      (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))
    (hpq : p ∈ q.source) (hp0 : q p = 0) (hzq : z ∈ q.source) (hzρ : ‖q z‖ < ρ)
    (hs : ∀ u ≤ 0, negGradientFlow g hf u z ∈ q.source ∧ ‖q (negGradientFlow g hf u z)‖ < ρ)
    (t : ℝ) :
    Orientation.map _ ((unstableSetChartKerEquiv g hf hn hq hρq hU hzq hzρ
        (apply_chart_eq_zero_of_mem_unstableSet hU hz hzq hzρ.le)).symm.trans
          (unstableSetTangentEquiv g hf p t z))
      (Orientation.map _ (unstableTangentChartKerEquiv g hf hn hq hρq hU
        ((norm_nonneg _).trans_lt hzρ) hpq hp0) o) =
      unstableSetOrientation g hf hp o (Flow.isInvariant_unstableSet _ p t hz) := by
  have hPz := apply_chart_eq_zero_of_mem_unstableSet hU hz hzq hzρ.le
  -- At time `0` the transport followed by the box-chart isomorphism is the box-chart isomorphism.
  have hB : (unstableSetTangentEquiv g hf p 0 z).trans
      (unstableSetBoxChartEquiv g hf hn hq hρq hU hpq hp0 (hs 0 le_rfl).1 (hs 0 le_rfl).2
        (apply_chart_eq_zero_of_mem_unstableSet hU (Flow.isInvariant_unstableSet _ p 0 hz)
          (hs 0 le_rfl).1 (hs 0 le_rfl).2.le)) =
      unstableSetBoxChartEquiv g hf hn hq hρq hU hpq hp0 hzq hzρ hPz :=
    LinearEquiv.ext fun v ↦ unstableSetBoxChartEquiv_apply_congr g hf hn hq hρq hU hn hq hpq hp0
      _ _ _ hzq hzρ hPz (Flow.map_zero_apply _ z) _ v
      (unstableSetTangentEquiv_zero_apply g hf p z v)
  have h₀ := orientation_map_unstableSetOrientation g hf hp o hz hn hq hρq hU hpq hp0 hs
  rw [hB] at h₀
  -- The box-chart isomorphism is the reading at `z` followed by the inverse of the one at `p`.
  have hK : (unstableSetBoxChartEquiv g hf hn hq hρq hU hpq hp0 hzq hzρ hPz).trans
      (unstableTangentChartKerEquiv g hf hn hq hρq hU ((norm_nonneg _).trans_lt hzρ) hpq hp0) =
      unstableSetChartKerEquiv g hf hn hq hρq hU hzq hzρ hPz := by
    rw [unstableSetBoxChartEquiv_def, LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self,
      LinearEquiv.trans_refl]
  conv_lhs => rw [← h₀]
  rw [← Orientation.map_trans, ← Orientation.map_trans, ← LinearEquiv.trans_assoc, hK,
    ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans,
    orientation_map_unstableSetTangentEquiv_unstableSetOrientation]

end Orientation

end SymplecticGeometry

end
