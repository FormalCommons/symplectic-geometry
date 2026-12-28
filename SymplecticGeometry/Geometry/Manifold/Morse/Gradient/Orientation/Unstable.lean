/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Tangent spaces of the unstable sets of a negative gradient flow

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
identity.

## Main declarations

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
* `SymplecticGeometry.unstableSetBoxChartEquiv`: the linear isomorphism from the tangent space of
  the unstable set at `z` onto `unstableTangent g hf p` that the box chart gives;
* `SymplecticGeometry.mfderiv_unstableSetBoxChartEquiv_apply`: its formula, through the
  differentials of `q` at `p` and at `z`;
* `SymplecticGeometry.unstableSetBoxChartEquiv_self_apply`,
  `SymplecticGeometry.unstableSetBoxChartEquiv_self`: at `z = p`, read through
  `SymplecticGeometry.unstableTangent_def`, it is the identity of `unstableTangent g hf p`;
* `SymplecticGeometry.orientationMap_unstableSetBoxChartEquiv_self`: so at `z = p` it sends each
  orientation of `unstableTangent g hf p` to itself;
* `SymplecticGeometry.map_chart_negGradientFlow_eq_zero`: if the image of such a `z` by the flow
  is again in the source of `q` and read in the closed ball, `P` vanishes on that reading;
* `SymplecticGeometry.mfderiv_comp_mfderiv_negGradientFlow_comp_inverse_apply`: on `ker P`, the
  differential of the flow at time `t`, read in `q` at `z` and at its image, is the transport
  `unstableSetTangentEquiv g hf p t z` read through `SymplecticGeometry.unstableSetChartKerEquiv`
  at both ends;
* `SymplecticGeometry.orientationMap_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv`,
  `SymplecticGeometry.orientationMap_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv`: if
  the orbit of `z` stays in the open ball of the chart between the times `0` and `s`, the
  transport `unstableSetTangentEquiv g hf p s z` followed by the box-chart isomorphism at the
  image of `z` carries each orientation as the box-chart isomorphism at `z` does, both onto
  `ker P` and onto `unstableTangent g hf p`.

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

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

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

/-- **The box-chart isomorphism onto the unstable tangent space.** Let `q` be a chart of the
maximal `C^n` atlas, `n ≥ 1`, with `p` in its source and `q p = 0`, and `ρ` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in it, `q.symm w` lies in the
unstable set of `p` exactly when `P w = 0`. For a point `z` of the source of `q` with
`‖q z‖ < ρ` and `P (q z) = 0`, this is the linear isomorphism from the span of the tangent cone of
the unstable set at `z` onto `unstableTangent g hf p` given by the differential of `q` at `z`,
onto `ker P`, followed by the inverse of the differential of `q` at `p`, from `ker P` back onto
`unstableTangent g hf p`. -/
noncomputable def unstableSetBoxChartEquiv (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
      unstableTangent g hf p :=
  (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).trans
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hp
        (by simpa [hp0] using (norm_nonneg _).trans_lt hzρ) (by simp [hp0])).symm.trans
      (LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm))

/-- The defining formula of `SymplecticGeometry.unstableSetBoxChartEquiv`. -/
theorem unstableSetBoxChartEquiv_def (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz =
      ((unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).trans
        ((unstableSetChartKerEquiv g hf hn hq hρq hU hp
            (by simpa [hp0] using (norm_nonneg _).trans_lt hzρ) (by simp [hp0])).symm.trans
          (LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm)) :
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
          unstableTangent g hf p) :=
  (rfl)

/-- The value of `SymplecticGeometry.unstableSetBoxChartEquiv`, as a vector: the image under the
inverse of `SymplecticGeometry.unstableSetChartKerEquiv` at `p` of the image of `v` under
`SymplecticGeometry.unstableSetChartKerEquiv` at `z`. -/
theorem coe_unstableSetBoxChartEquiv_apply (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz v :
        TangentSpace 𝓘(ℝ, E) p) =
      ((unstableSetChartKerEquiv g hf hn hq hρq hU hp
          (by simpa [hp0] using (norm_nonneg _).trans_lt hzρ) (by simp [hp0])).symm
        (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz v) : E) :=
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
    ← coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hp
      (by simpa [hp0] using (norm_nonneg _).trans_lt hzρ) (by simp [hp0]),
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
theorem orientationMap_unstableSetBoxChartEquiv_self (hρ : 0 < ρ) (hp : p ∈ q.source)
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
  refine (hU _ (by simpa using hztρ)).1 ?_
  rw [q.left_inv hzt]
  exact Flow.isInvariant_unstableSet _ p t hzU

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
  have hv := coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hz hzρ hPz
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).symm v)
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [coe_unstableSetChartKerEquiv_apply, unstableSetTangentEquiv_apply, hv]
  -- `ContinuousLinearMap.comp_apply` is stated on tangent spaces, which `rw` does not see as `E`.
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q _)
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) z)
      ((isInvertible_mfderiv_chart
        (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq) hz).inverse_apply_self _))

/-- **The flow is compatible with the reading of the unstable tangent spaces in a box chart, on
orientations.** Let `z` be a point of the source of `q` with `‖q z‖ < ρ` and `P (q z) = 0`, and
`s` a time such that, for every `u` between `0` and `s`, the image of `z` by the negative gradient
flow at time `u` lies in the source of `q` and is sent by `q` into the open ball of radius `ρ`.
Then `SymplecticGeometry.unstableSetTangentEquiv` from `z` to its image at time `s`, followed by
`SymplecticGeometry.unstableSetChartKerEquiv` at that image, sends each orientation of the
tangent space of the unstable set at `z`, indexed by a type whose cardinality is its dimension, to
the same orientation of `ker P` as `SymplecticGeometry.unstableSetChartKerEquiv` at `z`. -/
theorem orientationMap_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv {z : M}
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
  have hLc : Continuous L := by
    refine continuous_clm_apply.2 fun v ↦ continuous_induced_rng.2 ?_
    simp only [Function.comp_def, L, ContinuousLinearMap.coe_restrict_apply]
    exact (continuousOn_mfderiv_comp_mfderiv_comp_inverse_of_mem_maximalAtlas
      (G := ⇑(negGradientFlow g hf))
      (fun u _ ↦ contMDiff_negGradientFlow_uncurry g hf le_rfl (by exact_mod_cast hf) (u, z)) hq1
      fun u hu ↦ (hsrc u hu).1).domRestrict.clm_apply continuous_const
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
theorem orientationMap_unstableSetTangentEquiv_trans_unstableSetBoxChartEquiv (hp : p ∈ q.source)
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
    orientationMap_unstableSetTangentEquiv_trans_unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ
      hPz hsrc hι]

end BoxChart

end SymplecticGeometry

end
