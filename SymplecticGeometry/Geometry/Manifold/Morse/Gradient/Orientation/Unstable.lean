/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Tangent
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
  `SymplecticGeometry.unstableSetBoxChartEquiv_self`,
  `SymplecticGeometry.orientationMap_unstableSetBoxChartEquiv_self`: at `z = p` it is the
  identity, read through `SymplecticGeometry.unstableTangent_def`, so it sends each orientation
  to the same one, and two box charts at `p` give the same map on orientations there.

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

include hn hq hρq hU in
/-- In a box chart, at a point `z` of the source of `q` with `‖q z‖ < ρ` and `P (q z) = 0`, the
differential of `q` at `z` carries the span of the tangent cone of the unstable set of `p` at `z`
onto `ker P`. -/
theorem map_span_mtangentConeAt_unstableSet_eq_ker_of_mem_source {z : M}
    (hz : z ∈ q.source)
    (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).toLinearMap : E →ₗ[ℝ] E) =
      LinearMap.ker (P : E →ₗ[ℝ] E) := by
  have key : ∀ y, q.symm (q z) = y →
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y).toLinearMap : E →ₗ[ℝ] E) =
      LinearMap.ker (P : E →ₗ[ℝ] E) := by
    rintro y rfl
    exact map_span_mtangentConeAt_unstableSet_negGradientFlow_eq_ker g hf hn hq hρq hU hzρ hPz
  exact key z (q.left_inv hz)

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
    (LinearEquiv.ofEq _ _
      (map_span_mtangentConeAt_unstableSet_eq_ker_of_mem_source g hf hn hq hρq hU hz hzρ hPz))

/-- The value of `SymplecticGeometry.unstableSetChartKerEquiv` is the differential of the chart. -/
@[simp]
theorem coe_unstableSetChartKerEquiv_apply {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ)
    (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z (v : E) :=
  (rfl)

/-- **The box-chart isomorphism onto the unstable tangent space.** Let `q` be a chart of the
maximal `C^n` atlas, `n ≥ 1`, with `p` in its source and `q p = 0`, and `ρ > 0` a radius such that
the closed ball of radius `ρ` lies in the target of `q` and, for `w` in it, `q.symm w` lies in the
unstable set of `p` exactly when `P w = 0`. For a point `z` of the source of `q` with
`‖q z‖ < ρ` and `P (q z) = 0`, this is the linear isomorphism from the span of the tangent cone of
the unstable set at `z` onto `unstableTangent g hf p` given by the differential of `q` at `z`,
onto `ker P`, followed by the inverse of the differential of `q` at `p`, from `ker P` back onto
`unstableTangent g hf p`. -/
noncomputable def unstableSetBoxChartEquiv (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ≃ₗ[ℝ]
      unstableTangent g hf p :=
  (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz).trans
    ((unstableSetChartKerEquiv g hf hn hq hρq hU hp (by simpa [hp0]) (by simp [hp0])).symm.trans
      (LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm))

/-- The value of `SymplecticGeometry.unstableSetBoxChartEquiv`, as a vector: the image under the
inverse of `SymplecticGeometry.unstableSetChartKerEquiv` at `p` of the image of `v` under
`SymplecticGeometry.unstableSetChartKerEquiv` at `z`. -/
theorem coe_unstableSetBoxChartEquiv_apply (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    (unstableSetBoxChartEquiv g hf hn hq hρq hU hρ hp hp0 hz hzρ hPz v :
        TangentSpace 𝓘(ℝ, E) p) =
      ((unstableSetChartKerEquiv g hf hn hq hρq hU hp (by simpa [hp0]) (by simp [hp0])).symm
        (unstableSetChartKerEquiv g hf hn hq hρq hU hz hzρ hPz v) : E) :=
  (rfl)

/-- **The formula of the box-chart isomorphism.** The differential of `q` at `p` sends the image
of `v` by `SymplecticGeometry.unstableSetBoxChartEquiv` to the image of `v` by the differential
of `q` at `z`. Since the differential at `p` is injective, this determines the image. -/
theorem mfderiv_unstableSetBoxChartEquiv_apply (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p (unstableSetBoxChartEquiv g hf hn hq hρq hU hρ hp hp0 hz hzρ hPz v :
        TangentSpace 𝓘(ℝ, E) p) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z (v : E) := by
  rw [coe_unstableSetBoxChartEquiv_apply,
    ← coe_unstableSetChartKerEquiv_apply g hf hn hq hρq hU hp (by simpa [hp0]) (by simp [hp0]),
    LinearEquiv.apply_symm_apply, coe_unstableSetChartKerEquiv_apply]

/-- **The box-chart isomorphism at the critical point is the identity**, on the underlying
vectors: at `z = p`, `SymplecticGeometry.unstableSetBoxChartEquiv` sends each vector to itself. -/
theorem unstableSetBoxChartEquiv_self_apply (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    (hpρ : ‖q p‖ < ρ) (hPp : P (q p) = 0)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p)) :
    (unstableSetBoxChartEquiv g hf hn hq hρq hU hρ hp hp0 hp hpρ hPp v :
      TangentSpace 𝓘(ℝ, E) p) = (v : E) :=
  (isInvertible_mfderiv_chart (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq)
    hp).injective (mfderiv_unstableSetBoxChartEquiv_apply g hf hn hq hρq hU hρ hp hp0 hp hpρ hPp v)

/-- **The box-chart isomorphism at the critical point is the identity**: at `z = p`,
`SymplecticGeometry.unstableSetBoxChartEquiv` is the identification of the span of the tangent
cone of the unstable set at `p` with `unstableTangent g hf p`
(`SymplecticGeometry.unstableTangent_def`). -/
theorem unstableSetBoxChartEquiv_self (hρ : 0 < ρ) (hp : p ∈ q.source) (hp0 : q p = 0)
    (hpρ : ‖q p‖ < ρ) (hPp : P (q p) = 0) :
    unstableSetBoxChartEquiv g hf hn hq hρq hU hρ hp hp0 hp hpρ hPp =
      LinearEquiv.ofEq (M := TangentSpace 𝓘(ℝ, E) p) _ _ (unstableTangent_def g hf p).symm := by
  ext v
  exact (unstableSetBoxChartEquiv_self_apply g hf hn hq hρq hU hρ hp hp0 hpρ hPp v).trans
    (LinearEquiv.coe_ofEq_apply _ v).symm

/-- **At the critical point, the box-chart isomorphism maps orientations independently of the
chart.** Two box charts at `p`, with their projections and radii, give at `z = p` the same map
on orientations: by `SymplecticGeometry.unstableSetBoxChartEquiv_self` both are the
identification of the span of the tangent cone of the unstable set at `p` with
`unstableTangent g hf p`, so each orientation goes to the same orientation. -/
theorem orientationMap_unstableSetBoxChartEquiv_self (hρ : 0 < ρ) (hp : p ∈ q.source)
    (hp0 : q p = 0) (hpρ : ‖q p‖ < ρ) (hPp : P (q p) = 0)
    {P' : E →L[ℝ] E} {n' : ℕ} (hn' : 1 ≤ n') {q' : OpenPartialHomeomorph M E}
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n' M) {ρ' : ℝ}
    (hρq' : Metric.closedBall (0 : E) ρ' ⊆ q'.target)
    (hU' : ∀ w ∈ Metric.closedBall (0 : E) ρ',
      (q'.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P' w = 0))
    (hρ' : 0 < ρ') (hp' : p ∈ q'.source) (hp0' : q' p = 0) (hpρ' : ‖q' p‖ < ρ')
    (hPp' : P' (q' p) = 0) (ι : Type*) :
    Orientation.map ι (unstableSetBoxChartEquiv g hf hn hq hρq hU hρ hp hp0 hp hpρ hPp) =
      Orientation.map ι
        (unstableSetBoxChartEquiv g hf hn' hq' hρq' hU' hρ' hp' hp0' hp' hpρ' hPp') := by
  rw [unstableSetBoxChartEquiv_self, unstableSetBoxChartEquiv_self]

end BoxChart

end SymplecticGeometry

end
