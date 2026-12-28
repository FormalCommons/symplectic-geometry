/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone

/-!
# Tangent spaces of the unstable sets of a negative gradient flow

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M`, `f` a `C²` function
and `p` a point of `M`. The tangent space of the unstable set `W^u(p)` of `p` under the negative
gradient flow at a point `z` is the span of the tangent cone of `W^u(p)` at `z`, as in
`SymplecticGeometry.unstableTangent`. This file gives the linear isomorphism from that tangent
space at `z` onto the one at the image of `z` by the flow at time `t`, induced by the differential
of the time-`t` map. It is the step from which the unstable manifolds are oriented: an orientation
at a point is carried along its orbit by these isomorphisms.

## Main declarations

* `SymplecticGeometry.unstableSetTangentEquiv g hf p t z`: the differential at `z` of the
  negative gradient flow at time `t`, as a linear isomorphism between the tangent spaces of the
  unstable set of `p` at `z` and at its image;
* `SymplecticGeometry.unstableSetTangentEquiv_apply`: its value is that differential;
* `SymplecticGeometry.unstableSetTangentEquiv_zero_apply`: at time `0` it is the identity;
* `SymplecticGeometry.unstableSetTangentEquiv_add_apply`: the chain rule, at time `s + t`;
* `SymplecticGeometry.unstableSetTangentEquiv_apply_mem_unstableTangent`: at a critical point `p`,
  which the flow fixes, it maps the unstable tangent space `unstableTangent g hf p` into itself.

## Implementation notes

The isomorphism is the general `Flow.spanMTangentConeAtEquiv`, for any set invariant under a flow
with `C^n` time maps, `n ≠ 0`, applied to the unstable set, which is invariant
(`Flow.isInvariant_unstableSet`), and to the time maps of the negative gradient flow, which are
`C¹` since `f` is `C²` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`).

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

end SymplecticGeometry

end
