/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# Tangent cones under maps with a differentiable left inverse

Two derivatives of the same map within a set `s` at `x` agree on the tangent cone
`TauCeti.mtangentConeAt I s x` (`HasMFDerivWithinAt.eqOn_mtangentConeAt`). This is Mathlib's
`HasFDerivWithinAt.unique_on` read in the extended charts at `x` and `f x`, where both the
derivative within `s` and the tangent cone of `s` are defined.

If `f` has a left inverse `g` on `insert x s`, differentiable within `f '' s` at `f x`, then the
derivative of `f` at `x` within `s` maps the tangent cone of `s` at `x` onto the tangent cone of
`f '' s` at `f x` (`HasMFDerivWithinAt.image_mtangentConeAt_of_leftInvOn`). The proof follows that
of Tau Ceti's `HasFDerivWithinAt.image_tangentConeAt_of_leftInvOn`, its form on normed spaces:
one inclusion is Tau Ceti's `HasMFDerivWithinAt.mapsTo_mtangentConeAt`; for the other, `g ∘ f`
has derivative `g' ∘ f'` and the identity within `f '' s`, so `f' (g' v) = v` on the tangent cone
of `f '' s`, and `g'` maps that cone into the tangent cone of `g '' (f '' s) = s`.

## Main results

* `HasMFDerivWithinAt.eqOn_mtangentConeAt`: derivatives within `s` agree on the tangent cone
  of `s`.
* `HasMFDerivWithinAt.image_mtangentConeAt_of_leftInvOn`: a map with a differentiable left
  inverse carries the tangent cone of `s` onto that of `f '' s` by its derivative.
-/

public section

open Filter Set
open scoped Manifold Topology

namespace HasMFDerivWithinAt

variable {𝕜 E H M E' H' M' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- **Derivatives within a set agree on its tangent cone.** If `f₁'` and `f₂'` are both
derivatives of `f` within `s` at `x`, they agree on the tangent cone of `s` at `x`. -/
theorem eqOn_mtangentConeAt {f : M → M'} {s : Set M} {x : M}
    {f₁' f₂' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)}
    (h₁ : HasMFDerivWithinAt I I' f s x f₁') (h₂ : HasMFDerivWithinAt I I' f s x f₂') :
    EqOn f₁' f₂' (TauCeti.mtangentConeAt I s x : Set E) := by
  intro v hv
  rw [TauCeti.mtangentConeAt_def] at hv
  exact h₁.2.unique_on h₂.2 hv

/-- **A map with a differentiable left inverse carries tangent cones onto tangent cones.** Let `f`
have derivative `f'` within `s` at `x`, and let `g` be a left inverse of `f` on `insert x s` with
derivative `g'` within `f '' s` at `f x`. Then `f'` maps the tangent cone of `s` at `x` onto the
tangent cone of `f '' s` at `f x`. -/
theorem image_mtangentConeAt_of_leftInvOn {f : M → M'} {g : M' → M} {s : Set M} {x : M}
    {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)}
    {g' : TangentSpace I' (f x) →L[𝕜] TangentSpace I x}
    (hf : HasMFDerivWithinAt I I' f s x f') (hg : HasMFDerivWithinAt I' I g (f '' s) (f x) g')
    (hgf : LeftInvOn g f (insert x s)) :
    f' '' (TauCeti.mtangentConeAt I s x : Set E) = TauCeti.mtangentConeAt I' (f '' s) (f x) := by
  have hgfx : g (f x) = x := hgf (mem_insert x s)
  have hgfs := hgf.mono (subset_insert x s)
  have hmaps : MapsTo g (f '' s) s := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [hgfs hy]
  have hf' : HasMFDerivWithinAt I I' f s (g (f x)) f' := by rwa [hgfx]
  have hcomp : HasMFDerivWithinAt I' I' (f ∘ g) (f '' s) (f x) (f'.comp g') :=
    hf'.comp (f x) hg hmaps
  have hid : HasMFDerivWithinAt I' I' (f ∘ g) (f '' s) (f x)
      ((tangentSpaceCast I' (f x) (f (g (f x))) :
        TangentSpace I' (f x) →L[𝕜] TangentSpace I' (f (g (f x)))) ∘L
        ContinuousLinearMap.id 𝕜 (TangentSpace I' (f x))) := by
    refine (hasMFDerivWithinAt_id (f '' s) (f x)).congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin ?_) (by simp [hgfx])
    rintro _ ⟨y, hy, rfl⟩
    simp [hgfs hy]
  refine Subset.antisymm hf.mapsTo_mtangentConeAt.image_subset fun v hv ↦ ⟨g' v, ?_, ?_⟩
  · have hcone := hg.mapsTo_mtangentConeAt hv
    rwa [hgfs.image_image, hgfx] at hcone
  · exact hcomp.eqOn_mtangentConeAt hid hv

end HasMFDerivWithinAt

end
