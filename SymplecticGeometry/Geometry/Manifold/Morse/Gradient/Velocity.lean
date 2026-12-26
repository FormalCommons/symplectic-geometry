/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension

/-!
# Velocities along the orbits of the negative gradient flow

Let `f` be a `C²` function on a compact boundaryless manifold `M` modelled on a finite-dimensional
real space `E`, with a smooth Riemannian metric `g`. This file relates the derivative of a map
along `-∇f` to its velocity along the orbits of the negative gradient flow, and draws a few
consequences; none of them involves a critical point or a chart centred at one.

The derivative along `-∇f` of a map to a normed space, differentiable at a point `x`, is the
velocity at time `0` of that map along the orbit of `x`. For a chart `q` of the maximal `C¹` atlas,
this velocity is not `0` when `x` is not a critical point, since `-∇f x ≠ 0` and the derivative of
`q` is injective; the same holds for `f` itself, whose derivative along `-∇f` is negative there.
A map that vanishes at the points of an invariant set near a point of it has velocity `0` along
the orbit of that point, which stays in the set, so its derivative there kills `-∇f`.

For a map `ψ` to a finite-dimensional space that is `C¹` at `x` and moves along the orbit of `x`
with nonzero velocity `v`, a complement `H` of the line through `v` is the kernel of a linear form
`ℓ` with `ℓ v = 1`, so the slice `ψ ⁻¹' H` is the zero level of the real function `ℓ ∘ ψ`, which
is `C¹` at `x` and moves with velocity `1` along the orbit.

## Main results

* `SymplecticGeometry.mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow`: the derivative of a
  map along `-∇f` is its velocity along the orbit.
* `SymplecticGeometry.mfderiv_neg_mgradient_eq_zero_of_isInvariant`: a map that vanishes on an
  invariant set near a point of it has a derivative there that kills `-∇f`.
* `SymplecticGeometry.deriv_comp_negGradientFlow_ne_zero`: a chart reads the orbit through a point
  that is not critical with nonzero velocity.
* `SymplecticGeometry.deriv_self_comp_negGradientFlow_ne_zero`: so does `f` itself, so its
  levels are transverse to the flow away from the critical points.
* `SymplecticGeometry.exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one`:
  a slice `ψ ⁻¹' H` transverse to the flow at `x` is the zero level of a real function `ℓ ∘ ψ`,
  `C¹` at `x` with velocity `1` along the orbit.
-/

public section

open Bundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The derivative along `-∇f` is the velocity along the orbit.** Let `ψ` be a map from `M` to a
normed space that is differentiable at `x`. Then the derivative of `ψ` at `x` applied to
`-∇f x` is the derivative at time `0` of `t ↦ ψ (negGradientFlow g hf t x)`. -/
theorem mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : M → F} {x : M}
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) ψ x) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mvfderiv 𝓘(ℝ, E) ψ x (-mgradient 𝓘(ℝ, E) f x) =
      deriv (fun t ↦ ψ (negGradientFlow g hf t x)) 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hγ := isMIntegralCurve_negGradientFlow g hf x 0
  beta_reduce at hγ
  rw [Flow.map_zero_apply] at hγ
  have h := Manifold.hasDerivAt_comp_curve (g := ψ) (γ := fun t ↦ negGradientFlow g hf t x)
    (t := 0) (by rwa [Flow.map_zero_apply]) hγ
  rw [Flow.map_zero_apply] at h
  exact h.deriv.symm

open Filter Topology in
/-- **A map that vanishes on an invariant set near a point of it is constant along `-∇f`
there.** Let `R` be a map from `M` to a normed space, differentiable at a point `p` of a set `s`
that the negative gradient flow leaves invariant, and let `R` vanish at the points of `s` near
`p`. Then the derivative of `R` at `p` kills `-∇f p`: the orbit of `p` stays in `s`. -/
theorem mfderiv_neg_mgradient_eq_zero_of_isInvariant (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : M → F} {p : M}
    (hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) R p) {s : Set M}
    (hs : IsInvariant (negGradientFlow g hf) s) (hp : p ∈ s)
    (hRs : ∀ᶠ w in 𝓝 p, w ∈ s → R w = 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) R p (-mgradient 𝓘(ℝ, E) f p) = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcont : Tendsto (fun t ↦ negGradientFlow g hf t p) (𝓝 0) (𝓝 p) := by
    simpa using ((negGradientFlow g hf).continuous continuous_id continuous_const).tendsto
      (0 : ℝ)
  have hev : (fun t ↦ R (negGradientFlow g hf t p)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hcont.eventually hRs] with t ht
    exact ht (hs t hp)
  have h := mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf hR
  rw [hev.deriv_eq, deriv_const, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply] at h
  exact h

/-- **A chart reads the orbit through a point that is not critical with nonzero velocity.** Let
`q` be a chart of the maximal `C¹` atlas of `M` and `x` a point of its source that is not a
critical point of `f`. Then the derivative at time `0` of `t ↦ q (negGradientFlow g hf t x)` is
not `0`. -/
theorem deriv_comp_negGradientFlow_ne_zero (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    (hx : x ∈ q.source) (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f) :
    deriv (fun t ↦ q (negGradientFlow g hf t x)) 0 ≠ 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    (mdifferentiableAt_of_mem_maximalAtlas hq hx)]
  intro h0
  have hinv := isInvertible_mfderiv_extend hq hx
  rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp] at hinv
  -- `-∇f x ≠ 0`, since `x` is not a critical point, and the derivative of `q` is injective.
  refine hxc (mem_criticalPoints.2 (mvfderiv_eq_zero_iff.1 (mgradient_eq_zero_iff.1
    (neg_eq_zero.1 (hinv.injective ?_)))))
  rw [← mvfderiv_eq_mfderiv_apply, map_zero]
  exact h0

/-- **A transverse slice is the zero level of a section.** Let `ψ : M → W`, into a
finite-dimensional space, be `C¹` at `x`, with nonzero derivative `v` along `-∇f` at `x`, and let
`H` be a complement of the line spanned by `v`. Then there is a continuous linear form `ℓ` on `W`
such that the slice `ψ ⁻¹' H` is the zero level of `ℓ ∘ ψ`, the function `ℓ ∘ ψ` is `C¹` at `x`,
and its derivative along the orbit of `x` under the negative gradient flow is `1` at time `0`. -/
theorem exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ψ : M → W} {x : M} {H : Submodule ℝ W}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 ψ x)
    (hw : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      mvfderiv 𝓘(ℝ, E) ψ x (-mgradient 𝓘(ℝ, E) f x) ≠ 0)
    (hK : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) ψ x (-mgradient 𝓘(ℝ, E) f x)) H) :
    ∃ ℓ : W →L[ℝ] ℝ, (∀ y, ℓ (ψ y) = 0 ↔ ψ y ∈ H) ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (ψ y)) x ∧
      deriv (fun s ↦ ℓ (ψ (negGradientFlow g hf s x))) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ℓ, hℓH, hℓv⟩ :=
    Submodule.exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton hw hK
  have hℓψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (ψ y)) x :=
    ℓ.contMDiff.contMDiffAt.comp x hψ
  refine ⟨ℓ, fun y ↦ hℓH (ψ y), hℓψ, ?_⟩
  rw [← mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    (hℓψ.mdifferentiableAt one_ne_zero)]
  rwa [← Function.comp_def, ℓ.mvfderiv_comp_apply (hψ.mdifferentiableAt one_ne_zero)]

/-- **A level is transverse to the negative gradient flow away from the critical points**: at a
point `x` that is not a critical point of `f`, the orbit of `x` moves `f` with nonzero speed at
time `0`. -/
theorem deriv_self_comp_negGradientFlow_ne_zero (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) :
    deriv (fun s ↦ f (negGradientFlow g hf s x)) 0 ≠ 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    ((hf.contMDiffAt (x := x)).mdifferentiableAt two_ne_zero)]
  exact (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 fun h ↦
    hx (mem_criticalPoints.2 (mvfderiv_eq_zero_iff.1 h))).ne

end SymplecticGeometry

end
