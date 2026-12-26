/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension

/-!
# The negative gradient field read in a chart at a critical point

Let `c` be a critical point of a `C²` function `f` on a boundaryless manifold modelled on a
finite-dimensional real space `E`, with a smooth Riemannian metric `g`, and let `A` be the chart
derivative of `-∇f` at `c` (`TauCeti.vectorFieldChartDerivative`). Let `q` be a chart of the
maximal `C¹` atlas with `c` in its source whose derivative at `c`, read in the extended chart at
`c`, is the identity, as for the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`). This file reads `-∇f` through
`q`, as its coordinate field `VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)`.
That field vanishes at `q c` with derivative `A` there, and, on a compact manifold, the orbits of
the negative gradient flow, read through `q`, move with it while they stay in the source of `q`.
So, read in `q`, the orbits near `c` solve `γ' = A (γ - q c) + o(γ - q c)`.

Both statements are the case of `-∇f` of results on any vector field and any chart of the maximal
atlas, in `SymplecticGeometry.Geometry.Manifold.VectorField.Chart`:
`MDifferentiableAt.hasFDerivAt_mpullback_symm_of_eq_zero` for the derivative and
`HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas` for the orbits.

When `q` is a chart of the maximal `C²` atlas, the coordinate field of `-∇f` in `q` is moreover
`C¹` on the target of `q`, by `ContMDiffAt.contDiffAt_mpullback_symm_of_mem_maximalAtlas`.

The derivative along `-∇f` of a map to a normed space, differentiable at a point `x`, is the
velocity at time `0` of that map along the orbit of `x`. For a chart `q`, this velocity is not `0`
when `x` is not a critical point, since `-∇f x ≠ 0` and the derivative of `q` is injective.
A map that vanishes at the points of an invariant set near a point of it has velocity `0` along
the orbit of that point, which stays in the set, so its derivative there kills `-∇f`.

For a map `ψ` to a finite-dimensional space that is `C¹` at `x` and moves along the orbit of `x`
with nonzero velocity `v`, a complement `H` of the line through `v` is the kernel of a linear form
`ℓ` with `ℓ v = 1`, so the slice `ψ ⁻¹' H` is the zero level of the real function `ℓ ∘ ψ`, which
is `C¹` at `x` and moves with velocity `1` along the orbit.

## Main results

* `SymplecticGeometry.mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt`: the coordinate field
  of `-∇f` in `q` vanishes at `q c`, with derivative `A` there.
* `SymplecticGeometry.hasDerivAt_comp_negGradientFlow`: the orbits of the negative gradient flow,
  read through `q`, move with that coordinate field in the source of `q`.
* `SymplecticGeometry.exists_eq_zero_hasFDerivAt_hasDerivAt_comp_negGradientFlow`: the two
  together, for a chart with `q c = 0`: read in `q`, the orbits solve `γ' = V γ` for a map
  `V : E → E` that vanishes at `0` with derivative `A` there.
* `SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`: in a chart of the maximal `C²`
  atlas, that coordinate field is `C¹`.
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

omit [CompactSpace M] [T2Space M] in
/-- **The negative gradient field read in a chart at a critical point.** Let `c` be a critical
point of `f`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, and `q` a chart of the
maximal `C¹` atlas with `c` in its source whose derivative at `c`, read in the extended chart at
`c`, is the identity. Then the coordinate field of `-∇f` in `q` vanishes at `q c` and has
derivative `A` there. -/
theorem mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f) (q c) = 0 ∧
      HasFDerivAt (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)) A (q c) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hXc := neg_mgradient_eq_zero_of_mem_criticalPoints hc
  refine ⟨?_, (((contMDiff_neg_mgradient_one hf) c).mdifferentiableAt one_ne_zero
    ).hasFDerivAt_mpullback_symm_of_eq_zero hXc hA hq hcq hqd⟩
  rw [mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas _ hq (q.map_source hcq),
    q.left_inv hcq, hXc]
  exact map_zero _

/-- **The orbits of the negative gradient flow read in a chart.** Let `q` be a chart of the
maximal `C¹` atlas. Whenever the negative gradient flow carries `x` into the source of `q` at
time `s`, the orbit of `x` read through `q` has at `s` the velocity given by the coordinate field
of `-∇f` in `q` at `q (negGradientFlow g hf s x)`. -/
theorem hasDerivAt_comp_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    {s : ℝ} (hs : negGradientFlow g hf s x ∈ q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasDerivAt (fun s ↦ q (negGradientFlow g hf s x))
      (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f) (q (negGradientFlow g hf s x)))
      s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas hq
    (isMIntegralCurve_negGradientFlow g hf x s) hs

/-- **Read in a chart centred at a critical point, the orbits solve an ODE.** Let `c`
be a critical point of `f`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, and `q`
a chart of the maximal `C¹` atlas with `c` in its source, `q c = 0`, and derivative the identity
at `c` when read in the extended chart at `c`. Then there is a map `V : E → E` with `V 0 = 0` and
derivative `A` at `0` such that, whenever the negative gradient flow carries `x` into the source
of `q` at time `s`, the orbit of `x` read through `q` has at `s` the velocity given by `V` at its
point `q (negGradientFlow g hf s x)`. -/
theorem exists_eq_zero_hasFDerivAt_hasDerivAt_comp_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) :
    ∃ V : E → E, V 0 = 0 ∧ HasFDerivAt V A 0 ∧ ∀ x s, negGradientFlow g hf s x ∈ q.source →
      HasDerivAt (fun s ↦ q (negGradientFlow g hf s x)) (V (q (negGradientFlow g hf s x))) s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hV0, hVd⟩ := mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hc hA hq hcq hqd
  rw [hqc] at hV0 hVd
  -- The values of the coordinate field lie in the tangent spaces of `E`, which are `E` by
  -- definition, so it is a map `E → E` as it stands.
  exact ⟨mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f), hV0, hVd,
    fun x s hs ↦ hasDerivAt_comp_negGradientFlow g hf hq hs⟩

omit [CompactSpace M] [T2Space M] in
/-- **The negative gradient field read in a chart is `C¹`.** For `f` of class `C²` and `q` a
chart of the maximal `C²` atlas, the coordinate field of `-∇f` in `q` is `C¹` at every point of the
target of `q`. -/
theorem contDiffAt_mpullback_symm_neg_mgradient (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {z : E}
    (hz : z ∈ q.target) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)) z := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact ((contMDiff_neg_mgradient_one hf) _).contDiffAt_mpullback_symm_of_mem_maximalAtlas
    (by norm_num) hq hz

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
