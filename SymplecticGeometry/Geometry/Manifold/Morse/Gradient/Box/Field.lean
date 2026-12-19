/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart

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
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hXc := neg_mgradient_eq_zero_of_mem_criticalPoints hc
  refine ⟨?_, (((g.contMDiff_neg_mgradient hf) c).mdifferentiableAt one_ne_zero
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
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact HasMFDerivAt.hasDerivAt_comp_mpullback_symm_of_mem_maximalAtlas hq
    (isMIntegralCurve_negGradientFlow g hf x s) hs

/-- **The orbits near a critical point, read in a chart centred there, solve an ODE.** Let `c`
be a critical point of `f`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, and `q`
a chart of the maximal `C¹` atlas with `c` in its source, `q c = 0`, and derivative the identity
at `c` when read in the extended chart at `c`. Then there is a map `V : E → E` with `V 0 = 0` and
derivative `A` at `0` such that, whenever the negative gradient flow carries `x` into the source
of `q` at time `s`, the orbit of `x` read through `q` has at `s` the velocity given by `V` at its
point `q (negGradientFlow g hf s x)`. The map `V` is the coordinate field of `-∇f` in `q`. -/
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
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact ((g.contMDiff_neg_mgradient hf) _).contDiffAt_mpullback_symm_of_mem_maximalAtlas
    (by norm_num) hq hz

end SymplecticGeometry

end
