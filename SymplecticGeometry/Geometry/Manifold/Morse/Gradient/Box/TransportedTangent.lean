/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality

/-!
# The flow direction lies in the transported tangent space

Let `B` and `B'` be box charts at critical points `c` and `c'` of `f`, `φ` the negative gradient
flow and `T` a time. The transported tangent space
`SymplecticGeometry.NegGradientBoxChart.transportedTangent` is the image of `ker B.P` under the
derivative at a point `z` of the transition `B'.q ∘ φ T ∘ B.q.symm`, read in the splitting
`range B'.P × ker B'.P`. When `B.q.symm z` lies in the unstable set of `c`, and `B` reads that set
near `z` inside `ker B.P`, the unstable set contains the orbit of `B.q.symm z`, so it contains the
flow direction there; this file shows that the transported tangent space contains, accordingly,
the velocity at time `0` of the orbit of `φ T (B.q.symm z)` read in `B'`.

The proof: near time `0`, the orbit `s ↦ B.q (φ s (B.q.symm z))` stays in the ball where `B`
reads the unstable set inside `ker B.P`, and the unstable set is invariant under the flow
(`Flow.apply_mem_unstableSet_iff`), so the orbit read in `B` lies in `ker B.P` near `0` and its
velocity lies in `ker B.P`. Since `φ s ∘ φ T = φ T ∘ φ s`, the orbit of `φ T (B.q.symm z)` read in
`B'` is the transition applied to the orbit read in `B`, and the chain rule, with the derivative
of the transition from `SymplecticGeometry.exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm`,
gives its velocity as the image of that vector.

When moreover the orbit tends to another critical point `c'`, and `B'` reads the stable set of `c'`
inside `range B'.P`, that velocity `u` lies in `range B'.P`, hence in the slice space, the vectors
`w` of `range B'.P` with `(w, 0)` in the transported tangent space. So a projection onto the slice
space fixes `u`, and `u ≠ 0`, since the orbit avoids the critical points
(`SymplecticGeometry.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow`) and a
chart reads it with nonzero velocity (`SymplecticGeometry.deriv_comp_negGradientFlow_ne_zero`).

## Main results

* `SymplecticGeometry.NegGradientBoxChart.rangeProdKerEquiv_symm_deriv_mem_transportedTangent`:
  the velocity at time `0` of the orbit of `φ T (B.q.symm z)` read in `B'`, split along
  `range B'.P × ker B'.P`, lies in the transported tangent space.
* `SymplecticGeometry.NegGradientBoxChart.deriv_comp_readStable_negGradientFlow_ne_zero`: when
  that orbit runs from `c` to `c' ≠ c` and its chart value in `B'` lies in the range of `B'.P`,
  the slice coordinate, the projection of the stable coordinate in `B'` onto the slice space
  along a complement, has nonzero velocity there.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}

namespace NegGradientBoxChart

/-- **The flow direction lies in the transported tangent space.** Let `B` and `B'` be box charts
at `c` and `c'`, `φ` the negative gradient flow and `T` a time. Let `z` be a point of the target
of `B.q` with `‖z‖ < ρ`, such that `B.q.symm z` lies in the unstable set of `c` and every point
`w` of the closed ball of radius `ρ` with `B.q.symm w` in that unstable set has `B.P w = 0`, and
let `φ T (B.q.symm z)` lie in the source of `B'.q`. Then the velocity at time `0` of the orbit
`t ↦ B'.q (φ t (φ T (B.q.symm z)))`, split along `range B'.P × ker B'.P`, lies in
`B.transportedTangent B' T z`. -/
theorem rangeProdKerEquiv_symm_deriv_mem_transportedTangent (B : NegGradientBoxChart g hf c)
    {c' : M} (B' : NegGradientBoxChart g hf c') {T ρ : ℝ} {z : E} (hz : z ∈ B.q.target)
    (hzρ : ‖z‖ < ρ) (hzU : B.q.symm z ∈ Flow.unstableSet (negGradientFlow g hf) c)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    (hT : negGradientFlow g hf T (B.q.symm z) ∈ B'.q.source) :
    B'.rangeProdKerEquiv.symm
        (deriv (fun t ↦ B'.q (negGradientFlow g hf t (negGradientFlow g hf T (B.q.symm z)))) 0) ∈
      B.transportedTangent B' T z := by
  set φ := negGradientFlow g hf
  set x₀ := B.q.symm z
  have hx₀ : x₀ ∈ B.q.source := B.q.map_target hz
  have hqx₀ : B.q x₀ = z := B.q.right_inv hz
  -- The orbit of `x₀` read in `B` has a velocity `v` at time `0`.
  obtain ⟨v, hγ⟩ : ∃ v, HasDerivAt (fun s ↦ B.q (φ s x₀)) v 0 :=
    ⟨_, hasDerivAt_comp_negGradientFlow g hf B.mem_maximalAtlas_one (s := 0)
      (by rwa [Flow.map_zero_apply])⟩
  have hsrc : ∀ᶠ s in 𝓝 0, φ s x₀ ∈ B.q.source := by
    have hcont : Tendsto (fun s ↦ φ s x₀) (𝓝 0) (𝓝 x₀) := by
      simpa using (φ.continuous continuous_id continuous_const).tendsto 0
    exact hcont (B.q.open_source.mem_nhds hx₀)
  -- Near time `0` the orbit read in `B` stays in `ker B.P`, so `v` lies in `ker B.P`.
  have hball : ∀ᶠ s in 𝓝 0, ‖B.q (φ s x₀)‖ < ρ :=
    hγ.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hqx₀] using hzρ)
  have hker : ∀ᶠ s in 𝓝 0, B.P (B.q (φ s x₀)) = 0 := by
    filter_upwards [hsrc, hball] with s hs hb
    refine hU _ (mem_closedBall_zero_iff.2 hb.le) ?_
    rw [B.q.left_inv hs]
    exact (Flow.apply_mem_unstableSet_iff φ s).2 hzU
  have hPv : B.P v = 0 :=
    (B.P.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
      ((hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq hker)
  -- The orbit of `φ T x₀` read in `B'` is the transition applied to the orbit read in `B`.
  obtain ⟨D, hD, -⟩ := exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm g hf
    B.mem_maximalAtlas_one B'.mem_maximalAtlas_one T hx₀ hT
  have hF := hD.hasFDerivAt
  rw [hqx₀] at hF
  have hβ : HasDerivAt (fun s ↦ B'.q (φ s (φ T x₀))) (D v) 0 := by
    refine (hF.comp_hasDerivAt_of_eq 0 hγ (by simp [hqx₀])).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with s hs
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, B.q.left_inv hs,
      ← Flow.map_add, add_comm, Flow.map_add]
  rw [hβ.deriv, mem_transportedTangent_iff, ← rangeProdKerEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, hF.fderiv]
  exact ⟨v, LinearMap.mem_ker.2 (by rwa [ContinuousLinearMap.coe_coe]),
    congrFun (ContinuousLinearMap.coe_coe _) v⟩

/-- **The slice coordinate moves along the orbit at the entrance point.** Let `B` and `B'` be box
charts at `c ≠ c'`, `φ` the negative gradient flow and `T` a time. Let `z` be a point of the
target of `B.q` with `‖z‖ < ρ`, such that `x₀ = B.q.symm z` lies in the unstable set of `c` and
has its forward orbit tending to `c'`, and such that every point `w` of the closed ball of radius
`ρ` with `B.q.symm w` in that unstable set has `B.P w = 0`. Let every point `w` of the closed ball
of radius `ρ'` with `B'.q.symm w` in the stable set of `c'` lie in the range of `B'.P`, and let
`x₁ = φ T x₀` lie in the source of `B'.q`, with chart value `z₀` in the range of `B'.P` and of norm
less than `ρ'`. Let `W` be the pullback along `LinearMap.inl` of `B.transportedTangent B' T z`, `C`
a complement of `W` in the range of `B'.P`, and `pr` the projection of `w - z₀` onto `W` along
`C`. Then the derivative at time `0` of `t ↦ pr (B'.readStable (φ t x₁))` is not `0`. -/
theorem deriv_comp_readStable_negGradientFlow_ne_zero (B : NegGradientBoxChart g hf c)
    {c' : M} (B' : NegGradientBoxChart g hf c') (hcc : c ≠ c') {T ρ ρ' : ℝ} {z : E}
    (hz : z ∈ B.q.target) (hzρ : ‖z‖ < ρ)
    (hzU : B.q.symm z ∈ Flow.unstableSet (negGradientFlow g hf) c)
    (hU : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c → B.P w = 0)
    (hS' : ∀ w ∈ closedBall (0 : E) ρ',
      B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' → w ∈ range B'.P)
    (hx₀ : Tendsto (fun t ↦ negGradientFlow g hf t (B.q.symm z)) atTop (𝓝 c'))
    (hT : negGradientFlow g hf T (B.q.symm z) ∈ B'.q.source)
    (hPT : B'.q (negGradientFlow g hf T (B.q.symm z)) ∈ range B'.P)
    (hTρ : ‖B'.q (negGradientFlow g hf T (B.q.symm z))‖ < ρ')
    {C : Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E))}
    (hC : IsCompl ((B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)) C)
    {pr : B'.stable → (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)}
    (hpr : ∀ w, pr w = Submodule.projectionOnto _ C hC (B'.stableEquivRange w - ⟨_, hPT⟩)) :
    deriv (fun t ↦ pr (B'.readStable (negGradientFlow g hf t
      (negGradientFlow g hf T (B.q.symm z))))) 0 ≠ 0 := by
  set φ := negGradientFlow g hf
  set x₁ := φ T (B.q.symm z)
  -- The slice coordinate is an affine map `Λ` of the chart value.
  set Λ : E →L[ℝ] ((B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _)) :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ C hC) ∘L
    B'.P.codRestrict (LinearMap.range (B'.P : E →ₗ[ℝ] E)) (LinearMap.mem_range_self _)
  have hψ_eq (x : M) : pr (B'.readStable x) =
      Λ (B'.q x) - Submodule.projectionOnto _ C hC ⟨_, hPT⟩ := by
    simp only [hpr, map_sub, stableEquivRange_readStable, Λ, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    congr 2
  -- The velocity of the slice coordinate is `Λ u`, for the velocity `u` of the orbit read in `B'`.
  set u := deriv (fun t ↦ B'.q (φ t x₁)) 0
  have hqγ : HasDerivAt (fun t ↦ B'.q (φ t x₁)) u 0 :=
    (hasDerivAt_comp_negGradientFlow g hf B'.mem_maximalAtlas_one
      (by rwa [Flow.map_zero_apply])).differentiableAt.hasDerivAt
  have hΛ : HasDerivAt (fun t ↦ pr (B'.readStable (φ t x₁))) (Λ u) 0 := by
    simp only [hψ_eq]
    exact (Λ.hasFDerivAt.comp_hasDerivAt 0 hqγ).sub_const _
  -- `x₁` lies on a trajectory from `c` to `c' ≠ c`, so it is not critical, and `u ≠ 0`.
  have hx₁ : x₁ ∈ Flow.unstableSet φ c ∩ Flow.stableSet φ c' :=
    ⟨(Flow.apply_mem_unstableSet_iff _ T).2 hzU,
      (Flow.apply_mem_stableSet_iff _ T).2 (Flow.mem_stableSet.2 hx₀)⟩
  have hu0 : u ≠ 0 := deriv_comp_negGradientFlow_ne_zero g hf B'.mem_maximalAtlas_one hT
    fun hcrit ↦ mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hcc hx₁
      (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
  -- The orbit of `x₁` lies in the stable set of `c'`, so `u` lies in the range of `B'.P`.
  have hPu : B'.P u = u := B'.P_deriv_comp_negGradientFlow hS' hT hTρ hx₁.2
  have hmem : u ∈ LinearMap.range (B'.P : E →ₗ[ℝ] E) := ⟨u, hPu⟩
  -- By the velocity step, `(u, 0)` lies in the transported tangent space, so `u ∈ W`.
  have hV := B.rangeProdKerEquiv_symm_deriv_mem_transportedTangent B' hz hzρ hzU hU hT
  rw [hqγ.deriv, show u = ((⟨u, hmem⟩ : LinearMap.range (B'.P : E →ₗ[ℝ] E)) : E) from rfl,
    rangeProdKerEquiv_symm_apply_range] at hV
  have hW : (⟨u, hmem⟩ : LinearMap.range (B'.P : E →ₗ[ℝ] E)) ∈
      (B.transportedTangent B' T z).comap (LinearMap.inl ℝ _ _) :=
    Submodule.mem_comap.2 (by rwa [LinearMap.inl_apply])
  -- So the projection onto `W` fixes `u`.
  have hΛu : Λ u = ⟨⟨u, hmem⟩, hW⟩ := by
    simp only [Λ, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    convert Submodule.projectionOnto_apply_left hC ⟨⟨u, hmem⟩, hW⟩ using 2
    ext
    simp [hPu]
  rw [hΛ.deriv, hΛu]
  simpa [Subtype.ext_iff] using hu0

end NegGradientBoxChart

end SymplecticGeometry

end
