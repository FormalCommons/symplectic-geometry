/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.Flow.Linearization
import SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Linearization
import SymplecticGeometry.Dynamics.Flow.Tube

/-!
# The time maps of the negative gradient flow in a chart at a critical point

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function and `q` a partial homeomorphism from `M` to
`E`. For a real `t`, the time-`t` map of the negative gradient flow `φ` of `f`, read through `q`,
is the map `q ∘ φ t ∘ q.symm : E → E`. This file studies it near the image of a critical point
`c` of `f`, in view of the box chart `q` of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`), whose properties are taken as
hypotheses, so that any chart with them can be used.

* When `q` is a chart of the maximal `C^n` atlas and `f` is `C^(n+1)`, `1 ≤ n`, the map is `C^n`
  near the image of every point that `φ t` keeps in the source of `q`.
* It fixes `q c`, and when the derivative of `q` at `c`, read in the extended chart at `c`, is the
  identity, its derivative at `q c` is `exp (t • A)`, where `A` is the chart derivative of `-∇f` at
  `c`. This follows from `SymplecticGeometry.hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm`
  by the change of chart `OpenPartialHomeomorph.hasFDerivAt_comp_comp_symm_of_extChartAt`.
* When, as for the box chart, the points `z` of a closed ball around `q c = 0` whose forward orbit
  stays in `q.symm '' closedBall 0 r` are those of the range of a map `P`, and those whose
  backward orbit stays there are those of its kernel, the map keeps both the range and the kernel
  of `P` near `0`. This holds for any flow fixing `c` in place of the negative gradient flow. The
  orbit of the image of `z` is that of `q.symm z` shifted in time by `t`; the piece of orbit
  between times `0` and `t` stays close to the fixed point `c` for `z` close to `0`, by
  compactness of the interval of times, and the same argument over a compact set of times gives
  this uniformly in the time.
* When `q` is a chart of the maximal `C²` atlas, the derivatives at a point `z` of the target of
  `q` of the time-`u` maps solve the variational equation at every time `s` at which `φ s` keeps
  `q.symm z` in the source of `q`: their derivative in `u` at `s` is the derivative of the
  coordinate field of `-∇f` in `q` at the image of `z` under the time-`s` map, composed with the
  derivative of that map at `z`. This is the case of the negative gradient flow of
  `Flow.hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas`
  (`SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation`).

## Main results

* `SymplecticGeometry.contDiffAt_comp_negGradientFlow_comp_symm`: the time maps in a chart of
  the maximal `C^n` atlas are `C^n`.
* `SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_comp_symm`: their derivative at the image
  of a critical point is `exp (t • A)`.
* `Flow.eventually_forall_comp_comp_symm_mem_range_and_eq_zero`: in a chart such as the box chart,
  the time maps of a flow fixing `c` keep the range and the kernel of `P` near `0`, uniformly over
  a compact set of times.
* `Flow.eventually_comp_comp_symm_mem_range_and_eq_zero`: the same for one time.
* `SymplecticGeometry.eventually_comp_negGradientFlow_comp_symm_mem_range_and_eq_zero`: the same
  for the negative gradient flow.
* `SymplecticGeometry.hasDerivAt_fderiv_comp_negGradientFlow_comp_symm`: the variational equation
  of the time maps in a chart of the maximal `C²` atlas, at every time.
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- **The time maps of a flow keep both factors of a box chart, uniformly over a compact set of
times.** Let `φ` be a flow on `M` fixing `c`, `q` a partial homeomorphism with `c` in its source
and `q c = 0`, and let `0 < ρ` and `0 < r` be such that for every `z` with `‖z‖ ≤ ρ`, the forward
orbit of `q.symm z` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of
`P`, and its backward orbit stays there exactly when `P z = 0`. Then for every compact set `K` of
times, the points near `0` of the range of `P` are mapped into the range of `P`, and those of the
kernel of `P` into the kernel of `P`, by the time-`t` map of `φ` read through `q`, for every
`t ∈ K` at once. -/
theorem _root_.Flow.eventually_forall_comp_comp_symm_mem_range_and_eq_zero (φ : Flow ℝ M)
    {c : M} (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqc : q c = 0) {P : E →L[ℝ] E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ range P) ∧
      ((∀ t, t ≤ 0 → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ P z = 0))
    {K : Set ℝ} (hK : IsCompact K) :
    (∀ᶠ z in 𝓝 0, ∀ t ∈ K, z ∈ range P → (q ∘ φ t ∘ q.symm) z ∈ range P) ∧
      ∀ᶠ z in 𝓝 0, ∀ t ∈ K, P z = 0 → P ((q ∘ φ t ∘ q.symm) z) = 0 := by
  set S := q.symm '' closedBall 0 r
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  have hqs : ContinuousAt q.symm 0 := q.continuousAt_symm (hqc ▸ q.map_source hcq)
  have hS : S ∈ 𝓝 c := by
    filter_upwards [q.open_source.mem_nhds hcq,
      (q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds (0 : E) hr)]
      with y hy hy'
    exact ⟨q y, hy', q.left_inv hy⟩
  -- The times between `0` and a time of `K` lie in `[-R, R]`.
  have hKR {t : ℝ} (ht : t ∈ K) : uIcc 0 t ⊆ Icc (-R) R := by
    have := abs_le.1 (Real.norm_eq_abs t ▸ mem_closedBall_zero_iff.1 (hR ht))
    exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ this
  -- Over `[-R, R]`, the orbits of the points near `c` stay in `S`.
  have htube : ∀ᶠ z in 𝓝 (0 : E), ∀ u ∈ Icc (-R) R, φ u (q.symm z) ∈ S :=
    hqs.eventually <| φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun u _ ↦ by
      rwa [hcs, hφc]
  -- Over `K`, they stay in the source of `q`, and `q` maps them into the ball of radius `ρ`.
  have hsrc : ∀ᶠ z in 𝓝 (0 : E), ∀ t ∈ K,
      φ t (q.symm z) ∈ q.source ∩ q ⁻¹' closedBall 0 ρ :=
    hqs.eventually <| φ.eventually_forall_apply_mem_of_isCompact hK fun t _ ↦ by
      rw [hcs, hφc]
      exact inter_mem (q.open_source.mem_nhds hcq)
        ((q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds 0 hρ))
  have hz : ∀ᶠ z in 𝓝 (0 : E), z ∈ closedBall 0 ρ := closedBall_mem_nhds 0 hρ
  -- The orbit of the image of `z` is the orbit of `q.symm z` shifted by `t`.
  have hshift {z : E} {t : ℝ} (hzs : φ t (q.symm z) ∈ q.source) (s : ℝ) :
      φ s (q.symm (q (φ t (q.symm z)))) = φ (s + t) (q.symm z) := by
    rw [q.left_inv hzs, Flow.map_add]
  constructor
  · filter_upwards [htube, hsrc, hz] with z hzt hzs hzρ t ht hzP
    refine (hPq _ (hzs t ht).2).1.1 fun s hs ↦ ?_
    rw [hshift (hzs t ht).1]
    rcases le_total 0 (s + t) with h | h
    · exact (hPq z hzρ).1.2 hzP _ h
    · exact hzt _ (hKR ht (mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)))
  · filter_upwards [htube, hsrc, hz] with z hzt hzs hzρ t ht hzP
    refine (hPq _ (hzs t ht).2).2.1 fun s hs ↦ ?_
    rw [hshift (hzs t ht).1]
    rcases le_total (s + t) 0 with h | h
    · exact (hPq z hzρ).2.2 hzP _ h
    · exact hzt _ (hKR ht (mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)))

/-- **The time maps of a flow keep both factors of a box chart.** Let `φ` be a flow on `M` fixing
`c`, `q` a partial homeomorphism with `c` in its source and `q c = 0`, and let `0 < ρ` and
`0 < r` be such that for every `z` with `‖z‖ ≤ ρ`, the forward orbit of `q.symm z` stays in
`q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its backward orbit stays
there exactly when `P z = 0`. Then for every `t`, the time-`t` map of `φ`, read through `q`, maps
the points near `0` of the range of `P` into the range of `P`, and those of the kernel of `P` into
the kernel of `P`. -/
theorem _root_.Flow.eventually_comp_comp_symm_mem_range_and_eq_zero (φ : Flow ℝ M) {c : M}
    (hφc : ∀ s, φ s c = c) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source) (hqc : q c = 0)
    {P : E →L[ℝ] E} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ z ∈ range P) ∧
      ((∀ t, t ≤ 0 → φ t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ P z = 0))
    (t : ℝ) :
    (∀ᶠ z in 𝓝 0, z ∈ range P → (q ∘ φ t ∘ q.symm) z ∈ range P) ∧
      ∀ᶠ z in 𝓝 0, P z = 0 → P ((q ∘ φ t ∘ q.symm) z) = 0 := by
  obtain ⟨h₁, h₂⟩ := φ.eventually_forall_comp_comp_symm_mem_range_and_eq_zero hφc hcq hqc hρ hr
    hPq isCompact_singleton (K := {t})
  exact ⟨h₁.mono fun z hz ↦ hz t rfl, h₂.mono fun z hz ↦ hz t rfl⟩

end Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The time maps of the negative gradient flow are `C^n` in a chart.** Let `f` be `C^(n+1)`,
`1 ≤ n`, and `q` a chart of the maximal `C^n` atlas. If `x` and its image under the time-`t` map
of the negative gradient flow lie in the source of `q`, then that time map, read through `q`, is
`C^n` at `q x`. -/
theorem contDiffAt_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ}
    (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {q : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (t : ℝ) {x : M} (hx : x ∈ q.source)
    (htx : negGradientFlow g hf t x ∈ q.source) :
    ContDiffAt ℝ n (q ∘ negGradientFlow g hf t ∘ q.symm) (q x) := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n q.symm (q x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hq).contMDiffAt
      (q.open_target.mem_nhds (q.map_source hx))
  have hflow : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (negGradientFlow g hf t) (q.symm (q x)) := by
    rw [q.left_inv hx]
    exact contMDiff_negGradientFlow_apply g hf (by exact_mod_cast hn) (by exact_mod_cast hfn) t x
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n q
      (negGradientFlow g hf t (q.symm (q x))) := by
    rw [q.left_inv hx]
    exact (contMDiffOn_of_mem_maximalAtlas hq).contMDiffAt (q.open_source.mem_nhds htx)
  exact contMDiffAt_iff_contDiffAt.1 (hchart.comp (q x) (hflow.comp (q x) hsymm))

/-- The time maps of the negative gradient flow, read through a partial homeomorphism `q`, fix the
image under `q` of a critical point in the source of `q`. -/
theorem comp_negGradientFlow_comp_symm_apply_self (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (t : ℝ) : (q ∘ negGradientFlow g hf t ∘ q.symm) (q c) = q c := by
  simp [q.left_inv hcq, negGradientFlow_eq_self g hf hc t]

/-- **The derivative of a time map of the negative gradient flow at a critical point, in a
chart.** Let `c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at
`c` for the metric `g`, and `q` a partial homeomorphism with `c` in its source whose derivative at
`c`, read in the extended chart at `c`, is the identity. Then for every `t`, the time-`t` map of
the negative gradient flow, read through `q`, has derivative `exp (t • A)` at `q c`. -/
theorem hasFDerivAt_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) (t : ℝ) :
    HasFDerivAt (q ∘ negGradientFlow g hf t ∘ q.symm) (exp (t • A)) (q c) :=
  q.hasFDerivAt_comp_comp_symm_of_extChartAt (negGradientFlow_eq_self g hf hc t)
    ((negGradientFlow g hf).continuous continuous_const continuous_id).continuousAt
    (hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm g hf hc hA t) hcq hqd

/-- **The time maps of the negative gradient flow keep both factors of the box chart.** Let `c`
be a critical point of `f` and `q` a partial homeomorphism with `c` in its source and `q c = 0`,
and let `0 < ρ` and `0 < r` be such that for every `z` with `‖z‖ ≤ ρ`, the forward orbit of
`q.symm z` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its
backward orbit stays there exactly when `P z = 0`, as for the chart of
`exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Then for every `t`, the time-`t` map of the
negative gradient flow, read through `q`, maps the points near `0` of the range of `P` into the
range of `P`, and those of the kernel of `P` into the kernel of `P`. -/
theorem eventually_comp_negGradientFlow_comp_symm_mem_range_and_eq_zero
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source) (hqc : q c = 0) {P : E →L[ℝ] E}
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0))
    (t : ℝ) :
    (∀ᶠ z in 𝓝 0, z ∈ range P → (q ∘ negGradientFlow g hf t ∘ q.symm) z ∈ range P) ∧
      ∀ᶠ z in 𝓝 0, P z = 0 → P ((q ∘ negGradientFlow g hf t ∘ q.symm) z) = 0 :=
  (negGradientFlow g hf).eventually_comp_comp_symm_mem_range_and_eq_zero
    (negGradientFlow_eq_self g hf hc) hcq hqc hρ hr hPq t

/-- **The variational equation of the time maps of the negative gradient flow in a chart.** Let
`f` be `C²`, `q` a chart of the maximal `C²` atlas and `z` a point of the target of `q` such that
the negative gradient flow carries `q.symm z` into the source of `q` at time `s`. Write `Ψ u` for
the time-`u` map read through `q` and `W` for the coordinate field of `-∇f` in `q`. Then the
derivative at `z` of `Ψ u`, as a function of `u`, has derivative `DW(Ψ s z) ∘ DΨ_s(z)` at `s`. The
field `W` is `C¹` near `Ψ s z` by `SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`. -/
theorem hasDerivAt_fderiv_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {z : E}
    (hz : z ∈ q.target) {s : ℝ} (hs : negGradientFlow g hf s (q.symm z) ∈ q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasDerivAt (fun u ↦ fderiv ℝ (q ∘ negGradientFlow g hf u ∘ q.symm) z)
      ((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f))
          ((q ∘ negGradientFlow g hf s ∘ q.symm) z)).comp
        (fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z)) s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hd := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf
    (IsManifold.maximalAtlas_subset_of_le (by norm_num) hq) s (q.map_target hz) hs
  rw [q.right_inv hz] at hd
  exact (negGradientFlow g hf).hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas
    (isMIntegralCurve_negGradientFlow g hf) hq hz hs ((g.contMDiff_neg_mgradient hf) _)
    (hd.differentiableAt one_ne_zero)

end SymplecticGeometry

end
