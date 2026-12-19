/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Linearization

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
  by the chain rule, the change of charts having derivative the identity at `c`.
* When, as for the box chart, the points `z` of a closed ball around `q c = 0` whose forward orbit
  stays in `q.symm '' closedBall 0 r` are those of the range of a map `P`, and those whose
  backward orbit stays there are those of its kernel, the map keeps both the range and the kernel
  of `P` near `0`. The orbit of the image of `z` is that of `q.symm z` shifted in time by `t`; the
  piece of orbit between times `0` and `t` stays close to the fixed point `c` for `z` close to `0`,
  by compactness of the interval of times.

## Main results

* `SymplecticGeometry.contDiffAt_comp_negGradientFlow_comp_symm`: the time maps in a chart of
  the maximal `C^n` atlas are `C^n`.
* `SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_comp_symm`: their derivative at the image
  of a critical point is `exp (t • A)`.
* `SymplecticGeometry.eventually_comp_negGradientFlow_comp_symm_mem_range_and_eq_zero`: in the box
  chart, they keep the range and the kernel of `P` near `0`.
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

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
    HasFDerivAt (q ∘ negGradientFlow g hf t ∘ q.symm) (exp (t • A)) (q c) := by
  set e := extChartAt 𝓘(ℝ, E) c
  set φ := negGradientFlow g hf t
  have hcs : q.symm (q c) = c := q.left_inv hcq
  have hφc : φ c = c := negGradientFlow_eq_self g hf hc t
  have hec : e.symm (e c) = c := extChartAt_to_inv c
  have hqs : ContinuousAt q.symm (q c) := q.continuousAt_symm (q.map_source hcq)
  have hφ : Continuous φ := (negGradientFlow g hf).continuous continuous_const continuous_id
  have hes : e.source ∈ 𝓝 c := extChartAt_source_mem_nhds c
  -- The change of charts `e ∘ q.symm` is a local inverse of `q ∘ e.symm`.
  have hinner : HasFDerivAt (e ∘ q.symm) (ContinuousLinearMap.id ℝ E) (q c) := by
    have hecont : ContinuousAt e (q.symm (q c)) := by
      rw [hcs]
      exact continuousAt_extChartAt c
    have hqd' : HasFDerivAt (q ∘ e.symm)
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) ((e ∘ q.symm) (q c)) := by
      rw [comp_apply, hcs, ContinuousLinearEquiv.coe_refl]
      exact hqd
    have := HasFDerivAt.of_local_left_inverse (hecont.comp hqs) hqd'
      (by
        filter_upwards [q.open_target.mem_nhds (q.map_source hcq),
          hqs.preimage_mem_nhds (hcs.symm ▸ hes)] with y hy hy'
        simp [e.left_inv hy', q.right_inv hy])
    simpa using this
  have hmid : HasFDerivAt (e ∘ φ ∘ e.symm) (exp (t • A)) ((e ∘ q.symm) (q c)) := by
    rw [comp_apply, hcs]
    exact hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm g hf hc hA t
  have houter : HasFDerivAt (q ∘ e.symm) (ContinuousLinearMap.id ℝ E)
      ((e ∘ φ ∘ e.symm) ((e ∘ q.symm) (q c))) := by
    rwa [comp_apply, comp_apply, comp_apply, hcs, hec, hφc]
  have := houter.comp (q c) (hmid.comp (q c) hinner)
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at this
  refine this.congr_of_eventuallyEq ?_
  -- Near `q c`, both `q.symm y` and its image under `φ` lie in the source of `e`.
  filter_upwards [hqs.preimage_mem_nhds (hcs.symm ▸ hes),
    (hφ.continuousAt.comp hqs).preimage_mem_nhds (by rw [comp_apply, hcs, hφc]; exact hes)]
    with y hy hy'
  simp only [comp_apply, mem_preimage] at hy hy' ⊢
  rw [e.left_inv hy, e.left_inv hy']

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
      ∀ᶠ z in 𝓝 0, P z = 0 → P ((q ∘ negGradientFlow g hf t ∘ q.symm) z) = 0 := by
  set φ := negGradientFlow g hf
  set S := q.symm '' closedBall 0 r
  have hcs : q.symm 0 = c := by rw [← hqc, q.left_inv hcq]
  have hφc (s : ℝ) : φ s c = c := negGradientFlow_eq_self g hf hc s
  have hqs : ContinuousAt q.symm 0 := q.continuousAt_symm (hqc ▸ q.map_source hcq)
  have hS : S ∈ 𝓝 c := by
    filter_upwards [q.open_source.mem_nhds hcq,
      (q.continuousAt hcq).preimage_mem_nhds (by rw [hqc]; exact closedBall_mem_nhds (0 : E) hr)]
      with y hy hy'
    exact ⟨q y, hy', q.left_inv hy⟩
  -- Between times `0` and `t`, the orbits of the points near `c` stay in `S`.
  have htube : ∀ᶠ z in 𝓝 (0 : E), ∀ u ∈ uIcc 0 t, φ u (q.symm z) ∈ S :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun u _ ↦ by
      have : ContinuousAt (fun p : E × ℝ ↦ φ p.2 (q.symm p.1)) (0, u) :=
        φ.cont'.continuousAt.comp (f := fun p : E × ℝ ↦ (p.2, q.symm p.1))
          (continuousAt_snd.prodMk
            (hqs.comp (f := fun p : E × ℝ ↦ p.1) (x := ((0 : E), u)) continuousAt_fst))
      exact this.eventually_mem (by simpa [hcs, hφc] using hS)
  have hφt : ContinuousAt (φ t ∘ q.symm) 0 :=
    (φ.continuous continuous_const continuous_id).continuousAt.comp hqs
  have hsrc : ∀ᶠ z in 𝓝 (0 : E), φ t (q.symm z) ∈ q.source :=
    hφt.eventually_mem (q.open_source.mem_nhds (by rwa [comp_apply, hcs, hφc]))
  have hball : ∀ᶠ z in 𝓝 (0 : E), (q ∘ φ t ∘ q.symm) z ∈ closedBall 0 ρ :=
    ((q.continuousAt (by rwa [comp_apply, hcs, hφc])).comp hφt).eventually_mem
      (by rw [comp_apply, comp_apply, hcs, hφc, hqc]; exact closedBall_mem_nhds 0 hρ)
  have hz : ∀ᶠ z in 𝓝 (0 : E), z ∈ closedBall 0 ρ := closedBall_mem_nhds 0 hρ
  -- The orbit of the image of `z` is the orbit of `q.symm z` shifted by `t`.
  have hshift {z : E} (hzs : φ t (q.symm z) ∈ q.source) (s : ℝ) :
      φ s (q.symm ((q ∘ φ t ∘ q.symm) z)) = φ (s + t) (q.symm z) := by
    rw [comp_apply, comp_apply, q.left_inv hzs, Flow.map_add]
  constructor
  · filter_upwards [htube, hsrc, hball, hz] with z hzt hzs hzb hzρ hzP
    refine (hPq _ hzb).1.1 fun s hs ↦ ?_
    rw [hshift hzs]
    rcases le_total 0 (s + t) with h | h
    · exact (hPq z hzρ).1.2 hzP _ h
    · exact hzt _ (mem_uIcc.2 (Or.inr ⟨by linarith, h⟩))
  · filter_upwards [htube, hsrc, hball, hz] with z hzt hzs hzb hzρ hzP
    refine (hPq _ hzb).2.1 fun s hs ↦ ?_
    rw [hshift hzs]
    rcases le_total (s + t) 0 with h | h
    · exact (hPq z hzρ).2.2 hzP _ h
    · exact hzt _ (mem_uIcc.2 (Or.inl ⟨h, by linarith⟩))

end SymplecticGeometry

end
