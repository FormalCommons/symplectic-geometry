/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Analysis.ODE.ExpComparison
import SymplecticGeometry.Geometry.Manifold.Flow.Linearization
import SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Linearization
import SymplecticGeometry.Dynamics.Flow.Tube
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field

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
* Near `q c`, for such a chart `q` of the maximal `C²` atlas, the derivative of the time-`s` map
  stays within `η * |s|` of `exp (s • A)` for all `|s| ≤ 1` at once, for any `η > 0`. The
  coordinate field `W` of `-∇f` is `C¹` near `q c` with derivative `A` there
  (`SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`,
  `SymplecticGeometry.mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt`), so `DW` is within
  any `δ > 0` of `A` near `q c`; by compactness of `[-1, 1]` the orbit segments of the points
  near `q c` stay there, and Grönwall's inequality in the form of
  `norm_sub_exp_smul_le_of_hasDerivWithinAt` (`SymplecticGeometry.Analysis.ODE.ExpComparison`)
  compares the solutions of the variational equation with `exp (u • A)`.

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
* `SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`: for
  every `η > 0` there is `r > 0` such that for `s ∈ [-1, 1]` and `z` within `r` of `q c`, the
  time-`s` map read through `q` is differentiable at `z`, with derivative within `η * |s|` of
  `exp (s • A)`.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter III, §1 (Grönwall's
  inequality) and Chapter V, Theorem 3.1 (the variational equation)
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

/-- **The derivative of the time maps of the negative gradient flow near a critical point.** Let
`c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for the
metric `g`, and `q` a chart of the maximal `C²` atlas with `c` in its source whose derivative at
`c`, read in the extended chart at `c`, is the identity. Then for every `η > 0` there is `r > 0`
such that for every `s ∈ [-1, 1]` and every `z` with `‖z - q c‖ ≤ r`, the time-`s` map of the
negative gradient flow read through `q` is differentiable at `z`, and its derivative there is
within `η * |s|` of `exp (s • A)`. -/
theorem exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z ∈ closedBall (q c) r,
      DifferentiableAt ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z ∧
      ‖fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z - exp (s • A)‖ ≤ η * |s| := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := negGradientFlow g hf
  set W := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)
  have hq1 : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) hq
  have hcq' : q c ∈ q.target := q.map_source hcq
  -- The tolerance `δ` on `DW - A` that gives the error `η * |s|`.
  set K := Real.exp (2 * ‖A‖ + 1) with hKdef
  set δ := min 1 (η / K)
  have hK : 0 < K := Real.exp_pos _
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hK)
  -- Near `q c`, `DW` is within `δ` of `A`.
  set U := {y : E | ‖fderiv ℝ W y - A‖ ≤ δ} ∩ q.target
  have hU : U ∈ 𝓝 (q c) := by
    refine inter_mem ?_ (q.open_target.mem_nhds hcq')
    have hWA : fderiv ℝ W (q c) = A :=
      (mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hc hA hq1 hcq hqd).2.fderiv
    have hcont : ContinuousAt (fderiv ℝ W) (q c) :=
      (contDiffAt_mpullback_symm_neg_mgradient g hf hq hcq').continuousAt_fderiv one_ne_zero
    filter_upwards [hcont.eventually (closedBall_mem_nhds _ hδ)] with y hy
    rwa [hWA, dist_eq_norm] at hy
  -- Over the times `[-1, 1]`, the orbits of the points near `q c` stay in `q.source ∩ q ⁻¹' U`.
  have htube : ∀ᶠ z in 𝓝 (q c), ∀ u ∈ Icc (-1 : ℝ) 1, φ u (q.symm z) ∈ q.source ∩ q ⁻¹' U := by
    refine (q.continuousAt_symm hcq').eventually
      (φ.eventually_forall_apply_mem_of_isCompact isCompact_Icc fun u _ ↦ ?_)
    rw [q.left_inv hcq, negGradientFlow_eq_self g hf hc u]
    exact inter_mem (q.open_source.mem_nhds hcq) ((q.continuousAt hcq).preimage_mem_nhds hU)
  obtain ⟨r, hr, hrz⟩ :=
    nhds_basis_closedBall.eventually_iff.1 (htube.and (q.open_target.mem_nhds hcq'))
  refine ⟨r, hr, fun s hs z hz ↦ ?_⟩
  obtain ⟨hzt, hzq⟩ := hrz hz
  have hdiff : DifferentiableAt ℝ (q ∘ φ s ∘ q.symm) z := by
    have := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq1 s (q.map_target hzq)
      (hzt s hs).1
    rw [q.right_inv hzq] at this
    exact this.differentiableAt one_ne_zero
  refine ⟨hdiff, ?_⟩
  -- The derivatives at `z` solve the variational equation, with coefficient within `δ` of `A`.
  set D : ℝ → E →L[ℝ] E := fun u ↦ fderiv ℝ (q ∘ φ u ∘ q.symm) z
  have hD : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt D
      (fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) * D u) (Icc (-1) 1) u := fun u hu ↦ by
    rw [ContinuousLinearMap.mul_def]
    exact (hasDerivAt_fderiv_comp_negGradientFlow_comp_symm g hf hq hzq
      (hzt u hu).1).hasDerivWithinAt
  have hD0 : D 0 = 1 := by
    have h : q ∘ q.symm =ᶠ[𝓝 z] id := q.eventually_right_inverse hzq
    simp only [D, φ, Flow.map_zero, id_comp]
    rw [h.fderiv_eq, fderiv_id, ContinuousLinearMap.one_def]
  have hB : ∀ u ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) - A‖ ≤ δ :=
    fun u hu ↦ ((hzt u hu).2).1
  have hle := norm_sub_exp_smul_le_of_hasDerivWithinAt ⟨by norm_num, by norm_num⟩ hD hD0 hB hs
  -- It remains to bound the constant of Grönwall's inequality by `K`, using `|s| ≤ 1`.
  have hs1 : |s| ≤ 1 := abs_le.2 hs
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hC : (‖(1 : E →L[ℝ] E)‖ + Real.exp (‖A‖ * |s|) - 1) * Real.exp ((‖A‖ + δ) * |s|) ≤ K := by
    have h1 : Real.exp (‖A‖ * |s|) ≤ Real.exp ‖A‖ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hA0 hs1)
    have h2 : Real.exp ((‖A‖ + δ) * |s|) ≤ Real.exp (‖A‖ + 1) :=
      Real.exp_le_exp.2 ((mul_le_of_le_one_right (by positivity) hs1).trans (by linarith))
    calc _ ≤ Real.exp ‖A‖ * Real.exp (‖A‖ + 1) := by
          gcongr
          linarith
      _ = K := by rw [← Real.exp_add, hKdef]; ring_nf
  have hδK : δ * K ≤ η := by
    have := min_le_right 1 (η / K)
    rwa [le_div_iff₀ hK] at this
  calc _ ≤ _ := hle
    _ ≤ δ * |s| * K := by gcongr
    _ = δ * K * |s| := by ring
    _ ≤ η * |s| := by gcongr

end SymplecticGeometry

end
