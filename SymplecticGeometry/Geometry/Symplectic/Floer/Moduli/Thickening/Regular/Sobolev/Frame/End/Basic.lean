/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.EndDecay
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Complex
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChart.FrameChange
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.HigherOrder.EndBound

/-!
# A complex frame along a cylinder that near each end is a function of the chart point

Along the cylinder `i` of a thickened Floer trajectory `x`, this file gives a complex frame `Φ'`
with the properties of `x.cylinderComplexFrame i hdim` (`Sobolev/Frame/Complex.lean`) that is, near
each end, a smooth function of `t` and of the point of `x.cylinderMap i` read in a periodic family
of charts `κ` along the orbit of that end. The charts are chart data in the sense of
`Floer.IsLoopChartAtTop` and `IsLoopChartAtBot` (`Floer/ExponentialDecay/HalfCylinder.lean`), as
`exists_loopChart_cylinderMap_atTop` and `_atBot` give them, in which
`x.cylinderMap i (s, t) = κ (t, v (s, t))` near the end, with `v → 0`. At such an end,
`Φ' (s, t) = G (t, v (s, t))` for a map `G` on `ℝ × F` that is invertible, smooth into the tangent
bundle on each vector, of period one in `t`, and complex linear for the structure of the vertex
of the end, on `univ ×ˢ ball 0 ρ'`.

The frame is obtained from `x.cylinderComplexFrame i hdim` by
`SymplecticGeometry.Floer.exists_frame_eventually_eq_apply_loopChart_atTop`
(`Floer/ExponentialDecay/LoopChart/FrameChange.lean`) at the positive end, and by the same theorem
at the negative end, applied to the frame reflected by `(s, t) ↦ (-s, t)`. This uses the chart
data only through the fields of `IsLoopChartAtTop` and `IsLoopChartAtBot`, so it is done once for
chart data given as hypotheses, and applied both to the chart data of `Sobolev/EndDecay.lean` and
to those of `HigherOrder/EndBound.lean`, in which every derivative of `v` is bounded.

## Main results

* `Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_of_isLoopChart`: for given
  chart data at each end, the frame and the map `G` of each end.
* `Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart`: the frame, the
  chart data at each end, and the map `G` of each end.
* `Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart_bounded`: the same,
  for chart data in which every derivative of `v` is bounded near the end.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (trivializations along
  Floer cylinders).
-/

public section

open Filter Function Set TauCeti Topology
open scoped Manifold

namespace SymplecticGeometry.Floer.ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q β h 𝔰 A) (i : Fin (x.domain.length + 1))

/-- **A complex frame along a cylinder that is near each end a function of given chart data.**
Let `F` be a finite-dimensional complex inner product space with `dim_ℝ T M = 2 dim_ℂ F`, and let
`ρ₁`, `ψ₁`, `κ₁`, `a₁`, `v₁` be chart data for `x.cylinderMap i` at its positive end, in the sense
of `IsLoopChartAtTop`, and `ρ₂`, `ψ₂`, `κ₂`, `a₂`, `v₂` chart data at its negative end, in the
sense of `IsLoopChartAtBot`. There is a family `Φ'` of maps `F → T_(x.cylinderMap i z) M` that
are invertible, smooth into the tangent bundle on each vector, of period one in `t`, and complex
linear for the structure of the flow line `x.flowLine i`, such that at each end, with `ρ`, `κ`,
`v` the chart data of that end, the following holds. There are `S`, `ρ' ∈ (0, ρ]` and
`G : ℝ × F → (F →L[ℝ] E)`, invertible, smooth into the tangent bundle over `κ` on each vector,
and carrying multiplication by `Complex.I` to `J_v` at `κ (t, y)`, on `univ ×ˢ ball 0 ρ'`, and of
period one in `t`, such that `‖v (s, t)‖ < ρ'` and `Φ' (s, t) = G (t, v (s, t))` for `s ≥ S`
(for `s ≤ -S` at `-∞`). -/
theorem exists_complexFrame_eventually_eq_apply_of_isLoopChart
    (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) {ρ₁ : ℝ} {ψ₁ : ℝ → F →L[ℝ] E}
    {κ₁ : ℝ × F → M} {a₁ : ℝ} {v₁ : ℝ × ℝ → F}
    (h₁ : IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      (x.cylinderMap i) ρ₁ ψ₁ κ₁ a₁ v₁)
    {ρ₂ : ℝ} {ψ₂ : ℝ → F →L[ℝ] E} {κ₂ : ℝ × F → M} {a₂ : ℝ} {v₂ : ℝ × ℝ → F}
    (h₂ : IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      (x.cylinderMap i) ρ₂ ψ₂ κ₂ a₂ v₂) :
    ∃ Φ' : ℝ × ℝ → F →L[ℝ] E, (∀ z, (Φ' z).IsInvertible) ∧
      (∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
        fun z ↦ (⟨x.cylinderMap i z, Φ' z w⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ' (s, t + 1) = Φ' (s, t)) ∧
      (∀ z w, Φ' z (Complex.I • w) =
        σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ' z w)) ∧
      (∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ₁ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ₁ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ₁ p) (G p w)) ∧
          ∀ s ≥ S, ∀ t, ‖v₁ (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v₁ (s, t))) ∧
      (∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ₂ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ₂ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ₂ p) (G p w)) ∧
          ∀ s ≤ -S, ∀ t, ‖v₂ (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v₂ (s, t))) := by
  -- along the negative end, `v₂ (-s, t) → 0` as `s → ∞`, uniformly in `t`
  have hvlim₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v₂ (-s, t)‖ < ε := fun ε hε ↦
    tendsto_neg_atTop_atBot.eventually (h₂.eventually_norm_lt ε hε)
  -- the change at the positive end
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  obtain ⟨S₁, hS₁, ρ₁', hρ₁', hρ₁'ρ, G₁, Φ₁, hΦ₁inv, hΦ₁sm, hΦ₁per, hΦ₁J, -, hG₁inv, hG₁sm,
      hG₁per, hG₁J, hG₁v⟩ :=
    exists_frame_eventually_eq_apply_loopChart_atTop (J := fun s ↦ σ.J ((x.flowLine i).curve s))
      (isInvertible_cylinderComplexFrame hdim) (contMDiff_cylinderComplexFrame hdim)
      (cylinderComplexFrame_add_one hdim) (cylinderComplexFrame_apply_I_smul hdim)
      hb₁ h₁.pos h₁.contMDiffOn h₁.periodic h₁.isInvertible_mfderiv h₁.contDiffOn h₁.periodic_snd
      h₁.apply_eq h₁.eventually_norm_lt
  -- the change at the negative end, made on the frame reflected by `(s, t) ↦ (-s, t)`
  set refl : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.1, z.2)
  have hrefl : ContDiff ℝ (⊤ : ℕ∞) refl := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨b₂, hb₂⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  obtain ⟨S₂, hS₂, ρ₂', hρ₂', hρ₂'ρ, G₂, Φ₂, hΦ₂inv, hΦ₂sm, hΦ₂per, hΦ₂J, hΦ₂eq, hG₂inv, hG₂sm,
      hG₂per, hG₂J, hG₂v⟩ :=
    exists_frame_eventually_eq_apply_loopChart_atTop
      (J := fun s ↦ σ.J ((x.flowLine i).curve (-s))) (J₀ := σ.vertexJ (x.orbit i.castSucc).1)
      (u := fun z ↦ x.cylinderMap i (refl z)) (Φ := fun z ↦ Φ₁ (refl z)) (b := -b₂)
      (a := -a₂) (v := fun z ↦ v₂ (refl z))
      (fun z ↦ hΦ₁inv _) (fun w ↦ (hΦ₁sm w).comp hrefl.contMDiff) (fun s t ↦ hΦ₁per (-s) t)
      (fun z w ↦ hΦ₁J _ w) (fun s hs ↦ hb₂ (-s) (by linarith)) h₂.pos h₂.contMDiffOn h₂.periodic
      h₂.isInvertible_mfderiv (h₂.contDiffOn.comp hrefl.contDiffOn fun z hz ↦
        ⟨by simpa [refl] using neg_lt.1 hz.1, mem_univ _⟩)
      (fun s t ↦ h₂.periodic_snd (-s) t)
      (fun s hs t ↦ h₂.apply_eq (-s) (by linarith) t) hvlim₂
  refine ⟨fun z ↦ Φ₂ (refl z), fun z ↦ hΦ₂inv _, fun w ↦ ?_, fun s t ↦ hΦ₂per (-s) t,
    fun z w ↦ ?_,
    ⟨S₁ + 2, ρ₁', hρ₁', hρ₁'ρ, G₁, hG₁inv, hG₁sm, hG₁per, hG₁J, fun s hs t ↦ ?_⟩,
    ⟨S₂ + 2, ρ₂', hρ₂', hρ₂'ρ, G₂, hG₂inv, hG₂sm, hG₂per, hG₂J, fun s hs t ↦ ?_⟩⟩
  · convert (hΦ₂sm w).comp hrefl.contMDiff using 2
    exact congrArg (fun y ↦ (⟨x.cylinderMap i y, _⟩ : TangentBundle I M)) (by simp [refl])
  · have h := hΦ₂J (refl z) w
    rw [show refl (refl z) = z by simp [refl], show -(refl z).1 = z.1 by simp [refl]] at h
    exact h
  · have h := hΦ₂eq (-s) (by linarith) t
    simp only [refl, neg_neg] at h
    simp only [refl, h]
    exact hG₁v s hs t
  · simpa only [refl, neg_neg] using hG₂v (-s) (by linarith) t

/-- **A complex frame along a cylinder that is near each end a function of the chart point.** Let
`F` be a finite-dimensional complex inner product space with `dim_ℝ T M = 2 dim_ℂ F`. There is a
family `Φ'` of maps `F → T_(x.cylinderMap i z) M` that are invertible, smooth into the tangent
bundle on each vector, of period one in `t`, and complex linear for the structure of the flow line
`x.flowLine i`, such that at each end the following holds.

There are chart data `ρ`, `ψ`, `κ`, `a`, `v` at the end, in the sense of `IsLoopChartAtTop`
(at `-∞`, `IsLoopChartAtBot`): `ρ > 0`, a loop `ψ` of unitary frames along the orbit `γ` of the
end for the structure `J_v` of its vertex, `κ : ℝ × F → M` with `κ (t, 0) = γ t`, and `v` with
`x.cylinderMap i (s, t) = κ (t, v (s, t))` near the end and the exponential bound on `v`.
There are also `S`, `ρ' ∈ (0, ρ]` and `G : ℝ × F → (F →L[ℝ] E)`, invertible, smooth into the
tangent bundle over `κ` on each vector, and carrying multiplication by `Complex.I` to `J_v` at
`κ (t, y)`, on `univ ×ˢ ball 0 ρ'`, and of period one in `t`, such that `‖v (s, t)‖ < ρ'` and
`Φ' (s, t) = G (t, v (s, t))` for `s ≥ S` (for `s ≤ -S` at `-∞`). -/
theorem exists_complexFrame_eventually_eq_apply_loopChart
    (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    ∃ Φ' : ℝ × ℝ → F →L[ℝ] E, (∀ z, (Φ' z).IsInvertible) ∧
      (∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
        fun z ↦ (⟨x.cylinderMap i z, Φ' z w⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ' (s, t + 1) = Φ' (s, t)) ∧
      (∀ z w, Φ' z (Complex.I • w) =
        σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ' z w)) ∧
      (∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1)
          (x.orbit i.succ).2.val (x.cylinderMap i) ρ ψ κ a v ∧
        ∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w)) ∧
          ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t))) ∧
      (∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1)
          (x.orbit i.castSucc).2.val (x.cylinderMap i) ρ ψ κ a v ∧
        ∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ p) (G p w)) ∧
          ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t))) := by
  have hF : Module.finrank ℝ F = Module.finrank ℝ E := by
    rw [hdim, finrank_real_of_complex]
  obtain ⟨ρ₁, ψ₁, κ₁, a₁, v₁, h₁⟩ := x.exists_loopChart_cylinderMap_atTop i hF
  obtain ⟨ρ₂, ψ₂, κ₂, a₂, v₂, h₂⟩ := x.exists_loopChart_cylinderMap_atBot i hF
  obtain ⟨Φ', hinv, hsm, hper, hJ, hG₁, hG₂⟩ :=
    x.exists_complexFrame_eventually_eq_apply_of_isLoopChart i hdim h₁ h₂
  exact ⟨Φ', hinv, hsm, hper, hJ, ⟨ρ₁, ψ₁, κ₁, a₁, v₁, h₁, hG₁⟩, ⟨ρ₂, ψ₂, κ₂, a₂, v₂, h₂, hG₂⟩⟩

/-- **A complex frame along a cylinder that is near each end a function of chart data with
every derivative bounded.** The conclusion of `exists_complexFrame_eventually_eq_apply_loopChart`,
with chart data `ρ`, `ψ`, `κ`, `a`, `v` at each end in which, moreover, for every `m` the `m`-th
derivative of `v` is bounded on `s > a` (on `s < a` at `-∞`), uniformly in `t`, as
`exists_loopChart_cylinderMap_bounded_atTop` and `_atBot` (`HigherOrder/EndBound.lean`) give
them. -/
theorem exists_complexFrame_eventually_eq_apply_loopChart_bounded
    (hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ F) :
    ∃ Φ' : ℝ × ℝ → F →L[ℝ] E, (∀ z, (Φ' z).IsInvertible) ∧
      (∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
        fun z ↦ (⟨x.cylinderMap i z, Φ' z w⟩ : TangentBundle I M)) ∧
      (∀ s t, Φ' (s, t + 1) = Φ' (s, t)) ∧
      (∀ z w, Φ' z (Complex.I • w) =
        σ.J ((x.flowLine i).curve z.1) (x.cylinderMap i z) (Φ' z w)) ∧
      (∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1)
          (x.orbit i.succ).2.val (x.cylinderMap i) ρ ψ κ a v ∧
        (∀ m : ℕ, ∃ C, ∀ s > a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C) ∧
        ∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w)) ∧
          ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t))) ∧
      (∃ ρ, ∃ ψ : ℝ → F →L[ℝ] E, ∃ κ a v, IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1)
          (x.orbit i.castSucc).2.val (x.cylinderMap i) ρ ψ κ a v ∧
        (∀ m : ℕ, ∃ C, ∀ s < a, ∀ t, ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C) ∧
        ∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
          (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
            (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
          (∀ t y, G (t + 1, y) = G (t, y)) ∧
          (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
            G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ p) (G p w)) ∧
          ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t))) := by
  have hF : Module.finrank ℝ F = Module.finrank ℝ E := by
    rw [hdim, finrank_real_of_complex]
  obtain ⟨ρ₁, ψ₁, κ₁, a₁, v₁, h₁, hb₁⟩ := x.exists_loopChart_cylinderMap_bounded_atTop i hF
  obtain ⟨ρ₂, ψ₂, κ₂, a₂, v₂, h₂, hb₂⟩ := x.exists_loopChart_cylinderMap_bounded_atBot i hF
  obtain ⟨Φ', hinv, hsm, hper, hJ, hG₁, hG₂⟩ :=
    x.exists_complexFrame_eventually_eq_apply_of_isLoopChart i hdim h₁ h₂
  exact ⟨Φ', hinv, hsm, hper, hJ, ⟨ρ₁, ψ₁, κ₁, a₁, v₁, h₁, hb₁, hG₁⟩,
    ⟨ρ₂, ψ₂, κ₂, a₂, v₂, h₂, hb₂, hG₂⟩⟩

end SymplecticGeometry.Floer.ThickenedTrajectory

end
