/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.EndDecay
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Complex
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.LoopChartFrameChange
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# A complex frame along a cylinder that near each end is a function of the chart point

Along the cylinder `i` of a thickened Floer trajectory `x`, this file gives a complex frame `Φ'`
with the properties of `x.cylinderComplexFrame i hdim` (`Sobolev/Frame/Complex.lean`) that is, near
each end, a smooth function of `t` and of the point of `x.cylinderMap i` read in a periodic family
of charts `κ` along the orbit of that end. The charts are those of
`ThickenedTrajectory.exists_loopChart_cylinderMap_atTop` and `_atBot` (`Sobolev/EndDecay.lean`),
in which `x.cylinderMap i (s, t) = κ (t, v (s, t))` near the end, with `v → 0`. At such an end,
`Φ' (s, t) = G (t, v (s, t))` for a map `G` on `ℝ × F` that is invertible, smooth into the tangent
bundle on each vector, of period one in `t`, and complex linear for the structure of the vertex
of the end, on `univ ×ˢ ball 0 ρ'`.

The frame is obtained from `x.cylinderComplexFrame i hdim` by
`SymplecticGeometry.Floer.exists_frame_eq_mfderiv_comp_loopChart_atTop`
(`Floer/ExponentialDecay/LoopChartFrameChange.lean`) at the positive end, and by the same theorem
at the negative end, applied to the frame reflected by `(s, t) ↦ (-s, t)`.

## Main results

* `Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart`: the frame, the
  chart data at each end, and the map `G` of each end.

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

/-- **A complex frame along a cylinder that is near each end a function of the chart point.** Let
`F` be a finite-dimensional complex inner product space with `dim_ℝ T M = 2 dim_ℂ F`. There is a
family `Φ'` of maps `F → T_(x.cylinderMap i z) M` that are invertible, smooth into the tangent
bundle on each vector, of period one in `t`, and complex linear for the structure of the flow line
`x.flowLine i`, such that at each end the following holds.

There are chart data as in `exists_loopChart_cylinderMap_atTop` (at `-∞`,
`exists_loopChart_cylinderMap_atBot`): `ρ > 0`, a loop `ψ` of unitary frames along the orbit `γ` of
the end for the structure `J_v` of its vertex, `κ : ℝ × F → M` with `κ (t, 0) = γ t`, and `a`, `v`
with `x.cylinderMap i (s, t) = κ (t, v (s, t))` near the end and the exponential bound on `v`.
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
      (∃ ρ > 0, ∃ ψ : ℝ → F →L[ℝ] E,
        IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ ∧
        ∃ κ : ℝ × F → M,
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ) ∧
        (∀ t y, κ (t + 1, y) = κ (t, y)) ∧ (∀ t, κ (t, 0) = (x.orbit i.succ).2.val t) ∧
        (∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t) ∧
        (∀ t, InjOn (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)) ∧
        (∀ t, IsOpen ((fun y ↦ κ (t, y)) '' Metric.ball 0 ρ)) ∧
        (∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
          (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)) ∧
        ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi a ×ˢ univ) ∧
          (∀ s t, v (s, t + 1) = v (s, t)) ∧
          (∀ s > a, ∀ t, ‖v (s, t)‖ < ρ ∧ x.cylinderMap i (s, t) = κ (t, v (s, t))) ∧
          (∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
            ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
              C * Real.exp (-(κ' * s))) ∧
          ∃ S ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ∃ G : ℝ × F → F →L[ℝ] E,
            (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible) ∧
            (∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
              (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ')) ∧
            (∀ t y, G (t + 1, y) = G (t, y)) ∧
            (∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
              G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w)) ∧
            ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ' (s, t) = G (t, v (s, t))) ∧
      (∃ ρ > 0, ∃ ψ : ℝ → F →L[ℝ] E,
        IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ ∧
        ∃ κ : ℝ × F → M,
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ) ∧
        (∀ t y, κ (t + 1, y) = κ (t, y)) ∧ (∀ t, κ (t, 0) = (x.orbit i.castSucc).2.val t) ∧
        (∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = ψ t) ∧
        (∀ t, InjOn (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)) ∧
        (∀ t, IsOpen ((fun y ↦ κ (t, y)) '' Metric.ball 0 ρ)) ∧
        (∀ t, (imInnerSymplecticForm F).constSmooth.IsSymplecticMapOn ω
          (fun y ↦ κ (t, y)) (Metric.ball 0 ρ)) ∧
        ∃ a : ℝ, ∃ v : ℝ × ℝ → F, ContDiffOn ℝ (⊤ : ℕ∞) v (Iio a ×ˢ univ) ∧
          (∀ s t, v (s, t + 1) = v (s, t)) ∧
          (∀ s < a, ∀ t, ‖v (s, t)‖ < ρ ∧ x.cylinderMap i (s, t) = κ (t, v (s, t))) ∧
          (∃ κ' > 0, ∃ C, ∀ s < a, ∀ t,
            ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ + ‖fderiv ℝ (fderiv ℝ v) (s, t)‖ ≤
              C * Real.exp (κ' * s)) ∧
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
  obtain ⟨ρ₁, hρ₁, ψ₁, hψ₁, κ₁, hκ₁, hκ₁per, hκ₁γ, hκ₁ψ, hκ₁inj, hκ₁open, hκ₁ω, a₁, v₁, hv₁,
    hv₁per, hv₁u, κ₁', hκ₁', C₁, hC₁⟩ := x.exists_loopChart_cylinderMap_atTop i hF
  obtain ⟨ρ₂, hρ₂, ψ₂, hψ₂, κ₂, hκ₂, hκ₂per, hκ₂γ, hκ₂ψ, hκ₂inj, hκ₂open, hκ₂ω, a₂, v₂, hv₂,
    hv₂per, hv₂u, κ₂', hκ₂', C₂, hC₂⟩ := x.exists_loopChart_cylinderMap_atBot i hF
  have hinv₁ : ∀ t, ∀ y ∈ Metric.ball (0 : F) ρ₁,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ₁ (t, y)) y).IsInvertible := fun t _ hy ↦
    (hκ₁ω t).isInvertible_mfderiv (imInnerSymplecticForm F).isNondegenerate_constSmooth hF hy
  have hinv₂ : ∀ t, ∀ y ∈ Metric.ball (0 : F) ρ₂,
      (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ₂ (t, y)) y).IsInvertible := fun t _ hy ↦
    (hκ₂ω t).isInvertible_mfderiv (imInnerSymplecticForm F).isNondegenerate_constSmooth hF hy
  -- `v → 0` along an end, uniformly in `t`, from an exponential bound
  have hdecay (v : ℝ × ℝ → F) {a κ' C : ℝ} (hκ' : 0 < κ')
      (hC : ∀ s > a, ∀ t, ‖v (s, t)‖ ≤ C * Real.exp (-(κ' * s))) :
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖v (s, t)‖ < ε := by
    intro ε hε
    have hlim : Tendsto (fun s ↦ C * Real.exp (-(κ' * s))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ'))).const_mul C)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop a] with s hs has t
    exact (hC s has t).trans_lt hs
  have hle (v : ℝ × ℝ → F) (z : ℝ × ℝ) (K : ℝ)
      (h : ‖v z‖ + ‖fderiv ℝ v z‖ + ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ K) : ‖v z‖ ≤ K := by
    linarith [norm_nonneg (fderiv ℝ v z), norm_nonneg (fderiv ℝ (fderiv ℝ v) z)]
  have hvlim₁ := hdecay v₁ hκ₁' fun s hs t ↦ hle v₁ (s, t) _ (hC₁ s hs t)
  have hvlim₂ := hdecay (fun z ↦ v₂ (-z.1, z.2)) (a := -a₂) hκ₂'
    fun s hs t ↦ by
      have h := hle v₂ (-s, t) _ (hC₂ (-s) (by linarith) t)
      rwa [mul_neg] at h
  -- the change at the positive end
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  obtain ⟨S₁, hS₁, ρ₁', hρ₁', hρ₁'ρ, G₁, Φ₁, hΦ₁inv, hΦ₁sm, hΦ₁per, hΦ₁J, -, hG₁inv, hG₁sm,
      hG₁per, hG₁J, hG₁v⟩ :=
    exists_frame_eq_mfderiv_comp_loopChart_atTop (J := fun s ↦ σ.J ((x.flowLine i).curve s))
      (isInvertible_cylinderComplexFrame hdim) (contMDiff_cylinderComplexFrame hdim)
      (cylinderComplexFrame_add_one hdim) (cylinderComplexFrame_apply_I_smul hdim)
      hb₁ hρ₁ hκ₁ hκ₁per hinv₁ hv₁ hv₁per hv₁u hvlim₁
  -- the change at the negative end, made on the frame reflected by `(s, t) ↦ (-s, t)`
  set refl : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.1, z.2)
  have hrefl : ContDiff ℝ (⊤ : ℕ∞) refl := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨b₂, hb₂⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  obtain ⟨S₂, hS₂, ρ₂', hρ₂', hρ₂'ρ, G₂, Φ₂, hΦ₂inv, hΦ₂sm, hΦ₂per, hΦ₂J, hΦ₂eq, hG₂inv, hG₂sm,
      hG₂per, hG₂J, hG₂v⟩ :=
    exists_frame_eq_mfderiv_comp_loopChart_atTop
      (J := fun s ↦ σ.J ((x.flowLine i).curve (-s))) (J₀ := σ.vertexJ (x.orbit i.castSucc).1)
      (u := fun z ↦ x.cylinderMap i (refl z)) (Φ := fun z ↦ Φ₁ (refl z)) (b := -b₂)
      (a := -a₂) (v := fun z ↦ v₂ (refl z))
      (fun z ↦ hΦ₁inv _) (fun w ↦ (hΦ₁sm w).comp hrefl.contMDiff) (fun s t ↦ hΦ₁per (-s) t)
      (fun z w ↦ hΦ₁J _ w) (fun s hs ↦ hb₂ (-s) (by linarith)) hρ₂ hκ₂ hκ₂per hinv₂
      (hv₂.comp hrefl.contDiffOn fun z hz ↦ ⟨by simpa [refl] using neg_lt.1 hz.1, mem_univ _⟩)
      (fun s t ↦ hv₂per (-s) t) (fun s hs t ↦ hv₂u (-s) (by linarith) t) hvlim₂
  refine ⟨fun z ↦ Φ₂ (refl z), fun z ↦ hΦ₂inv _, fun w ↦ ?_, fun s t ↦ hΦ₂per (-s) t,
    fun z w ↦ ?_,
    ⟨ρ₁, hρ₁, ψ₁, hψ₁, κ₁, hκ₁, hκ₁per, hκ₁γ, hκ₁ψ, hκ₁inj, hκ₁open, hκ₁ω, a₁, v₁, hv₁,
      hv₁per, hv₁u, ⟨κ₁', hκ₁', C₁, hC₁⟩, S₁ + 2, ρ₁', hρ₁', hρ₁'ρ, G₁, hG₁inv, hG₁sm, hG₁per,
      hG₁J, fun s hs t ↦ ?_⟩,
    ⟨ρ₂, hρ₂, ψ₂, hψ₂, κ₂, hκ₂, hκ₂per, hκ₂γ, hκ₂ψ, hκ₂inj, hκ₂open, hκ₂ω, a₂, v₂, hv₂,
      hv₂per, hv₂u, ⟨κ₂', hκ₂', C₂, hC₂⟩, S₂ + 2, ρ₂', hρ₂', hρ₂'ρ, G₂, hG₂inv, hG₂sm, hG₂per,
      hG₂J, fun s hs t ↦ ?_⟩⟩
  · convert (hΦ₂sm w).comp hrefl.contMDiff using 2
    have hmk {a b : M} (e : E) (h : a = b) : (⟨a, e⟩ : TangentBundle I M) = ⟨b, e⟩ := by
      subst h
      rfl
    refine hmk _ (congrArg (x.cylinderMap i) ?_)
    simp [refl]
  · have h := hΦ₂J (refl z) w
    rw [show refl (refl z) = z by simp [refl], show -(refl z).1 = z.1 by simp [refl]] at h
    exact h
  · have h := hΦ₂eq (-s) (by linarith) t
    simp only [refl, neg_neg] at h
    simp only [refl, h]
    exact hG₁v s hs t
  · simpa only [refl, neg_neg] using hG₂v (-s) (by linarith) t

end SymplecticGeometry.Floer.ThickenedTrajectory

end
