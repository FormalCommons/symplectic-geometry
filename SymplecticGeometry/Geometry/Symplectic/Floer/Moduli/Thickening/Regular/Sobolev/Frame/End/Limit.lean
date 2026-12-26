/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.EndDecay
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Unitary
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Comp
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.UnitaryNormalization

/-!
# The limits at the ends of the unitary normalization of a frame along a cylinder

Let `x` be a thickened Floer trajectory and `i` one of its cylinders. Near an end of the
cylinder, read in a periodic family of charts `κ` along the orbit `γ` of that end, the cylinder
map is `x.cylinderMap i (s, t) = κ (t, v (s, t))` with `v` and its first derivative tending to
`0` uniformly in `t`. Suppose that a complex frame `Φ₀` along the cylinder is there of the form
`Φ₀ (s, t) = G (t, v (s, t))`, for a map `G` on `ℝ × F` that is invertible, smooth into the
tangent bundle over `κ` on each vector, of period one in `t` and complex linear for the structure
`J₀` of the vertex of the end, on `univ ×ˢ ball 0 ρ`; such a frame is given by
`Floer.ThickenedTrajectory.exists_complexFrame_eventually_eq_apply_loopChart`
(`Sobolev/Frame/End/Basic.lean`). This file shows that the unitary normalization
`x.cylinderUnitaryNormalization i e Φ₀` (`Sobolev/Frame/Unitary.lean`) then has a limit at that
end, as the fields `exists_tendsto_atTop'` and `exists_tendsto_atBot'` of
`Floer.ThickenedTrajectory.CylinderFrame` (`Sobolev/Frame/Basic.lean`) ask.

Write `Ĝ (t, y)` for the unitary normalization `Tames.unitaryNormalizationAt` of `G (t, y)` at
`κ (t, y)` for `J₀`. Far enough along the end, the structure of the flow line is `J₀`, so the
normalized frame at `(s, t)` is `Ĝ (t, v (s, t))`. The limit is the loop `t ↦ Ĝ (t, 0)`: it is a
loop of unitary frames along `γ` since `J₀` is compatible with `ω`
(`SymplecticGeometry.isUnitaryLoopFrame_unitaryNormalizationAt`). For each vector `w`, the points
of the tangent bundle given by the normalized frame on `w` are `K (t, v (s, t))` with
`K (t, y) = (κ (t, y), Ĝ (t, y) w)`, which is smooth near `y = 0`
(`TauCeti.SmoothTwoForm.contMDiffOn_unitaryNormalizationAt`), so they converge in `C¹` to
`K (t, 0)` by `Floer.tendstoLoopC1_comp_of_forall_eventually_norm_add_norm_fderiv_lt`
(`Floer/Moduli/Limit/LoopC1Comp.lean`); `Floer.TendstoLoopC1.congr` passes from the form
`K (t, v (s, t))`, which holds only far out, to the normalized frame.

## Main results

* `Floer.ThickenedTrajectory.exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization`:
  the limit along any filter `l` of times, when the frame has the form above near the points
  `(s, t)` for `s` far out along `l`.
* `exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop` and `_atBot`: the
  limits at `+∞` and `-∞`, in the form of the fields `exists_tendsto_atTop'` and
  `exists_tendsto_atBot'` of `CylinderFrame`, from chart data at the end
  (`IsLoopChartAtTop`, `IsLoopChartAtBot` in `Floer/ExponentialDecay/HalfCylinder.lean`) and a
  map `G` as
  `exists_complexFrame_eventually_eq_apply_loopChart` returns them.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (unitary trivializations
  along Floer cylinders and their limits at the ends).
-/

public section

open Filter Set TauCeti Topology
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

variable {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  (e : OrthonormalBasis ι ℂ F) {Φ₀ : ℝ × ℝ → F →L[ℝ] E}

/-- **The limit of the unitary normalization along a filter.** Let `γ` be of period one,
`κ : ℝ × F → M` with `κ (t, 0) = γ t`, and `G : ℝ × F → (F →L[ℝ] E)` invertible, smooth into
the tangent bundle over `κ` on each vector, and complex linear for the structure of the vertex
`k` at `κ (t, y)`, on `univ ×ˢ ball 0 ρ`, with `t ↦ G (t, 0)` of period one. Let `v` be
differentiable at `(s, t)` with `‖v (s, t)‖ + ‖Dv (s, t)‖ → 0` as `s` runs along `l`, uniformly
in `t`, and suppose that, for `s` far out along `l` and every `t`, near `(s, t)` the structure of
the flow line is that of the vertex `k`, `x.cylinderMap i z = κ (z.2, v z)` and
`Φ₀ z = G (z.2, v z)`. Then the loop `ψ t` of the unitary normalizations of the `G (t, 0)` is a
loop of unitary frames along `γ`, and for each `w` the points `(x.cylinderMap i z, Φ z w)` of the
tangent bundle, `Φ` the unitary normalization of `Φ₀` along the cylinder, converge in `C¹` to
`t ↦ (γ t, ψ t w)` along `l`. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization {l : Filter ℝ}
    {k : Fin (n + 1)} {γ : ℝ → M} (hγ : Function.Periodic γ 1) {ρ : ℝ} (hρ : 0 < ρ)
    {κ : ℝ × F → M} (hκγ : ∀ t, κ (t, 0) = γ t)
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ))
    (hGper : ∀ t, G (t + 1, 0) = G (t, 0))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, ∀ w,
      G p (Complex.I • w) = σ.vertexJ k (κ p) (G p w))
    {v : ℝ × ℝ → F} (hv : ∀ ε > 0, ∀ᶠ s in l, ∀ t, DifferentiableAt ℝ v (s, t) ∧
      ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ < ε)
    (hl : ∀ᶠ s in l, ∀ t, ∀ᶠ z in 𝓝 (s, t), σ.J ((x.flowLine i).curve z.1) = σ.vertexJ k ∧
      x.cylinderMap i z = κ (z.2, v z) ∧ Φ₀ z = G (z.2, v z)) :
    ∃ ψ : ℝ → F →L[ℝ] E, IsUnitaryLoopFrame ω (σ.vertexJ k) γ ψ ∧
      ∀ w : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z w⟩ :
          TangentBundle I M))
        (fun t ↦ ⟨γ t, ψ t w⟩) l := by
  obtain rfl : (fun t ↦ κ (t, 0)) = γ := funext hκγ
  have hc := σ.compatible_vertexJ k
  have h0 (t : ℝ) : ((t, 0) : ℝ × F) ∈ univ ×ˢ Metric.ball (0 : F) ρ :=
    ⟨mem_univ _, Metric.mem_ball_self hρ⟩
  -- `Ĝ`, the unitary normalization of `G`, is smooth into the tangent bundle on each vector
  set Ĝ : ℝ × F → F →L[ℝ] E := fun p ↦ hc.tames.unitaryNormalizationAt e (κ p) (G p)
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × F) I (⊤ : ℕ∞) κ (univ ×ˢ Metric.ball 0 ρ) :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn (hGsm 0)
  have hĜ (w : F) : ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, Ĝ p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ) :=
    SmoothTwoForm.contMDiffOn_unitaryNormalizationAt (J := fun _ : Unit ↦ σ.vertexJ k)
      (q := fun _ ↦ ()) (fun _ ↦ hc.tames) e
      ((σ.vertexJ k).toEndomorphism.contMDiff.comp_contMDiffOn hκs) hGsm
      (fun p hp ↦ (hGinv p hp).bijective.1) hGJ w
  have hw₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) (⊤ : ℕ∞) fun t : ℝ ↦ ((t, 0) : ℝ × F) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun t ↦ Ĝ (t, 0), isUnitaryLoopFrame_unitaryNormalizationAt hc e
      (fun t ↦ hGinv _ (h0 t)) hγ hGper
      (fun w ↦ (hGsm w).comp_contMDiff hw₀ h0) (fun t w ↦ hGJ _ (h0 t) w), fun w ↦ ?_⟩
  -- `K (t, y) = (κ (t, y), Ĝ (t, y) w)` is `C¹` at the points `(t, 0)`
  have hK (t : ℝ) : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, F)) I.tangent 1
      (fun p ↦ (⟨κ p, Ĝ p w⟩ : TangentBundle I M)) (t, 0) := by
    have hKt := ((hĜ w).contMDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (h0 t))).of_le
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hKt
    exact hKt
  refine (tendstoLoopC1_comp_of_forall_eventually_norm_add_norm_fderiv_lt hK hv).congr ?_
  filter_upwards [hl] with s hs t
  filter_upwards [hs t] with z ⟨hJz, huz, hΦz⟩
  have hN : x.cylinderUnitaryNormalization i e Φ₀ z = Ĝ (z.2, v z) := by
    rw [cylinderUnitaryNormalization_def]
    exact SmoothTwoForm.Tames.unitaryNormalizationAt_congr rfl hJz _ _ e huz hΦz
  rw [hN, huz]

/-- **The limit at `+∞` of the unitary normalization.** Let `ρ`, `ψ'`, `κ`, `a`, `v` be chart
data at the positive end of the cylinder (`IsLoopChartAtTop`), and let `G`, `ρ' > 0` be as in
`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization` on `univ ×ˢ ball 0 ρ'`,
for the structure of the vertex of that end, with `G` of period one in `t` and, for `s ≥ S`,
`‖v (s, t)‖ < ρ'` and `Φ₀ (s, t) = G (t, v (s, t))`: the end data that
`exists_complexFrame_eventually_eq_apply_loopChart` gives. Then the unitary normalization of `Φ₀`
along the cylinder tends at `+∞` to a loop of unitary frames along the orbit, as the field
`exists_tendsto_atTop'` of `CylinderFrame` asks. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop
    [FiniteDimensional ℂ F] {ρ : ℝ} {ψ' : ℝ → F →L[ℝ] E} {κ : ℝ × F → M} {a : ℝ}
    {v : ℝ × ℝ → F}
    (h : IsLoopChartAtTop ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val
      (x.cylinderMap i) ρ ψ' κ a v) {S ρ' : ℝ} (hρ' : 0 < ρ')
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w))
    (hΦ₀ : ∀ s ≥ S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ ψ : ℝ → F →L[ℝ] E,
      IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ ∧
      ∀ w : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z w⟩ :
          TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.succ).2.val t, ψ t w⟩) atTop := by
  obtain ⟨κ', hκ', C, hC⟩ := h.exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp
  obtain ⟨b, hb⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  have hv : DifferentiableOn ℝ v (Ioi a ×ˢ univ) := h.contDiffOn.differentiableOn (by simp)
  refine exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization e
    (fun t ↦ (h.apply_zero (t + 1)).symm.trans ((h.periodic t 0).trans (h.apply_zero t))) hρ'
    h.apply_zero hGinv hGsm (fun t ↦ hGper t 0) hGJ (v := v) (fun ε hε ↦ ?_) ?_
  · have hlim : Tendsto (fun s ↦ C * Real.exp (-(κ' * s))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ')).const_mul C)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop a] with s hs hsa t
    exact ⟨hv.differentiableAt (prod_mem_nhds (Ioi_mem_nhds hsa) univ_mem),
      ((hC s hsa t).trans' (le_add_of_nonneg_right (by positivity))).trans_lt hs⟩
  · filter_upwards [eventually_gt_atTop (max (max a b) S)] with s hs t
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show max (max a b) S < ((s, t) : ℝ × ℝ).1 from hs)] with ⟨s', t'⟩ hs'
    simp only [max_lt_iff] at hs'
    exact ⟨hb s' hs'.1.2.le, h.apply_eq s' hs'.1.1 t', (hΦ₀ s' hs'.2.le t').2⟩

/-- **The limit at `-∞` of the unitary normalization.** Let `ρ`, `ψ'`, `κ`, `a`, `v` be chart
data at the negative end of the cylinder (`IsLoopChartAtBot`), and let `G`, `ρ' > 0` be as in
`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization` on `univ ×ˢ ball 0 ρ'`,
for the structure of the vertex of that end, with `G` of period one in `t` and, for `s ≤ -S`,
`‖v (s, t)‖ < ρ'` and `Φ₀ (s, t) = G (t, v (s, t))`: the end data that
`exists_complexFrame_eventually_eq_apply_loopChart` gives. Then the unitary normalization of `Φ₀`
along the cylinder tends at `-∞` to a loop of unitary frames along the orbit, as the field
`exists_tendsto_atBot'` of `CylinderFrame` asks. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atBot
    [FiniteDimensional ℂ F] {ρ : ℝ} {ψ' : ℝ → F →L[ℝ] E} {κ : ℝ × F → M} {a : ℝ}
    {v : ℝ × ℝ → F}
    (h : IsLoopChartAtBot ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val
      (x.cylinderMap i) ρ ψ' κ a v) {S ρ' : ℝ} (hρ' : 0 < ρ')
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ'))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ', ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ p) (G p w))
    (hΦ₀ : ∀ s ≤ -S, ∀ t, ‖v (s, t)‖ < ρ' ∧ Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ ψ : ℝ → F →L[ℝ] E,
      IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ ∧
      ∀ w : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z w⟩ :
          TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.castSucc).2.val t, ψ t w⟩) atBot := by
  obtain ⟨κ', hκ', C, hC⟩ := h.exists_norm_add_norm_fderiv_add_norm_fderiv_fderiv_le_exp
  obtain ⟨b, hb⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  have hv : DifferentiableOn ℝ v (Iio a ×ˢ univ) := h.contDiffOn.differentiableOn (by simp)
  refine exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization e
    (fun t ↦ (h.apply_zero (t + 1)).symm.trans ((h.periodic t 0).trans (h.apply_zero t))) hρ'
    h.apply_zero hGinv hGsm (fun t ↦ hGper t 0) hGJ (v := v) (fun ε hε ↦ ?_) ?_
  · have hlim : Tendsto (fun s ↦ C * Real.exp (κ' * s)) atBot (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ')).const_mul C)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_lt_atBot a] with s hs hsa t
    exact ⟨hv.differentiableAt (prod_mem_nhds (Iio_mem_nhds hsa) univ_mem),
      ((hC s hsa t).trans' (le_add_of_nonneg_right (by positivity))).trans_lt hs⟩
  · filter_upwards [eventually_lt_atBot (min (min a b) (-S))] with s hs t
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((s, t) : ℝ × ℝ).1 < min (min a b) (-S) from hs)] with ⟨s', t'⟩ hs'
    simp only [lt_min_iff] at hs'
    exact ⟨hb s' hs'.1.2.le, h.apply_eq s' hs'.1.1 t', (hΦ₀ s' hs'.2.le t').2⟩


end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
