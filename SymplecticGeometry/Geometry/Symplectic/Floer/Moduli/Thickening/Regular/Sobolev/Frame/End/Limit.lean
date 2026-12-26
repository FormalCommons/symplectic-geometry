/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Unitary
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LoopC1Comp
import TauCeti.Analysis.Normed.Operator.Banach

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

* `SymplecticGeometry.isUnitaryLoopFrame_unitaryNormalizationAt`: the unitary normalization of a
  loop of complex frames, for a structure compatible with `ω`, is a loop of unitary frames.
* `Floer.ThickenedTrajectory.exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization`:
  the limit along any filter `l` of times, when the frame has the form above near the points
  `(s, t)` for `s` far out along `l`.
* `exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop` and `_atBot`: the
  limits at `+∞` and `-∞`, from the data at the ends in the form of
  `exists_complexFrame_eventually_eq_apply_loopChart`, in the form of the fields
  `exists_tendsto_atTop'` and `exists_tendsto_atBot'` of `CylinderFrame`.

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

section Loop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- **The unitary normalization of a loop of complex frames is a loop of unitary frames.** Let
`J` be a smooth almost complex structure compatible with `ω`, and `Φ₀ t : F → T_(γ t) M` a family
of invertible real-linear maps along `γ`, of period one together with `γ`, smooth into the
tangent bundle on each vector, and carrying multiplication by `Complex.I` to `J`. Then the unitary
normalizations `Tames.unitaryNormalizationAt` of the `Φ₀ t`, for an orthonormal basis `e` of `F`,
form a loop of unitary frames along `γ`. -/
theorem isUnitaryLoopFrame_unitaryNormalizationAt {ω : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : ω.Compatible J) (e : OrthonormalBasis ι ℂ F)
    {γ : ℝ → M} {Φ₀ : ℝ → F →L[ℝ] E} (hinv : ∀ t, (Φ₀ t).IsInvertible)
    (hγ : Function.Periodic γ 1) (hper : Function.Periodic Φ₀ 1)
    (hsm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
      fun t ↦ (⟨γ t, Φ₀ t v⟩ : TangentBundle I M))
    (hI : ∀ t v, Φ₀ t (Complex.I • v) = J (γ t) (Φ₀ t v)) :
    IsUnitaryLoopFrame ω J γ fun t ↦ hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t) := by
  have := Module.Finite.of_basis e.toBasis
  have hinv' (t : ℝ) : (hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t)).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_bijective.2
      (hJ.tames.bijective_unitaryNormalizationAt e (hinv t).bijective (hI t))
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ := (Bundle.contMDiff_proj (TangentSpace I)).comp (hsm 0)
  have hsm' (v : F) : ContMDiff 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
      fun t ↦ (⟨γ t, hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t) v⟩ : TangentBundle I M) := by
    rw [← contMDiffOn_univ]
    exact SmoothTwoForm.contMDiffOn_unitaryNormalizationAt (J := fun _ : Unit ↦ J)
      (q := fun _ ↦ ()) (fun _ ↦ hJ.tames) e
      (J.toEndomorphism.contMDiff.comp hγs).contMDiffOn (fun w ↦ (hsm w).contMDiffOn)
      (fun t _ ↦ (hinv t).bijective.1) (fun t _ ↦ hI t) v
  refine
    { isInvertible := hinv'
      periodic := fun t ↦ by simp only [hγ t, hper t]
      contMDiff := hsm'
      apply_I_smul := fun t v ↦ hJ.tames.unitaryNormalizationAt_I_smul e _ _ v
      isSymplecticFrame := ⟨?_, fun t v w ↦ ?_⟩ }
  · exact (Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff (IB := I) (F := E)
      (V := TangentSpace I) (G := F) (f := γ)
      (L := fun t ↦ hJ.tames.unitaryNormalizationAt e (γ t) (Φ₀ t)) hsm').continuous.congr
      fun q ↦ congrArg (Bundle.TotalSpace.mk (E := TangentSpace I) (γ q.1))
        ((hinv' q.1).toContinuousLinearEquiv_apply q.2).symm
  · -- The values of the frame are those of the normalization
    -- (`IsInvertible.toContinuousLinearEquiv_apply`), which `rw` cannot use since the frame is
    -- read in `TangentSpace I _` and the normalization in `E`.
    exact (congrArg₂ (ω.eval₂ (γ t)) ((hinv' t).toContinuousLinearEquiv_apply v)
      ((hinv' t).toContinuousLinearEquiv_apply w)).trans
      (hJ.tames.eval₂_unitaryNormalizationAt_of_invariant e (hinv t).bijective.1 (hI t)
        (SmoothTwoForm.invariant_iff.1 hJ.invariant _) v w)

end Loop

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

/-- **The limit of the unitary normalization along a filter.** Let `κ : ℝ × F → M` be periodic
in `t` with `κ (t, 0) = γ t`, and `G : ℝ × F → (F →L[ℝ] E)` invertible, smooth into the tangent
bundle over `κ` on each vector, and complex linear for the structure of the vertex `k` at
`κ (t, y)`, on `univ ×ˢ ball 0 ρ`, and periodic in `t`. Let `v` be differentiable at `(s, t)`
with `‖v (s, t)‖ + ‖Dv (s, t)‖ → 0` as `s` runs along `l`, uniformly in `t`, and suppose that,
for `s` far out along `l` and every `t`, near `(s, t)` the structure of the flow line is that
of the vertex `k`, `x.cylinderMap i z = κ (z.2, v z)` and `Φ₀ z = G (z.2, v z)`. Then the loop
`ψ t` of the unitary normalizations of the `G (t, 0)` is a loop of unitary frames along `γ`, and
for each `w` the points `(x.cylinderMap i z, Φ z w)` of the tangent bundle, `Φ` the unitary
normalization of `Φ₀` along the cylinder, converge in `C¹` to `t ↦ (γ t, ψ t w)` along `l`. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization {l : Filter ℝ}
    {k : Fin (n + 1)} {γ : ℝ → M} {ρ : ℝ} (hρ : 0 < ρ) {κ : ℝ × F → M}
    (hκγ : ∀ t, κ (t, 0) = γ t) (hκper : ∀ t y, κ (t + 1, y) = κ (t, y))
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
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
      (fun t ↦ hGinv _ (h0 t)) (fun t ↦ hκper t 0) (fun t ↦ hGper t 0)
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

/-- **The limit at `+∞` of the unitary normalization.** Let `κ`, `G`, `ρ` be as in
`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization`, for the orbit of the
positive end of the cylinder and the structure of its vertex. Let `v` be differentiable on
`s > a`, with `x.cylinderMap i (s, t) = κ (t, v (s, t))` and
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C exp (-κ' s)` there, for some `κ' > 0`, and let
`Φ₀ (s, t) = G (t, v (s, t))` for `s ≥ S`. Then the unitary normalization of `Φ₀` along the
cylinder tends at `+∞` to a loop of unitary frames along the orbit, as the field
`exists_tendsto_atTop'` of `CylinderFrame` asks. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atTop {ρ : ℝ}
    (hρ : 0 < ρ) {κ : ℝ × F → M} (hκγ : ∀ t, κ (t, 0) = (x.orbit i.succ).2.val t)
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y))
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.succ).1 (κ p) (G p w))
    {a : ℝ} {v : ℝ × ℝ → F} (hv : DifferentiableOn ℝ v (Ioi a ×ˢ univ))
    (hu : ∀ s > a, ∀ t, x.cylinderMap i (s, t) = κ (t, v (s, t)))
    (hdecay : ∃ κ' > 0, ∃ C, ∀ s > a, ∀ t,
      ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (-(κ' * s)))
    {S : ℝ} (hΦ₀ : ∀ s ≥ S, ∀ t, Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ ψ : ℝ → F →L[ℝ] E,
      IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.succ).1) (x.orbit i.succ).2.val ψ ∧
      ∀ w : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z w⟩ :
          TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.succ).2.val t, ψ t w⟩) atTop := by
  obtain ⟨κ', hκ', C, hC⟩ := hdecay
  obtain ⟨b, hb⟩ := eventually_atTop.1 (x.eventually_J_curve_eq_atTop i)
  refine exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization e hρ hκγ hκper
    hGinv hGsm hGper hGJ (v := v) (fun ε hε ↦ ?_) ?_
  · have hlim : Tendsto (fun s ↦ C * Real.exp (-(κ' * s))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ')).const_mul C)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop a] with s hs hsa t
    exact ⟨hv.differentiableAt (prod_mem_nhds (Ioi_mem_nhds hsa) univ_mem),
      (hC s hsa t).trans_lt hs⟩
  · filter_upwards [eventually_gt_atTop (max (max a b) S)] with s hs t
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show max (max a b) S < ((s, t) : ℝ × ℝ).1 from hs)] with ⟨s', t'⟩ hs'
    simp only [max_lt_iff] at hs'
    exact ⟨hb s' hs'.1.2.le, hu s' hs'.1.1 t', hΦ₀ s' hs'.2.le t'⟩

/-- **The limit at `-∞` of the unitary normalization.** Let `κ`, `G`, `ρ` be as in
`exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization`, for the orbit of the
negative end of the cylinder and the structure of its vertex. Let `v` be differentiable on
`s < a`, with `x.cylinderMap i (s, t) = κ (t, v (s, t))` and
`‖v (s, t)‖ + ‖Dv (s, t)‖ ≤ C exp (κ' s)` there, for some `κ' > 0`, and let
`Φ₀ (s, t) = G (t, v (s, t))` for `s ≤ -S`. Then the unitary normalization of `Φ₀` along the
cylinder tends at `-∞` to a loop of unitary frames along the orbit, as the field
`exists_tendsto_atBot'` of `CylinderFrame` asks. -/
theorem exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization_atBot {ρ : ℝ}
    (hρ : 0 < ρ) {κ : ℝ × F → M} (hκγ : ∀ t, κ (t, 0) = (x.orbit i.castSucc).2.val t)
    (hκper : ∀ t y, κ (t + 1, y) = κ (t, y))
    {G : ℝ × F → F →L[ℝ] E} (hGinv : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, (G p).IsInvertible)
    (hGsm : ∀ w, ContMDiffOn 𝓘(ℝ, ℝ × F) I.tangent (⊤ : ℕ∞)
      (fun p ↦ (⟨κ p, G p w⟩ : TangentBundle I M)) (univ ×ˢ Metric.ball 0 ρ))
    (hGper : ∀ t y, G (t + 1, y) = G (t, y))
    (hGJ : ∀ p ∈ univ ×ˢ Metric.ball (0 : F) ρ, ∀ w,
      G p (Complex.I • w) = σ.vertexJ (x.orbit i.castSucc).1 (κ p) (G p w))
    {a : ℝ} {v : ℝ × ℝ → F} (hv : DifferentiableOn ℝ v (Iio a ×ˢ univ))
    (hu : ∀ s < a, ∀ t, x.cylinderMap i (s, t) = κ (t, v (s, t)))
    (hdecay : ∃ κ' > 0, ∃ C, ∀ s < a, ∀ t,
      ‖v (s, t)‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (κ' * s))
    {S : ℝ} (hΦ₀ : ∀ s ≤ -S, ∀ t, Φ₀ (s, t) = G (t, v (s, t))) :
    ∃ ψ : ℝ → F →L[ℝ] E,
      IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit i.castSucc).1) (x.orbit i.castSucc).2.val ψ ∧
      ∀ w : F, TendstoLoopC1 I.tangent
        (fun z ↦ (⟨x.cylinderMap i z, x.cylinderUnitaryNormalization i e Φ₀ z w⟩ :
          TangentBundle I M))
        (fun t ↦ ⟨(x.orbit i.castSucc).2.val t, ψ t w⟩) atBot := by
  obtain ⟨κ', hκ', C, hC⟩ := hdecay
  obtain ⟨b, hb⟩ := eventually_atBot.1 (x.eventually_J_curve_eq_atBot i)
  refine exists_isUnitaryLoopFrame_tendstoLoopC1_cylinderUnitaryNormalization e hρ hκγ hκper
    hGinv hGsm hGper hGJ (v := v) (fun ε hε ↦ ?_) ?_
  · have hlim : Tendsto (fun s ↦ C * Real.exp (κ' * s)) atBot (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ')).const_mul C)
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_lt_atBot a] with s hs hsa t
    exact ⟨hv.differentiableAt (prod_mem_nhds (Iio_mem_nhds hsa) univ_mem),
      (hC s hsa t).trans_lt hs⟩
  · filter_upwards [eventually_lt_atBot (min (min a b) (-S))] with s hs t
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((s, t) : ℝ × ℝ).1 < min (min a b) (-S) from hs)] with ⟨s', t'⟩ hs'
    simp only [lt_min_iff] at hs'
    exact ⟨hb s' hs'.1.2.le, hu s' hs'.1.1 t', hΦ₀ s' hs'.2.le t'⟩

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
