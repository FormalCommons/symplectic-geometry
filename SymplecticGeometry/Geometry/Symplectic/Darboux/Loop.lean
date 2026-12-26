/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Manifold.LoopChart
import SymplecticGeometry.Geometry.Symplectic.Darboux.PeriodicMoser
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# A periodic family of Darboux charts along a loop

Let `θ` be a closed two-form on a σ-compact Hausdorff boundaryless manifold `M`, `γ : ℝ → M` a
smooth loop of period `1`, which need not be embedded, and `Φ t : F → T_{γ t} M` a smooth loop of
linear isomorphisms of period `1`, where `F` is a real vector space of finite dimension with a
symplectic form `ω₀`, and `Φ t` carries `ω₀` to `θ` at `γ t`. Then
`TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq` gives a radius
`ρ > 0` and a map `κ : ℝ × F → M`, smooth on `ℝ × B(0, ρ)` and of period `1` in `t`, such that
each `κ t = κ (t, ·)` sends `0` to `γ t` with derivative `Φ t` there, is injective with open image
on `B(0, ρ)`, and pulls `θ` back to `ω₀` there.

The proof starts from the periodic family of charts `κ⁰` with the right `1`-jet along `γ`
(`SymplecticGeometry.exists_loopChart`). The forms `σ_t = (κ⁰ t)^* θ` on the ball of that family
are closed (`TauCeti.SmoothForm.IsClosed.extDeriv_mpullback_eq_zero`), equal `ω₀` at `0`, and are
jointly smooth in `(t, y)`, being the restrictions to `F` of the pullback of `θ` along `κ⁰` on
`ℝ × F` (`TauCeti.SmoothForm.contDiffOn_mpullback_prodMk`). Moser's argument for such a
periodic family
(`exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq_of_extDeriv_eq_zero`)
gives diffeomorphisms `χ_t` of `F`, periodic in `t`, fixing `0` with derivative the identity there,
with `χ_t^* σ_t = ω₀` on a common ball, and `κ t = κ⁰ t ∘ χ_t`.

## Main results

* `SymplecticGeometry.IsDarbouxLoopChart`: a periodic family of Darboux charts along a loop on a
  ball, with a given derivative at the loop; `IsDarbouxLoopChart.isInvertible_mfderiv`: its charts
  have invertible derivatives on the ball when `F` has the dimension of `M`.
* `TauCeti.SmoothForm.IsClosed.exists_periodic_isSymplecticMapOn_mfderiv_eq`: a smooth
  periodic family of Darboux charts along a loop with a prescribed derivative at the loop.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2
  (Moser's argument and Darboux's theorem).
-/

public section

open Set Function Metric SymplecticGeometry TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

section IsDarbouxLoopChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A periodic family of Darboux charts along a loop.** Let `ω₀` be a symplectic form on the
real vector space `F`, `θ` a two-form on `M`, `γ : ℝ → M` a loop and `Φ t : F →L[ℝ] E` linear
maps. The predicate says that `ρ > 0` and that `κ : ℝ × F → M` is smooth on
`univ ×ˢ ball 0 ρ`, of period `1` in `t`, with `κ (t, 0) = γ t` and the derivative of `κ (t, ·)`
at `0` equal to `Φ t`, and that each `κ (t, ·)` is injective on `ball 0 ρ`, has an open image,
and is a symplectic map there from the constant form `ω₀` to `θ`. -/
structure IsDarbouxLoopChart (ω₀ : SymplecticForm F) (θ : SmoothTwoForm I M) (γ : ℝ → M)
    (Φ : ℝ → F →L[ℝ] E) (ρ : ℝ) (κ : ℝ × F → M) : Prop where
  /-- The radius of the ball of the charts is positive. -/
  pos : 0 < ρ
  /-- The chart family is smooth on `univ ×ˢ ball 0 ρ`. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ ball 0 ρ)
  /-- The chart family has period `1` in `t`. -/
  periodic : ∀ t y, κ (t + 1, y) = κ (t, y)
  /-- The chart at time `t` sends `0` to `γ t`. -/
  apply_zero : ∀ t, κ (t, 0) = γ t
  /-- The derivative at `0` of the chart at time `t` is `Φ t`. -/
  mfderiv_zero : ∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = Φ t
  /-- Each chart is injective on the ball. -/
  injOn : ∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ)
  /-- Each chart has an open image on the ball. -/
  isOpen_image : ∀ t, IsOpen ((fun y ↦ κ (t, y)) '' ball 0 ρ)
  /-- Each chart is symplectic on the ball, from the constant form `ω₀` to `θ`. -/
  isSymplecticMapOn : ∀ t, ω₀.constSmooth.IsSymplecticMapOn θ (fun y ↦ κ (t, y)) (ball 0 ρ)

/-- If `F` and the model space `E` of `M` have the same finite dimension, then the derivative of
each chart of a periodic family of Darboux charts is invertible at every point of the ball. -/
theorem IsDarbouxLoopChart.isInvertible_mfderiv [FiniteDimensional ℝ E]
    {ω₀ : SymplecticForm F} {θ : SmoothTwoForm I M} {γ : ℝ → M} {Φ : ℝ → F →L[ℝ] E} {ρ : ℝ}
    {κ : ℝ × F → M} (h : IsDarbouxLoopChart ω₀ θ γ Φ ρ κ)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) (t : ℝ) (y : F) (hy : y ∈ ball 0 ρ) :
    (mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) y).IsInvertible :=
  (h.isSymplecticMapOn t).isInvertible_mfderiv ω₀.isNondegenerate_constSmooth hF hy

end IsDarbouxLoopChart

end SymplecticGeometry

namespace TauCeti.SmoothForm.IsClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A periodic family of Darboux charts along a loop.** Let `θ` be a closed two-form on a
σ-compact Hausdorff boundaryless smooth manifold `M`, `F` a real vector space of finite
dimension with a symplectic form `ω₀`, `γ : ℝ → M` of period `1`, and `Φ t : F →L[ℝ] E` of
period `1` and bijective, with each `t ↦ Φ t v`, read in `T_{γ t} M`, smooth in the tangent
bundle, and with `θ (Φ t v, Φ t w) = ω₀ (v, w)` at `γ t`. Then there are `ρ` and `κ : ℝ × F → M`
forming a periodic family of Darboux charts along `γ` with derivative `Φ t` at `0`, in the sense
of `SymplecticGeometry.IsDarbouxLoopChart`: `ρ > 0`, `κ` is smooth on `univ ×ˢ ball 0 ρ`, with
`κ (t + 1, y) = κ (t, y)`, `κ (t, 0) = γ t` and the derivative of `κ (t, ·)` at `0` equal to
`Φ t`, and each `κ (t, ·)` is injective on `ball 0 ρ`, has an open image, and is a symplectic map
there from the constant form `ω₀` to `θ`. -/
theorem exists_periodic_isSymplecticMapOn_mfderiv_eq {θ : SmoothTwoForm I M} (hθ : θ.IsClosed)
    (ω₀ : SymplecticForm F) {γ : ℝ → M} {Φ : ℝ → F →L[ℝ] E}
    (hγ : Periodic γ 1) (hΦ : Periodic Φ 1)
    (hΦs : ∀ v, ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t ↦ (Bundle.TotalSpace.mk' E (γ t) (Φ t v) : TangentBundle I M)))
    (hΦb : ∀ t, Bijective (Φ t))
    (hΦθ : ∀ t v w, θ.eval₂ (γ t) (Φ t v) (Φ t w) = ω₀ v w) :
    ∃ ρ : ℝ, ∃ κ : ℝ × F → M, IsDarbouxLoopChart ω₀ θ γ Φ ρ κ := by
  obtain ⟨r, hr, κ₀, hκs, hκp, hκγ, hκd, hκinj, -, hκloc⟩ :=
    exists_loopChart hγ hΦ hΦs hΦb
  -- each `κ⁰ t` is smooth near every point of the ball
  have hκt : ∀ t, ∀ y ∈ ball (0 : F) r, ContMDiffAt 𝓘(ℝ, F) I ∞ (fun y ↦ κ₀ (t, y)) y :=
    fun t y hy ↦ ((hκs (t, y) ⟨mem_univ t, hy⟩).contMDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ t, hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  -- `ω₀` as a constant alternating form on `F`
  let ω₀a : F [⋀^Fin 2]→L[ℝ] ℝ := ω₀.constSmooth.val 0
  -- the forms `σ_t = (κ⁰ t)^* θ` on the ball
  let σ : ℝ → F → F [⋀^Fin 2]→L[ℝ] ℝ := fun t ↦
    (TauCeti.mpullback 𝓘(ℝ, F) I (fun y ↦ κ₀ (t, y)) θ.val : F → F [⋀^Fin 2]→L[ℝ] ℝ)
  have hσp : Periodic σ 1 := fun t ↦ by
    simp only [σ]
    rw [show (fun y ↦ κ₀ (t + 1, y)) = fun y ↦ κ₀ (t, y) from funext (hκp t)]
  have hσ : ContDiffOn ℝ ∞ (fun q : ℝ × F ↦ σ q.1 q.2) (univ ×ˢ ball 0 r) :=
    SmoothForm.contDiffOn_mpullback_prodMk θ (isOpen_univ.prod isOpen_ball)
      (contMDiffOn_prod_modelWithCornersSelf_iff.1 hκs)
  have hdσ : ∀ t, ∀ y ∈ ball (0 : F) r, extDeriv (σ t) y = 0 := fun t y hy ↦
    SmoothForm.IsClosed.extDeriv_mpullback_eq_zero hθ ((hκt t y hy).of_le (by simp))
  have hσ0 : ∀ t, σ t 0 = ω₀a := fun t ↦ by
    refine ContinuousAlternatingMap.ext_fin_two fun v w ↦ ?_
    refine Eq.trans ?_ (ω₀.constSmooth_val_apply_pair 0 v w).symm
    rw [← hΦθ t]
    refine (TauCeti.mpullback_apply_pair (I := 𝓘(ℝ, F)) (I' := I) (fun y ↦ κ₀ (t, y)) θ.val 0
      v w).trans ?_
    rw [hκd t, ← hκγ t]
    exact (SmoothBundleForm.eval₂_apply θ _ _ _).symm
  have hnd : (MultilinearMap.toBilinMap ω₀a.toMultilinearMap).Nondegenerate :=
    SmoothForm.bilinFormAt_def ω₀.constSmooth 0 ▸
      ω₀.isNondegenerate_constSmooth.nondegenerate_bilinFormAt 0
  obtain ⟨χ, hχs, hχp, hχ0, hχd, ρ, hρ, hχρ⟩ :=
    exists_periodic_diffeomorph_compContinuousLinearMap_fderiv_eq_of_extDeriv_eq_zero
      hr hσp hσ hdσ hσ0 hnd
  refine ⟨ρ, fun q ↦ κ₀ (q.1, χ q.1 q.2), hρ, ?_, fun t y ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t y₁ hy₁ y₂ hy₂ h ↦ (χ t).injective (hκinj t ((hχρ t).1 hy₁) ((hχρ t).1 hy₂) h),
    fun t ↦ ?_, fun t ↦ SmoothTwoForm.isSymplecticMapOn_iff_mpullback_apply.2 fun y hy ↦ ?_⟩
  · have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ).prod 𝓘(ℝ, F)) ∞
        (fun q : ℝ × F ↦ (q.1, χ q.1 q.2)) :=
      contMDiff_fst.prodMk (contMDiff_prod_modelWithCornersSelf_iff.2 hχs.contMDiff)
    exact hκs.comp h.contMDiffOn fun q hq ↦ ⟨mem_univ _, (hχρ q.1).1 hq.2⟩
  · simp only [hχp t, hκp]
  · simp only [hχ0, hκγ]
  · have hf : HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ κ₀ (t, y)) (χ t 0) (Φ t) := by
      rw [hχ0 t, ← hκd t]
      exact ((hκt t 0 (mem_ball_self hr)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hg := ((contMDiff_iff_contDiff.1 (χ t).contMDiff).differentiable (by simp) 0).hasFDerivAt
    rw [hχd t] at hg
    exact (hf.comp 0 hg.hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.comp_id _)
  · have hopen : IsOpen (χ t '' ball 0 ρ) := (χ t).toHomeomorph.isOpenMap _ isOpen_ball
    rw [← image_image (fun y ↦ κ₀ (t, y)) (χ t)]
    exact ((hκloc t).isLocalHomeomorphOn.mono (image_subset_iff.2 (hχρ t).1)).isOpen_image hopen
  · have hg : HasFDerivAt (χ t) (fderiv ℝ (χ t) y) y :=
      ((contMDiff_iff_contDiff.1 (χ t).contMDiff).differentiable (by simp) y).hasFDerivAt
    -- the pullback of `θ` along `κ t = κ⁰ t ∘ χ_t` at `y` is `ω₀a`
    refine ((TauCeti.mpullback_comp_apply_of_hasFDerivAt (u := fun y ↦ κ₀ (t, y)) hg
        ((hκt t _ ((hχρ t).1 hy)).mdifferentiableAt (by simp)) θ.val).trans
          ((hχρ t).2 y hy)).trans
      (ContinuousAlternatingMap.ext_fin_two fun v w ↦
        (ω₀.constSmooth_val_apply_pair 0 v w).trans ?_)
    -- `ω₀a` is the value of the constant form `ω₀` at `0`, so also at `y`
    exact (ω₀.constSmooth_val_apply_pair y v w).symm

end TauCeti.SmoothForm.IsClosed

end
