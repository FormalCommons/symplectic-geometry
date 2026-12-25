/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousLinearMapAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# A periodic family of charts along a loop with a prescribed first-order jet

Let `M` be a σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space `E`, let `γ : ℝ → M` be `1`-periodic and let `Φ t : F →L[ℝ] E` be `1`-periodic linear
isomorphisms onto the tangent spaces `T_{γ t} M`, such that each vector `Φ t v` moves smoothly in
the tangent bundle. Then there are a radius `ρ > 0` and a map `κ : ℝ × F → M`, smooth on
`ℝ × B(0, ρ)` and `1`-periodic in `t`, such that each `κ t = κ (t, ·)` sends `0` to `γ t`, has
derivative `Φ t` there, and is an injective local diffeomorphism with open image on `B(0, ρ)`
(`exists_loopChart`). The loop need not be embedded.

The map is `κ (t, y) = exp_{γ t} (Φ t y)`, for the exponential map of a smooth Riemannian metric
(`TauCeti.nonempty_contMDiffRiemannianMetric`), whose metric is set up as in
`exists_contMDiff_tangentBundle_curves`. Its smoothness in `(t, y)` comes from that of `exp` on the
tangent bundle (`TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`) and the joint
smoothness of `(t, y) ↦ Φ t y` in the tangent bundle
(`Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff`). Since `γ` is periodic, the compact set
`γ '' [0, 1]` is all of its image, so one radius `r > 0` makes the ball `B(0, r)` of every
`T_{γ t} M` a normal domain
(`IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`), on which `exp` is
injective and a local diffeomorphism. By compactness of `[0, 1] × {0}` and periodicity, some
`ρ > 0` gives `‖Φ t y‖ < r` for all `t` and `‖y‖ < ρ`. The derivative of `exp_p` at `0` is the
identity (`TauCeti.Manifold.hasMFDerivAt_riemannianExp_zero`), so that of `κ t` at `0` is `Φ t`.

## Main results

* `exists_loopChart`: a smooth `1`-periodic family of charts `κ t` along a loop `γ` with
  `κ t 0 = γ t` and derivative `Φ t` at `0`, each an injective local diffeomorphism with open
  image on a common ball.

## References

* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018),
  Ch. 6 (uniformly normal neighbourhoods).
-/

public section

open Bundle Set Filter Metric TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A periodic family of charts along a loop with a prescribed first-order jet.** On a
σ-compact Hausdorff boundaryless smooth manifold `M` modelled on a finite-dimensional real space
`E`, let `γ : ℝ → M` be `1`-periodic and let `Φ t : F →L[ℝ] E` be `1`-periodic and bijective, each
`t ↦ Φ t v`, read in `T_{γ t} M`, smooth in the tangent bundle (so `γ` is smooth). Then there are
`ρ > 0` and `κ : ℝ × F → M`, smooth on `univ ×ˢ ball 0 ρ`, with `κ (t + 1, y) = κ (t, y)`,
`κ (t, 0) = γ t` and the derivative of `κ (t, ·)` at `0` equal to `Φ t`, such that each
`κ (t, ·)` is injective on `ball 0 ρ`, has an open image, and is a local diffeomorphism there. -/
theorem exists_loopChart {γ : ℝ → M} {Φ : ℝ → F →L[ℝ] E}
    (hγ : Function.Periodic γ 1) (hΦ : Function.Periodic Φ 1)
    (hΦs : ∀ v, ContMDiff 𝓘(ℝ) I.tangent ∞
      (fun t ↦ (TotalSpace.mk' E (γ t) (Φ t v) : TangentBundle I M)))
    (hΦb : ∀ t, Function.Bijective (Φ t)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ × F → M,
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) I ∞ κ (univ ×ˢ ball 0 ρ) ∧
      (∀ t y, κ (t + 1, y) = κ (t, y)) ∧ (∀ t, κ (t, 0) = γ t) ∧
      (∀ t, mfderiv 𝓘(ℝ, F) I (fun y ↦ κ (t, y)) 0 = Φ t) ∧
      (∀ t, InjOn (fun y ↦ κ (t, y)) (ball 0 ρ)) ∧
      (∀ t, IsOpen ((fun y ↦ κ (t, y)) '' ball 0 ρ)) ∧
      ∀ t, IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞ (fun y ↦ κ (t, y)) (ball 0 ρ) := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- the jointly smooth map `Z (t, y) = ⟨γ t, Φ t y⟩` into the tangent bundle
  let Z : ℝ × F → TangentBundle I M := fun p ↦ TotalSpace.mk' E (γ p.1) (Φ p.1 p.2)
  have hZ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E)) ∞ Z :=
    Bundle.contMDiff_totalSpace_mk_apply_of_contMDiff (IB := I) (IN := 𝓘(ℝ)) (F := E)
      (V := TangentSpace I) (f := γ) (L := fun t ↦ (Φ t : F →L[ℝ] TangentSpace I (γ t))) hΦs
  have hγc : Continuous γ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp (hΦs 0).continuous
  have hmk : ∀ b b' : M, b = b' → ∀ v : E,
      (TotalSpace.mk' E b v : TangentBundle I M) = TotalSpace.mk' E b' v := by
    rintro b _ rfl v; rfl
  have hZper : ∀ (n : ℤ) t y, Z (t - n • (1 : ℝ), y) = Z (t, y) := fun n t y ↦ by
    simp only [Z, hΦ.sub_zsmul_eq n]
    exact hmk _ _ (hγ.sub_zsmul_eq n) _
  -- a uniform normal radius `r` along the compact set `γ '' [0, 1]`
  obtain ⟨r, hr, U, -, hKU, hnorm⟩ := (isCompact_Icc.image hγc :
    IsCompact (γ '' Icc (0 : ℝ) 1)).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball
      (I := I) (M := M)
  have hnormal : ∀ t, IsNormalDomain I M (γ t) (ball 0 r) := fun t ↦ by
    have ht : toIcoMod zero_lt_one 0 t ∈ Ico 0 1 := by
      simpa using toIcoMod_mem_Ico zero_lt_one 0 t
    have h := hnorm _ (hKU ⟨_, Ico_subset_Icc_self ht, rfl⟩)
    rwa [toIcoMod, hγ.sub_zsmul_eq] at h
  -- a radius `δ` with `Φ t y` in the ball of radius `r` for `‖y‖ < δ`, by compactness of a period
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.prod isCompact_singleton :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ {(0 : F)})).exists_thickening_subset_open
    (isOpen_lt ((TauCeti.continuous_norm_bundle E (TangentSpace I)).comp hZ.continuous)
      continuous_const : IsOpen {p : ℝ × F | ‖(Z p).snd‖ < r})
    (by
      rintro ⟨t, y⟩ ⟨-, rfl⟩
      rw [mem_ofPred_eq]
      have h0 : (Z (t, 0)).snd = 0 := map_zero (Φ t)
      rw [h0, norm_zero]
      exact hr)
  have hball : ∀ t y, y ∈ ball (0 : F) δ →
      ‖(Z (t, y)).snd‖ < r := by
    intro t y hy
    have ht : toIcoMod zero_lt_one 0 t ∈ Ico 0 1 := by
      simpa using toIcoMod_mem_Ico zero_lt_one 0 t
    have hmem : (toIcoMod zero_lt_one 0 t, y) ∈ thickening δ (Icc (0 : ℝ) 1 ×ˢ {(0 : F)}) :=
      mem_thickening_iff.2 ⟨(toIcoMod zero_lt_one 0 t, 0),
        ⟨Ico_subset_Icc_self ht, rfl⟩, by simpa [Prod.dist_eq] using hy⟩
    have h := hthick hmem
    rw [mem_ofPred_eq, toIcoMod, hZper] at h
    exact h
  -- `Φ t` as a linear isomorphism onto the tangent space at `γ t`
  let e : ∀ t, F ≃L[ℝ] TangentSpace I (γ t) := fun t ↦
    (LinearEquiv.ofBijective (Φ t : F →ₗ[ℝ] E) (hΦb t)).toContinuousLinearEquiv
  have hloc : ∀ t, IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞
      (fun y ↦ riemannianExp I M (γ t) (Φ t y)) (ball 0 δ) := fun t y ↦
    (Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff (e t).toDiffeomorph le_rfl).2
      ((hnormal t).isLocalDiffeomorphOn ⟨e t y, mem_ball_zero_iff.2 (hball t y y.property)⟩)
  have hderiv : ∀ t, HasMFDerivAt 𝓘(ℝ, F) I (fun y ↦ riemannianExp I M (γ t) (Φ t y)) 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace I (γ t))).toContinuousLinearMap.comp
        (e t : F →L[ℝ] TangentSpace I (γ t))) := fun t ↦ by
    have hg : HasMFDerivAt 𝓘(ℝ, TangentSpace I (γ t)) I (riemannianExp I M (γ t)) (e t 0)
        (NormedSpace.fromTangentSpace (0 : TangentSpace I (γ t))).toContinuousLinearMap := by
      rw [map_zero]
      exact hasMFDerivAt_riemannianExp_zero _
    exact hg.comp 0 (e t : F →L[ℝ] TangentSpace I (γ t)).hasMFDerivAt
  refine ⟨δ, hδ, fun p ↦ riemannianExp I M (γ p.1) (Φ p.1 p.2),
    (contMDiffOn_riemannianExp_tangentBundle).comp hZ.contMDiffOn
      fun p hp ↦ (hnormal p.1).subset_expDomain (mem_ball_zero_iff.2 (hball p.1 p.2 hp.2)),
    fun t y ↦ ?_, fun t ↦ (congrArg (riemannianExp I M (γ t)) (map_zero (Φ t))).trans
      (riemannianExp_zero _), fun t ↦ ?_, fun t y₁ hy₁ y₂ hy₂ h ↦
      (hΦb t).1 ((hnormal t).injOn (mem_ball_zero_iff.2 (hball t y₁ hy₁))
        (mem_ball_zero_iff.2 (hball t y₂ hy₂)) h), ?_⟩
  · have h1 : Z (t + 1, y) = Z (t, y) := by simpa using hZper (-1) t y
    exact congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) h1
  · refine (hderiv t).mfderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    -- `ContinuousLinearMap.comp_apply` does not fire: the composite lands in a tangent space
    exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : TangentSpace I (γ t)) (e t v)).trans
      (LinearEquiv.ofBijective_apply (hf := hΦb t) _ v)
  · exact ⟨fun t ↦ (hloc t).isLocalHomeomorphOn.isOpen_image isOpen_ball, hloc⟩

end SymplecticGeometry

end
