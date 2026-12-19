/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Neighborhood
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
/-!
# A smooth family of curves with prescribed initial velocities

On a σ-compact Hausdorff boundaryless smooth manifold `M` modelled on a finite-dimensional real
space, there is a smooth map `F : ℝ × TM → M` such that for every tangent vector `v`, the curve
`t ↦ F (t, v)` starts at the base point of `v` with velocity `v`
(`exists_contMDiff_tangentBundle_curves`). Applied to a smooth section along a map, such an `F`
gives a smooth one-parameter family of maps whose variation is that section.

The map is built from the Riemannian exponential map of Tau Ceti. Choose a smooth Riemannian
metric (`TauCeti.nonempty_contMDiffRiemannianMetric`). The exponential map is smooth on an open
subset of `TM` containing every zero vector (`TauCeti.Manifold.isOpen_setOfPred_mem_expDomain`,
`TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle`). Since that subset need not
be all of `TM`, Tau Ceti's `IsOpen.exists_contMDiffMap_norm_le_subset_bundle` gives a smooth
radius `r > 0` on `M` such that the closed fibre discs of radius `r` lie in it. With
`ρ v = ‖v‖ ^ 2 / r ^ 2`, smooth by `TauCeti.contMDiff_norm_sq_bundle`, the vector `s • v` lies in
it whenever `s ^ 2 * ρ v ≤ 1`. Then
`F (t, v) = exp (t / (1 + t ^ 2 * ρ v) • v)` works: the factor `φ = t / (1 + t ^ 2 * ρ v)`
satisfies `φ ^ 2 * ρ v ≤ 1`, vanishes at `t = 0` and has derivative `1` there, and the radial
curve `s ↦ exp (s • v)` leaves the base point with velocity `v`
(`TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero`).

## Main results

* `exists_contMDiff_tangentBundle_curves`: a smooth map `F : ℝ × TM → M` with `F (0, v)` the
  base point of `v` and `t ↦ F (t, v)` of velocity `v` at `t = 0`.
-/

public section

open Bundle Set Filter TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **A smooth family of curves with prescribed initial velocities.** On a σ-compact Hausdorff
boundaryless smooth manifold modelled on a finite-dimensional real space, there is a smooth map
`F : ℝ × TM → M` such that, for each tangent vector `v`, the curve `t ↦ F (t, v)` passes through
the base point of `v` at `t = 0` with velocity `v`. -/
theorem exists_contMDiff_tangentBundle_curves :
    ∃ F : ℝ × TangentBundle I M → M, ContMDiff (𝓘(ℝ).prod I.tangent) I ∞ F ∧
      (∀ v : TangentBundle I M, F (0, v) = v.proj) ∧
      ∀ v : TangentBundle I M, mfderiv 𝓘(ℝ) I (fun t ↦ F (t, v)) 0 (1 : ℝ) = v.snd := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- a smooth radius `r > 0` on `M` with the closed fibre discs of radius `r` in the domain of
  -- `exp`; then `ρ v = ‖v‖ ^ 2 / r ^ 2` puts `s • v` in that domain when `s ^ 2 * ρ v ≤ 1`
  obtain ⟨r, hr, -, hdisc⟩ := IsOpen.exists_contMDiffMap_norm_le_subset_bundle (I := I) (n := ⊤)
    (isOpen_setOfPred_mem_expDomain (I := I) (M := M)) (zero_mem_expDomain (I := I))
    continuous_const fun _ ↦ one_pos
  let ρ : TangentBundle I M → ℝ := fun v ↦ ‖v.snd‖ ^ 2 / r v.proj ^ 2
  have hρ0 : ∀ v, 0 ≤ ρ v := fun v ↦ by positivity
  have hρ : ∀ v : TangentBundle I M, ∀ s : ℝ, s ^ 2 * ρ v ≤ 1 →
      s • v.snd ∈ expDomain I M v.proj := fun v s hs ↦ by
    have hrv := hr v.proj
    have hsv : ‖s • v.snd‖ ≤ r v.proj := by
      refine (sq_le_sq₀ (norm_nonneg _) hrv.le).1 ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rwa [mul_div_assoc', div_le_one (by positivity)] at hs
    simpa only [mem_ofPred_eq] using hdisc v.proj _ hsv
  have hρs : ContMDiff I.tangent 𝓘(ℝ) ∞ ρ :=
    (TauCeti.contMDiff_norm_sq_bundle I ∞ E (fun x : M ↦ TangentSpace I x)).div₀
      ((r.contMDiff.comp (contMDiff_proj (TangentSpace I))).pow 2)
      fun v ↦ (pow_pos (hr v.proj) 2).ne'
  -- the rescaling factor `φ (t, v) = t / (1 + t ^ 2 * ρ v)`, with `φ (t, v) ^ 2 * ρ v ≤ 1`
  let φ : ℝ × TangentBundle I M → ℝ := fun p ↦ p.1 / (1 + p.1 ^ 2 * ρ p.2)
  have hden : ∀ p : ℝ × TangentBundle I M, 0 < 1 + p.1 ^ 2 * ρ p.2 := fun p ↦
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (hρ0 p.2))
  have hφρ : ∀ p : ℝ × TangentBundle I M, φ p ^ 2 * ρ p.2 ≤ 1 := fun p ↦ by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (pow_pos (hden p) 2)]
    nlinarith [sq_nonneg (1 - p.1 ^ 2 * ρ p.2), mul_nonneg (sq_nonneg p.1) (hρ0 p.2)]
  have hφ : ContMDiff (𝓘(ℝ).prod I.tangent) 𝓘(ℝ) ∞ φ := by
    have h1 : ContMDiff (𝓘(ℝ).prod I.tangent) 𝓘(ℝ) ∞ (fun p : ℝ × TangentBundle I M ↦ p.1) :=
      contMDiff_fst
    exact h1.div₀ (contMDiff_const.add ((h1.pow 2).mul (hρs.comp contMDiff_snd)))
      fun p ↦ (hden p).ne'
  -- the family `F (t, v) = exp (φ (t, v) • v)`
  let G : ℝ × TangentBundle I M → TangentBundle I M := fun p ↦ ⟨p.2.proj, φ p • p.2.snd⟩
  refine ⟨fun p ↦ riemannianExp I M (G p).proj (G p).snd,
    contMDiffOn_riemannianExp_tangentBundle.comp_contMDiff
      (ContMDiff.smul_totalSpace hφ contMDiff_snd) (fun p ↦ hρ p.2 _ (hφρ p)),
    fun v ↦ by simp [G, φ], fun v ↦ ?_⟩
  -- the velocity at `t = 0`: the radial curve `s ↦ exp (s • v)` reparametrized by `φ (·, v)`
  have hψ : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2 * ρ v)) 1 0 := by
    convert (hasDerivAt_id' (0 : ℝ)).div
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (ρ v)).const_add 1) (by simp) using 1
    norm_num
  have hψ0 : (fun t : ℝ ↦ t / (1 + t ^ 2 * ρ v)) 0 = 0 := by simp
  have hc : MDifferentiableAt 𝓘(ℝ) I (fun s : ℝ ↦ riemannianExp I M v.proj (s • v.snd))
      ((fun t : ℝ ↦ t / (1 + t ^ 2 * ρ v)) 0) := by
    rw [hψ0]
    exact (contMDiffAt_riemannianExp_smul_zero v.proj v.snd).mdifferentiableAt (by simp)
  -- the velocity of the radial curve at `φ (0, v) = 0`, stated for any point equal to `0`
  have hrad : ∀ a : ℝ, a = 0 →
      curveVelocity I (fun s : ℝ ↦ riemannianExp I M v.proj (s • v.snd)) a = v.snd := by
    rintro a rfl
    exact curveVelocity_riemannianExp_smul_zero _ _
  rw [← curveVelocity_apply]
  exact (curveVelocity_comp hψ hc).trans ((one_smul ℝ _).trans (hrad _ hψ0))

end SymplecticGeometry

end
