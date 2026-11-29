/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Arg
import SymplecticGeometry.Geometry.Manifold.ContMDiff.ExtendOverDisc
import SymplecticGeometry.Topology.Homotopy.Path

/-!
# Null-homotopic smooth loops bound smooth discs

A smooth `1`-periodic loop `γ : ℝ → B` in a Hausdorff boundaryless manifold modelled on a
finite-dimensional real space bounds a smooth disc (`SymplecticGeometry.BoundsSmoothDisc`) as soon
as it is null-homotopic.

The map `z ↦ γ (arg z / 2π)` is smooth away from the origin (`ContMDiff.contMDiffAt_comp_arg`),
and agrees with `γ` on the unit circle. Its loop on the unit circle being null-homotopic, the
smooth extension over the disc (`ContMDiffOn.exists_contMDiffOn_ball_eq_of_nullhomotopic`) gives
a map smooth on the disc of radius `2` that still agrees with `γ` on the unit circle.

## Main results

* `SymplecticGeometry.boundsSmoothDisc_of_nullhomotopic`: a smooth `1`-periodic loop whose map
  from the circle is null-homotopic bounds a smooth disc.
* `SymplecticGeometry.boundsSmoothDisc_of_homotopic_refl`: a smooth `1`-periodic loop whose based
  loop on `[0, 1]` is homotopic to the constant loop bounds a smooth disc.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Theorem 6.26
  (the relative Whitney approximation theorem, behind the smooth extension).
-/

public section

open Complex Function
open scoped Manifold ContDiff Real unitInterval

namespace SymplecticGeometry

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]

/-- A smooth `1`-periodic loop `γ` bounds a smooth disc if a null-homotopic map `c` from the circle
has `c (exp (2πit)) = γ t` for every `t`. -/
theorem boundsSmoothDisc_of_nullhomotopic {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hper : Periodic γ 1) (c : C(Circle, B)) (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (h : c.Nullhomotopic) : BoundsSmoothDisc IB γ := by
  have hπ : (2 * π) ≠ 0 := by positivity
  -- `γ` as a function of the angle `2πt` is `2π`-periodic.
  have hper' : Periodic (fun a ↦ γ (a / (2 * π))) (2 * π) := fun a ↦ by
    simpa only [add_div, div_self hπ] using hper (a / (2 * π))
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ∞ fun a ↦ γ (a / (2 * π)) :=
    hγ.comp (contDiff_id.div_const _).contMDiff
  have harg (t : ℝ) : γ (arg (Circle.exp (2 * π * t)) / (2 * π)) = γ t := by
    rw [Circle.coe_exp, arg_exp_mul_I, toIocMod]
    rw [hper'.sub_zsmul_eq, mul_div_cancel_left₀ _ hπ]
  set f : ℂ → B := fun z ↦ γ (arg z / (2 * π))
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ f (annulus ℂ 0 2) := fun z hz ↦
    (hγ'.contMDiffAt_comp_arg hper' (ne_zero_of_mem_annulus le_rfl hz)).contMDiffWithinAt
  have hcf (ζ : Circle) : c ζ = f ζ := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
    rw [show t = 2 * π * (t / (2 * π)) by field_simp, hc, ← harg]
  obtain ⟨g, hg, hgf⟩ := hf.exists_contMDiffOn_ball_eq_of_nullhomotopic (n := ⊤) le_rfl
    (a' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) c hcf h
  refine (boundsSmoothDisc_def γ).2
    ⟨g, hg.mono (Metric.closedBall_subset_ball (by norm_num)), fun t ↦ ?_⟩
  have hn : ‖(Circle.exp (2 * π * t) : ℂ)‖ = 1 := Circle.norm_coe _
  rw [hgf _ (by rw [hn]; norm_num) (by rw [hn]; norm_num), ← harg]

/-- A smooth `1`-periodic loop `γ` bounds a smooth disc if its based loop `p` on `[0, 1]`,
`p t = γ t`, is homotopic with fixed ends to the constant loop. -/
theorem boundsSmoothDisc_of_homotopic_refl {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hper : Periodic γ 1) (p : Path (γ 0) (γ 0)) (hp : ∀ t : I, p t = γ t)
    (h : p.Homotopic (Path.refl (γ 0))) : BoundsSmoothDisc IB γ := by
  refine boundsSmoothDisc_of_nullhomotopic hγ hper p.toCircle (fun t ↦ ?_)
    h.nullhomotopic_toCircle
  -- Both sides only depend on the fractional part `u` of `t`.
  set u : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have ht : t = (u : ℝ) + ⌊t⌋ * 1 := by simp [u]
  have hexp : Circle.exp (2 * π * t) = Circle.exp (2 * π * u) := by
    rw [ht, mul_add, mul_one, mul_comm (2 * π) (⌊t⌋ : ℝ), Circle.periodic_exp.int_mul]
  rw [hexp, Path.toCircle_exp, hp, ht, hper.int_mul]

end SymplecticGeometry

end
