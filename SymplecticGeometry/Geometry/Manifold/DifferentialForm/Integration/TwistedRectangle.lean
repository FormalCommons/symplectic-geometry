/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# The integral of a two-form over a rectangle whose top edge is a twisted copy of its bottom edge

Let `v : ℝ × ℝ → M` be a `C²` map whose top edge `s ↦ v (s, 1)` is the image of its bottom edge
`s ↦ v (s, 0)` under a map `ψ : M → M`, as for a map with `v (s, t + 1) = ψ (v (s, t))`. Suppose
that on a set `U` containing the image of the rectangle `[a, b] × [0, 1]`, a two-form `σ` is the
exterior derivative of a `C¹` one-form `α`, and `ψ^* α - α` is the differential of a `C¹`
function `f`. Then the integral of `σ` over `v` on the rectangle is

`∫_{v(b, ·)} α - ∫_{v(a, ·)} α - (f (v (b, 0)) - f (v (a, 0)))`

(`TauCeti.rectangleIntegral_eq_of_apply_one_eq`).

This is Stokes' formula `TauCeti.rectangleIntegral_mextDeriv` for `dα`, which agrees with `σ` on
the image of the rectangle, so that the two have the same integral there
(`TauCeti.rectangleIntegral_congr_form`: the integral over a map of a rectangle depends only on
the values of the form on the image of the closed rectangle). The top edge is the bottom edge
pushed forward by `ψ`, so the two horizontal edges together contribute the line integral of
`ψ^* α - α = df` along the bottom edge, which is the difference of the values of `f` at its ends
by the fundamental theorem of calculus `TauCeti.pathIntegral_mextDeriv_ofFunction`.

A pair `(α, f)` of this kind exists near a fixed point of a smooth map that preserves a closed
two-form near it (`TauCeti.exists_mextDeriv_eq_and_mextDeriv_ofFunction_eq_mpullback_sub` in
`SymplecticGeometry.Geometry.Manifold.DifferentialForm.FixedPointPrimitive`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Theorem 16.11 (Stokes' theorem) and Theorem 11.39 (the fundamental theorem
  for line integrals).
-/

public section

open Set
open scoped Manifold Interval

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a two-form over a map of a rectangle depends only on the values of the form
at the image of the closed rectangle. -/
theorem rectangleIntegral_congr_form {φ φ' : RoughForm I M F 2} {u : ℝ × ℝ → M} {a b : ℝ × ℝ}
    (h : ∀ x ∈ [[a.1, b.1]] ×ˢ [[a.2, b.2]], φ (u x) = φ' (u x)) :
    rectangleIntegral φ u a b = rectangleIntegral φ' u a b := by
  rw [rectangleIntegral_eq, rectangleIntegral_eq]
  exact intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun t ht ↦ by
    simp only [h (s, t) ⟨hs, ht⟩]

/-- **The integral of a two-form over a rectangle whose top edge is the image of its bottom edge
under a map `ψ`.** Let `v : ℝ × ℝ → M` be `C²` with `v (s, 1) = ψ (v (s, 0))` for `s` between `a`
and `b`, and let `U` contain the image under `v` of the rectangle `[[a, b]] × [0, 1]`. If
`dα = σ` and `df = ψ^* α - α` on `U`, for a `C¹` one-form `α` and a `C¹` function `f`, then the
integral of `σ` over `v` on the rectangle with corners `(a, 0)` and `(b, 1)` is the line integral
of `α` along the right edge, minus that along the left edge, minus `f (v (b, 0)) - f (v (a, 0))`.
-/
theorem rectangleIntegral_eq_of_apply_one_eq [CompleteSpace F] [IsManifold I 2 M]
    {σ : RoughForm I M F 2} {α : RoughForm I M F 1} (hα : IsSmoothForm I 1 α)
    {ψ : M → M} (hψ : MDifferentiable I I ψ) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    {U : Set M} (hdα : ∀ y ∈ U, mextDeriv α y = σ y)
    (hdf : ∀ y ∈ U, mextDeriv (RoughForm.ofFunction I f) y = (mpullback I I ψ α - α) y)
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v) {a b : ℝ}
    (hvψ : ∀ s ∈ [[a, b]], v (s, 1) = ψ (v (s, 0)))
    (hvU : ∀ s ∈ [[a, b]], ∀ t ∈ Icc (0 : ℝ) 1, v (s, t) ∈ U) :
    rectangleIntegral σ v (a, 0) (b, 1) =
      pathIntegral α (fun t ↦ v (b, t)) 0 1 - pathIntegral α (fun t ↦ v (a, t)) 0 1 -
        (f (v (b, 0)) - f (v (a, 0))) := by
  have hγ (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun s ↦ v (s, t) :=
    (hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const).contMDiff
  -- On the rectangle, `σ = dα`, so the integral is given by Stokes' formula.
  have hσ : rectangleIntegral σ v (a, 0) (b, 1) =
      rectangleIntegral (mextDeriv α) v (a, 0) (b, 1) := by
    refine rectangleIntegral_congr_form fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact (hdα _ (hvU x.1 hx.1 x.2 hx.2)).symm
  -- The top edge is the bottom edge pushed forward by `ψ`.
  have htop : pathIntegral α (fun s ↦ v (s, 1)) a b =
      pathIntegral (mpullback I I ψ α) (fun s ↦ v (s, 0)) a b := by
    rw [pathIntegral_mpullback α (fun _ _ ↦ hψ _)
      (fun s _ ↦ ((hγ 0) s).mdifferentiableAt one_ne_zero)]
    exact pathIntegral_congr_of_eqOn_uIoo fun s hs ↦ hvψ s (uIoo_subset_uIcc_self hs)
  -- The two horizontal edges together give the line integral of `ψ^* α - α = df`.
  have hhor : pathIntegral α (fun s ↦ v (s, 1)) a b - pathIntegral α (fun s ↦ v (s, 0)) a b =
      f (v (b, 0)) - f (v (a, 0)) := by
    have hint := (hα.of_le zero_le_one).intervalIntegrable_apply_curveVelocity (hγ 0) a b
    -- The integrand of `ψ^* α` along the bottom edge is that of `α` along its image under `ψ`,
    -- which is the top edge.
    have hint' : IntervalIntegrable (fun s ↦ mpullback I I ψ α (v (s, 0))
        fun _ ↦ Manifold.curveVelocity I (fun s ↦ v (s, 0)) s) MeasureTheory.volume a b := by
      have h := (hα.of_le zero_le_one).intervalIntegrable_apply_curveVelocity (hγ 1) a b
      rw [intervalIntegrable_apply_curveVelocity_congr_of_eqOn_uIoo
        (γ' := ψ ∘ fun s ↦ v (s, 0)) fun s hs ↦ hvψ s (uIoo_subset_uIcc_self hs)] at h
      convert h using 2 with s
      rw [mpullback_apply, Function.comp_apply, Manifold.curveVelocity_map (hψ _)
        (((hγ 0) s).mdifferentiableAt one_ne_zero)]
    rw [htop, ← pathIntegral_sub hint' hint, ← pathIntegral_mextDeriv_ofFunction hf (hγ 0) a b]
    exact pathIntegral_congr fun s hs ↦ (hdf _ (hvU s hs 0 ⟨le_rfl, zero_le_one⟩)).symm
  rw [hσ, rectangleIntegral_mextDeriv hα hv, hhor]

end TauCeti

end
