/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# A bound on the slopes of the leaves over `R` away from the cylinder

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Let `ψ` be a family of
leaves that is `C¹` in `(u, r)` on `[u₀, u₂] × (rₐ, ∞)`, whose leaves are `i`-convex shapes on
`(δ, ∞)` for `u ∈ [u₀, u₃']` and on `(rₐ, ∞)` for `u ∈ [u₀, u₂]`, and whose leaves are the
standard ones `√(64 r² + u)` from a radius `γ` on. Read as curves over the height `R`
(`leafOverR ψ δ rₐ u₃'`, `CylinderLeaves/OverR.lean`), the leaves `u ∈ [u₀, u₂]` then have
slopes bounded by one constant `M₀ ≥ 2` at all heights `R ≥ ψ u c`, for any `c > rₐ`: these are
the heights where the leaf over `R` reaches at least `c`. Over `r` this is a positive lower
bound on `∂ψ/∂r` at the radii `r ≥ c`: positive at each point, as the leaves are convex shapes,
and continuous on the compact part `[u₀, u₂] × [c, Γ]`, while beyond a large radius `Γ` the
standard leaves have slope at least `4` (`Real.sqrt_div_two_le_deriv_sqrt_mul_sq_add`). Each
height `R ≥ ψ u c` is `ψ u r` for some `r ≥ c`, by the intermediate value theorem, as `ψ u` is
continuous and tends to `∞`.

## Main results

* `SymplecticGeometry.exists_deriv_leafOverR_le`: the bound `M₀ ≥ 2` on the slopes of the
  leaves over `R`, `u ∈ [u₀, u₂]`, at the heights `R ≥ ψ u c`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₀ u₂ u₃' γ c : ℝ}

/-- Beyond the radius `max γ (|u₀| + |u₂| + 1)`, the standard leaves `√(64 r² + u)`,
`u ∈ [u₀, u₂]`, have slope at least `4`. -/
private theorem four_le_deriv_of_eq_sqrt
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) {u r : ℝ}
    (hu : u ∈ Icc u₀ u₂) (hr : max γ (|u₀| + |u₂| + 1) < r) : 4 ≤ deriv (ψ u) r := by
  have hγ : γ < r := (le_max_left _ _).trans_lt hr
  have hr1 : |u₀| + |u₂| + 1 < r := (le_max_right _ _).trans_lt hr
  have hu₀ : -|u₀| ≤ u := (neg_abs_le u₀).trans hu.1
  have hu₂ : u ≤ |u₂| := hu.2.trans (le_abs_self u₂)
  have hev : ψ u =ᶠ[𝓝 r] fun r' ↦ √(64 * r' ^ 2 + u) := by
    filter_upwards [Ioi_mem_nhds hγ] with r' hr'
    exact hstd u hu r' hr'.out.le
  rw [hev.deriv_eq]
  have h4 : √(64 : ℝ) / 2 = 4 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [← h4]
  exact Real.sqrt_div_two_le_deriv_sqrt_mul_sq_add (by norm_num) (by linarith [abs_nonneg u₀])
    (by nlinarith [abs_nonneg u₀, abs_nonneg u₂]) (by nlinarith [abs_nonneg u₀, abs_nonneg u₂])

/-- Every height `R ≥ ψ u c` is reached by the leaf `ψ u` at some radius `r ≥ c`. -/
private theorem exists_le_apply_eq (hc : rₐ < c)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ioi rₐ))
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) {u R : ℝ}
    (hu : u ∈ Icc u₀ u₂) (hR : ψ u c ≤ R) : ∃ r, c ≤ r ∧ ψ u r = R := by
  have hcont : ContinuousOn (ψ u) (Ici c) :=
    (hψ.uncurry_left u hu).continuousOn.mono fun r hr ↦ hc.trans_le hr
  have htend : Tendsto (ψ u) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ u
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)))).congr'
      ((eventually_ge_atTop γ).mono fun r hr ↦ (hstd u hu r hr).symm)
  exact intermediate_value_Ici hcont htend hR

/-- **A bound on the slopes of the leaves over `R`.** Let `δ ≤ rₐ < c`, and let `ψ` be `C¹` in
`(u, r)` on `[u₀, u₂] × (rₐ, ∞)`, with leaves `ψ u` that are `i`-convex shapes on `(δ, ∞)` for
`u ∈ [u₀, u₃']` and on `(rₐ, ∞)` for `u ∈ [u₀, u₂]`, and equal to the standard leaves
`√(64 r² + u)` from `γ` on. Then there is `M₀ ≥ 2` that bounds the slope of every leaf over `R`,
`leafOverR ψ δ rₐ u₃' u` for `u ∈ [u₀, u₂]`, at every height `R ≥ ψ u c`. These are the heights
where the leaf over `R` takes values at least `c`: it inverts `ψ u` above `rₐ`
(`leafOverR_apply_apply`), and `ψ u` increases there. -/
theorem exists_deriv_leafOverR_le (hδ : δ ≤ rₐ) (hc : rₐ < c)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ioi rₐ))
    (hconv : ∀ x ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) :
    ∃ M₀, 2 ≤ M₀ ∧ ∀ u ∈ Icc u₀ u₂, ∀ R, ψ u c ≤ R →
      deriv (leafOverR ψ δ rₐ u₃' u) R ≤ M₀ := by
  set Γ := max γ (|u₀| + |u₂| + 1)
  -- A positive lower bound `m` on `∂ψ/∂r` on the compact part `[u₀, u₂] × [c, Γ]`.
  have hsub : Icc u₀ u₂ ×ˢ Icc c Γ ⊆ Icc u₀ u₂ ×ˢ Ioi rₐ :=
    prod_mono subset_rfl fun r hr ↦ hc.trans_le hr.1
  have hcont := (hψ.continuousOn_deriv_uncurry_of_isOpen isOpen_Ioi le_rfl).mono hsub
  obtain ⟨m, hm, hmK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hcont
    fun x hx ↦ (hconv x (Or.inr (hsub hx))).deriv_pos
  -- With the bound `4` beyond `Γ`, `min m 4` bounds `∂ψ/∂r` from below at all radii `r ≥ c`.
  have hlow : ∀ u ∈ Icc u₀ u₂, ∀ r, c ≤ r → min m 4 ≤ deriv (ψ u) r := fun u hu r hr ↦ by
    rcases le_or_gt r Γ with h | h
    · exact (min_le_left _ _).trans (hmK (u, r) ⟨hu, hr, h⟩)
    · exact (min_le_right _ _).trans (four_le_deriv_of_eq_sqrt hstd hu h)
  have hm4 : 0 < min m 4 := lt_min hm (by norm_num)
  refine ⟨max 2 (min m 4)⁻¹, le_max_left _ _, fun u hu R hR ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := exists_le_apply_eq hc hψ hstd hu hR
  have hs : ContDiffAt ℝ 1 (ψ u) r :=
    (hψ.uncurry_left u hu).contDiffAt (Ioi_mem_nhds (hc.trans_le hr))
  obtain ⟨hc', hr'⟩ := forall_isConvexShapeAt_and_lt_of_mem_union hδ hconv
    (Or.inr ⟨hu, hc.trans_le hr⟩) (fun _ h ↦ h.2) fun _ h ↦ ⟨h.1.1, h.2⟩
  rw [deriv_leafOverR_of_contDiffAt hc' hr' hs]
  exact (inv_anti₀ hm4 (hlow u hu r hr)).trans (le_max_right _ _)

end SymplecticGeometry

end
