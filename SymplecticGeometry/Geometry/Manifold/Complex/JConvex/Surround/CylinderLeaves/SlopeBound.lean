/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue

/-!
# A bound on the slopes of the leaves over `R` away from the cylinder

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Let `ψ` be a family of
leaves that is `C¹` in `(u, r)` on `[u₀, u₂] × [rₐ, ∞)`, whose leaves are `i`-convex shapes on
`(δ, ∞)` for `u ≤ u₃'` and on `(rₐ, ∞)` for `u ∈ [u₀, u₂]`, and whose leaves are the standard
ones `√(64 r² + u)` from a radius `γ` on. Read as curves over the height `R`
(`leafOverR ψ δ rₐ u₃'`, `CylinderLeaves/OverR.lean`), the leaves `u ∈ [u₀, u₂]` then have
slopes bounded by one constant `M₀ ≥ 2` at all radii `r ≥ c`, for any `c > rₐ`. Over `r` this
is a positive lower bound on `∂ψ/∂r`: positive at each point, as the leaves are convex shapes,
and continuous on the compact part `[u₀, u₂] × [c, Γ]`, while beyond a large radius `Γ` the
standard leaves have slope `64 r / √(64 r² + u) ≥ 4`.

## Main results

* `SymplecticGeometry.deriv_leafOverR_of_contDiffAt`: the slope of the leaf `u` over `R` at
  `ψ u r` is `(∂ψ/∂r (u, r))⁻¹`, for every `u ∈ [u₀, u₂]` and `r > rₐ` where `ψ u` is `C¹`.
* `SymplecticGeometry.exists_deriv_leafOverR_le`: the bound `M₀ ≥ 2` on the slopes of the
  leaves over `R` at the heights `ψ u r`, `u ∈ [u₀, u₂]`, `r ≥ c`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₀ u₂ u₃' γ c : ℝ}

/-- **The slope of a single leaf over `R`.** Let `δ ≤ rₐ`, and let the leaves `ψ u` be
`i`-convex shapes at the points of `[u₀, u₃'] × (δ, ∞) ∪ [u₀, u₂] × (rₐ, ∞)`. If
`u ∈ [u₀, u₂]`, `r > rₐ` and `ψ u` is `C¹` at `r`, then the slope of
`leafOverR ψ δ rₐ u₃' u` at `ψ u r` is `(∂ψ/∂r (u, r))⁻¹`. Unlike `deriv_leafOverR`, this
asks for no smoothness in `u`, and holds at the ends `u₀` and `u₂` too. -/
theorem deriv_leafOverR_of_contDiffAt (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hu : u ∈ Icc u₀ u₂) (hr : rₐ < r) (hs : ContDiffAt ℝ 1 (ψ u) r) :
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) = (deriv (ψ u) r)⁻¹ := by
  have hpos : 0 < deriv (ψ u) r := (hconv (u, r) (Or.inr ⟨hu, hr⟩)).deriv_pos
  -- The leaf is injective above its corner `a`, which lies below `r`.
  have key : ∀ a, a < r → (∀ r', a < r' → IsConvexShapeAt (ψ u) r') →
      deriv (Function.invFunOn (ψ u) (Ioi a)) (ψ u r) = (deriv (ψ u) r)⁻¹ := fun a har h ↦
    deriv_of_local_left_inverse hs one_ne_zero hpos.ne' (by
      filter_upwards [Ioi_mem_nhds har] with r' hr'
      exact (StrictMonoOn.of_forall_deriv_pos (convex_Ioi a)
        fun y hy ↦ (h y hy).deriv_pos).injOn.leftInvOn_invFunOn hr')
  by_cases hu' : u ≤ u₃'
  · rw [leafOverR_of_le hu']
    exact key δ (hδ.trans_lt hr) fun r' hr' ↦ hconv (u, r') (Or.inl ⟨⟨hu.1, hu'⟩, hr'⟩)
  · rw [leafOverR_of_lt (not_le.1 hu')]
    exact key rₐ hr fun r' hr' ↦ hconv (u, r') (Or.inr ⟨hu, hr'⟩)

/-- Beyond the radius `max γ (|u₀| + |u₂| + 1)`, the standard leaves `√(64 r² + u)`,
`u ∈ [u₀, u₂]`, have slope at least `4`. -/
private theorem four_le_deriv_of_eq_sqrt
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) {u r : ℝ}
    (hu : u ∈ Icc u₀ u₂) (hr : max γ (|u₀| + |u₂| + 1) < r) : 4 ≤ deriv (ψ u) r := by
  have hγ : γ < r := (le_max_left _ _).trans_lt hr
  have hr1 : |u₀| + |u₂| + 1 < r := (le_max_right _ _).trans_lt hr
  have hr0 : 1 ≤ r := by linarith [abs_nonneg u₀, abs_nonneg u₂]
  have hrr : r ≤ r ^ 2 := by nlinarith
  have hu₀ : -|u₀| ≤ u := (neg_abs_le u₀).trans hu.1
  have hu₂ : u ≤ |u₂| := hu.2.trans (le_abs_self u₂)
  have hpos : 0 < 64 * r ^ 2 + u := by nlinarith [abs_nonneg u₂]
  have hev : ψ u =ᶠ[𝓝 r] fun r' ↦ √(64 * r' ^ 2 + u) := by
    filter_upwards [Ioi_mem_nhds hγ] with r' hr'
    exact hstd u hu r' hr'.out.le
  have hd : HasDerivAt (fun r' ↦ √(64 * r' ^ 2 + u))
      (64 * (2 * r) / (2 * √(64 * r ^ 2 + u))) r := by
    have := ((hasDerivAt_pow 2 r).const_mul 64).add_const u
    simpa using this.sqrt hpos.ne'
  rw [hev.deriv_eq, hd.deriv]
  have hsq : √(64 * r ^ 2 + u) ≤ 16 * r :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [abs_nonneg u₀]⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **A bound on the slopes of the leaves over `R`.** Let `δ ≤ rₐ < c`, and let `ψ` be `C¹` in
`(u, r)` on `[u₀, u₂] × [rₐ, ∞)`, with leaves `ψ u` that are `i`-convex shapes on `(δ, ∞)` for
`u ∈ [u₀, u₃']` and on `(rₐ, ∞)` for `u ∈ [u₀, u₂]`, and equal to the standard leaves
`√(64 r² + u)` from `γ` on. Then there is `M₀ ≥ 2` that bounds the slope of every leaf over `R`,
`leafOverR ψ δ rₐ u₃' u` for `u ∈ [u₀, u₂]`, at every height `ψ u r` with `r ≥ c`; these are
the heights `R` above the corner of the leaf where `leafOverR ψ δ rₐ u₃' u R ≥ c`, by
`leafOverR_apply_apply`. -/
theorem exists_deriv_leafOverR_le (hδ : δ ≤ rₐ) (hc : rₐ < c)
    (hψ : ContDiffOn ℝ 1 (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ici rₐ))
    (hconv : ∀ x ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (hstd : ∀ u ∈ Icc u₀ u₂, ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) :
    ∃ M₀, 2 ≤ M₀ ∧ ∀ u ∈ Icc u₀ u₂, ∀ r, c ≤ r →
      deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) ≤ M₀ := by
  set Γ := max γ (|u₀| + |u₂| + 1)
  -- A positive lower bound `m` on `∂ψ/∂r` on the compact part `[u₀, u₂] × [c, Γ]`.
  have hsub : Icc u₀ u₂ ×ˢ Icc c Γ ⊆ Icc u₀ u₂ ×ˢ Ioi rₐ :=
    prod_mono subset_rfl fun r hr ↦ hc.trans_le hr.1
  have hcont := ((hψ.mono (prod_mono subset_rfl Ioi_subset_Ici_self)
    ).continuousOn_deriv_uncurry_of_isOpen
      isOpen_Ioi le_rfl).mono hsub
  obtain ⟨m, hm, hmK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hcont
    fun x hx ↦ (hconv x (Or.inr (hsub hx))).deriv_pos
  -- With the bound `4` beyond `Γ`, `min m 4` bounds `∂ψ/∂r` from below at all radii `r ≥ c`.
  have hlow : ∀ u ∈ Icc u₀ u₂, ∀ r, c ≤ r → min m 4 ≤ deriv (ψ u) r := fun u hu r hr ↦ by
    rcases le_or_gt r Γ with h | h
    · exact (min_le_left _ _).trans (hmK (u, r) ⟨hu, hr, h⟩)
    · exact (min_le_right _ _).trans (four_le_deriv_of_eq_sqrt hstd hu h)
  have hm4 : 0 < min m 4 := lt_min hm (by norm_num)
  refine ⟨max 2 (min m 4)⁻¹, le_max_left _ _, fun u hu r hr ↦ ?_⟩
  have hs : ContDiffAt ℝ 1 (ψ u) r :=
    (hψ.uncurry_left u hu).contDiffAt (Ici_mem_nhds (hc.trans_le hr))
  rw [deriv_leafOverR_of_contDiffAt hδ hconv hu (hc.trans_le hr) hs]
  exact (inv_anti₀ hm4 (hlow u hu r hr)).trans (le_max_right _ _)

end SymplecticGeometry

end
