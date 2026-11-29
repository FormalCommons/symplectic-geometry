/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SurroundFamily
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Constants
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Relabel
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Widths

/-!
# The data of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), which the book does not
have. It puts the two choices of constants of `Surround/CylinderLeaves/` together: for `γ > 0` and
every small `δ > 0`, the family, its smoothing `ψ` and the constants that come with them
(`eventually_exists_smoothed_convexShapeFamily_surround`), followed by the widths, the radii
`R_q = 8 (r₀ + 2 δ)`, `C_L = 6 R_q`, `R_T = 5 R_q` and the profiles of one real variable
(`exists_cylinderLeafData`), the latter for the height `R_a u = ψ u (5 δ / 4)` of the bend.

The second step needs that height below `8 r₀` before `u₃`. Up to the end `u₃'` of the strip that
the smoothing keeps, `ψ u` is the glued leaf, which is standard from `r₀` on, so
`ψ u (5 δ / 4) < ψ u r₀ = √(64 r₀² + u) < 8 r₀` for `u₀ ≤ u ≤ u₃'`. Below `u₀` the family says
nothing, so the second step is applied to the height clamped at `u₀`, and its conclusion on the
bend radius is kept on `[u₀, u_T]`.

## Main results

* `SymplecticGeometry.eventually_exists_cylinderLeafData`: the data of the cylinder leaves, with
  their inequalities.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-- **The data of the cylinder leaves.** For `γ > 0` and every small `δ > 0`, write
`u₀ = -64 δ²`. There are the family `χ`, its constants `r₀`, `ℓ₃`, `u₃ < u₃' < v`, `u_B`, `u₁`,
`ε`, `u₄`, `u₂`, its smoothing `ψ` and the slope bound `M₀`, with every clause of
`eventually_exists_smoothed_convexShapeFamily_surround`; the height of the bend
`ψ u (5 δ / 4)` is less than `8 r₀` for `u ∈ [u₀, u₃']`; and, for `R_q = 8 (r₀ + 2 δ)`,
`C_L = 6 R_q` and `R_T = 5 R_q`, there are `η`, the widths `w`, `w_Q`, `w_R`, the leaves `u_V`,
`u_T`, the profiles `Q`, `P` (with its end `a`), `S`, `R₀`, the radius `c` and the shift `V` of
`exists_cylinderLeafData`, where the bend radius
`smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` is `R₀ u` for `u ∈ [u₀, u_T]`. -/
theorem eventually_exists_cylinderLeafData {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ χ : ℝ → ℝ → ℝ,
      -- The family `χ` and its clauses.
      (∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2)
        (Icc (-8 * δ) 1 ×ˢ Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, StrictMonoOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) ∧
      (∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ / 8 ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r) ∧
      1 < χ 1 δ ∧ χ 1 δ < 1 + γ / 8 ∧
      ∃ r₀ ∈ Ioo δ (γ / 8), 3 * δ ≤ r₀ ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ 100 * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r) ∧
      ∃ ℓ₃ ∈ Ioo (-8 * δ) 0,
      (∃ U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ), ContDiffOn ℝ ∞ (Function.uncurry χ) U) ∧
      (∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) ∧
      -- The leaves `u₃ < u₃' < v` and the standard low leaves.
      ∃ u₃ u₃' v : ℝ, -64 * δ ^ 2 < u₃ ∧ u₃ < u₃' ∧ u₃' < -ℓ₃ ^ 2 ∧ u₃' < v ∧ v < 0 ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u)) ∧
      -- The leaves `u_B` and `u₁`.
      ∃ uB ∈ Ioo u₃ 1, gluedLeafFamily χ uB (5 * δ / 4) = 100 * (r₀ + δ) ∧
      (∀ u ∈ Ico u₃ uB, gluedLeafFamily χ u (5 * δ / 4) < 100 * (r₀ + δ)) ∧
      ∃ u₁ ∈ Ioo uB 1,
      -- The smoothing.
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ min (1 / 100) δ ∧
      ∃ u₄ u₂ : ℝ, 1 < u₄ ∧ u₄ < u₂ ∧ u₂ < 1 + γ ∧ u₂ ≤ 1 + δ ^ 2 / 64 ∧
      ∃ ψ : ℝ → ℝ → ℝ,
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1) ∧
      (∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂)) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2) ∧
      (∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) ∧
      (∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) ∧
      (∀ᶠ r₃ in 𝓝[<] γ, ∀ u r, r₃ ≤ r → ψ u r = gluedLeafFamily χ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc (5 * δ / 4) γ,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc (5 * δ / 4) γ, ∀ μ : ℝ,
        (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
          μ - ε ≤ deriv (ψ u) r) ∧
      -- The heights at `rₐ`.
      (∀ u, uB - ε < u → 100 * (r₀ + δ) - 2 * δ ≤ ψ u (5 * δ / 4)) ∧
      (∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4)) ∧
      -- The slopes over `R`.
      ∃ M₀, 2 ≤ M₀ ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, ψ u (3 * δ) ≤ R →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ M₀) ∧
      (∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, ψ u (5 * δ / 4) < R → R ≤ ψ u (3 * δ) →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ 15 / 14) ∧
      (∀ u ∈ Ioc (-64 * δ ^ 2) (uB - ε), ∀ R, ψ u (5 * δ / 4) < R →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R < 1.55) ∧
      -- The height of the bend below `u₃'`.
      (∀ u ∈ Icc (-64 * δ ^ 2) u₃', ψ u (5 * δ / 4) < 8 * r₀) ∧
      -- The radii, widths and profiles.
      ∃ R_q C_L R_T : ℝ, R_q = 8 * (r₀ + 2 * δ) ∧ C_L = 6 * R_q ∧ R_T = 5 * R_q ∧
      ∃ η w w_Q w_R u_V u_T : ℝ, ∃ Q P S R₀ c V : ℝ → ℝ, ∃ a : ℝ,
      (0 < η ∧ η ≤ 32 * δ ^ 2 ∧ -64 * δ ^ 2 + η < u₃) ∧
      (0 < w ∧ w ≤ δ / 16 ∧ w ≤ √(-u₃') / 16) ∧
      (0 < w_Q ∧ w_Q ≤ w / 1000 ∧ w_Q ≤ δ / 1000) ∧ (0 < w_R ∧ w_R ≤ δ / 100) ∧
      (-64 * δ ^ 2 + η < u_V ∧ u_V < u_T ∧ u_T < u₃) ∧
      -- The profile `Q`.
      (ContDiff ℝ ∞ Q ∧ EqOn Q (fun _ ↦ 0) (Iic R_q) ∧ Monotone (deriv Q) ∧
        EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q) ∧
        EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)) ∧
        EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)) ∧
        (∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q)) ∧
        (∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q)) ∧
        (∀ x, (x - 3 * R_q) / 2 ≤ Q x) ∧ ∀ x, 0 ≤ Q x) ∧
      -- The bend profile `P`.
      (ContDiff ℝ ∞ P ∧ EqOn P 0 (Iic 0) ∧ Monotone P ∧
        (∀ x, 0 ≤ P x) ∧ Monotone (deriv P) ∧ EqOn (deriv P) 0 (Iic 0) ∧
        EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a) ∧ 0 < a ∧ a ≤ δ ∧
        3 * δ / 5 ≤ P a ∧ P a ≤ 7 * δ / 8 ∧
        (∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x))) ∧
        7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8) ∧
      -- The slope step `S`.
      (ContDiff ℝ ∞ S ∧ EqOn S (fun _ ↦ 0) (Iic 0) ∧ Monotone (deriv S) ∧
        EqOn (deriv S) (fun _ ↦ 0) (Iic 0) ∧ EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)) ∧
        (∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) ∧ Monotone S ∧ ∀ x, 0 ≤ S x) ∧
      -- The bend radius `R₀`.
      (ContDiff ℝ ∞ R₀ ∧ Monotone R₀ ∧ EqOn R₀ (fun _ ↦ R_q) (Iic u_V) ∧
        EqOn R₀ (fun _ ↦ R_T) (Ici u_T) ∧ (∀ u, R₀ u ∈ Icc R_q R_T) ∧
        EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
          (Icc (-64 * δ ^ 2) u_T)) ∧
      -- The radius `c`.
      (ContDiff ℝ ∞ c ∧ (∀ u, deriv c u < 0) ∧
        (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η / 3), √((3 * R_q) ^ 2 - u) / 8 + w ≤ c u) ∧
        (∀ u ∈ Icc (-64 * δ ^ 2 + η / 2) (-64 * δ ^ 2 + η), c u ≤ √(-u) / 8 - w) ∧
        (∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) ∧ ∀ u ≤ u₂, w_Q ≤ c u) ∧
      -- The shift `V`.
      (ContDiff ℝ ∞ V ∧ Antitone V ∧ (∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160)) ∧
        (∀ u ≤ -64 * δ ^ 2 + η, V u = 2 * w_Q + δ / 160) ∧ (∀ u, u_V ≤ u → V u = 0) ∧
        ∀ u, |deriv V u| ≤ -deriv c u / 2)
 := by
  filter_upwards [eventually_exists_smoothed_convexShapeFamily_surround hγ, self_mem_nhdsWithin]
    with δ hδχ hδ
  replace hδ : 0 < δ := hδ
  obtain ⟨χ, hχ₁, hχ₂, hχ₃, hmono, hχ₅, hχ₆, hχ₇, hχ₈, hχ₉, hχ₁₀, hχ₁₁, hχ₁₂,
    r₀, hr₀, hr₀δ, hslope, ℓ₃, hℓ₃, hU, hpos, u₃, u₃', v, hu₃₀, hu₃₃', hu₃'ℓ, hu₃'v, hv, hvstd,
    uB, huB, hBeq, hBlt, u₁, hu₁, ε, hε, hεm, u₄, u₂, hu₄, hu₄₂, hu₂γ, hu₂δ,
    ψ, hψ₁, hψ₂, hψ₃, hψ₄, hψ₅, hψ₆, hkeep, hψ₈, hψ₉, hψ₁₀, hht₁, hht₂,
    M₀, hM₀, hM₁, hM₂, hM₃⟩ := hδχ
  -- The height of the bend is below `8 r₀` on the kept strip.
  have hRa : ∀ u ∈ Icc (-64 * δ ^ 2) u₃', ψ u (5 * δ / 4) < 8 * r₀ := fun u hu ↦ by
    have hv1 : u ≤ 1 := by linarith [hu.2]
    have hℓ := signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu.1, hv1⟩
    have hlt : ψ u (5 * δ / 4) < ψ u r₀ := by
      rw [hkeep u hu.2, gluedLeafFamily_of_le_one hv1]
      exact hmono _ hℓ (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) (by linarith)
    have hr₀0 : 0 ≤ r₀ := by linarith [hr₀.1]
    rw [hkeep u hu.2, hvstd u ⟨hu.1, by linarith [hu.2]⟩ r₀ le_rfl] at hlt
    have : √(64 * r₀ ^ 2 + u) < 8 * r₀ := by
      rw [Real.sqrt_lt' (by nlinarith [hr₀.1])]
      nlinarith [hu.2]
    rw [hkeep u hu.2]
    linarith
  -- The second step, for the height clamped at `u₀`.
  obtain ⟨η, w, w_Q, w_R, u_V, u_T, Q, P, S, R₀, c, V, a, hη, hw, hw_Q, hw_R, hu, hQ, hP, hS,
      ⟨hR₀, hR₀m, hR₀V, hR₀T, hR₀I, hR₀max⟩, hc, hV⟩ :=
    exists_cylinderLeafData (u₀ := -64 * δ ^ 2) (u₃ := u₃) (u₃' := u₃') (u₂ := u₂) (M₀ := M₀)
      (R_a := fun u ↦ ψ (max u (-64 * δ ^ 2)) (5 * δ / 4)) hδ (by linarith [hr₀.1]) (by ring)
      hu₃₀ (by linarith) (by linarith) rfl rfl rfl fun u hu ↦
        hRa _ ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
  refine ⟨χ, hχ₁, hχ₂, hχ₃, hmono, hχ₅, hχ₆, hχ₇, hχ₈, hχ₉, hχ₁₀, hχ₁₁, hχ₁₂,
    r₀, hr₀, hr₀δ, hslope, ℓ₃, hℓ₃, hU, hpos, u₃, u₃', v, hu₃₀, hu₃₃', hu₃'ℓ, hu₃'v, hv, hvstd,
    uB, huB, hBeq, hBlt, u₁, hu₁, ε, hε, hεm, u₄, u₂, hu₄, hu₄₂, hu₂γ, hu₂δ,
    ψ, hψ₁, hψ₂, hψ₃, hψ₄, hψ₅, hψ₆, hkeep, hψ₈, hψ₉, hψ₁₀, hht₁, hht₂,
    M₀, hM₀, hM₁, hM₂, hM₃, hRa, _, _, _, rfl, rfl, rfl,
    η, w, w_Q, w_R, u_V, u_T, Q, P, S, R₀, c, V, a, hη, hw, hw_Q, hw_R, hu, hQ, hP, hS,
    ⟨hR₀, hR₀m, hR₀V, hR₀T, hR₀I, fun u hu' ↦ ?_⟩, hc, hV⟩
  simpa only [max_eq_left hu'.1] using hR₀max (mem_Iic.2 hu'.2)

end SymplecticGeometry

end
