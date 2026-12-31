/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Smoothness of the pregluing on the whole neck

Tau Ceti's `TauCeti.Floer.preglue x u v R` glues a map `u`, defined for `s > a₁`, and a map `v`,
defined for `s < a₂`, around a loop `x`, with gluing parameter `R`; Tau Ceti's
`TauCeti.Floer.contDiffAt_preglue` gives its smoothness at one point. Here this is assembled into
smoothness on the whole neck `a₁ - R < s < a₂ + R`, for every `R`: at a point `(s, t)` of the
neck, `u` is evaluated at `(s + R, t)` with `a₁ < s + R` and `v` at `(s - R, t)` with
`s - R < a₂`.

## Main results

* `TauCeti.Floer.contDiffOn_preglue`: if `x` is `C^n`, `u` is `C^n` on `s > a₁` and `v` is `C^n`
  on `s < a₂`, then `preglue x u v R` is `C^n` on the neck `a₁ - R < s < a₂ + R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.3, for the pregluing of Floer
  trajectories at a break.
-/

public section

open Set

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : ℝ → V} {u v : ℝ × ℝ → V} {a₁ a₂ R : ℝ} {n : ℕ∞}

/-- **The pregluing is smooth on the neck.** If `x` is `C^n`, `u` is `C^n` on the half-plane
`s > a₁` and `v` is `C^n` on the half-plane `s < a₂`, then for every `R` the preglued map
`preglue x u v R` is `C^n` on the neck `a₁ - R < s < a₂ + R`. -/
theorem contDiffOn_preglue (hx : ContDiff ℝ n x) (hu : ContDiffOn ℝ n u (Ioi a₁ ×ˢ univ))
    (hv : ContDiffOn ℝ n v (Iio a₂ ×ˢ univ)) :
    ContDiffOn ℝ n (preglue x u v R) (Ioo (a₁ - R) (a₂ + R) ×ˢ univ) := by
  rintro z ⟨⟨hz₁, hz₂⟩, -⟩
  refine (contDiffAt_preglue hx.contDiffAt (hu.contDiffAt ?_) (hv.contDiffAt ?_)).contDiffWithinAt
  · exact (isOpen_Ioi.prod isOpen_univ).mem_nhds (by simp; linarith)
  · exact (isOpen_Iio.prod isOpen_univ).mem_nhds (by simp; linarith)

end TauCeti.Floer

end
