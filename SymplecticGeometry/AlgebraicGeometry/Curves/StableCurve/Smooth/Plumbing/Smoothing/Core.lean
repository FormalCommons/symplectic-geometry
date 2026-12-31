/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Centered
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.Core
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# The cores of a tree of spheres lie off the necks of a small plumbing

Let `C : TreeCurve L` be a tree of spheres and `ρ₀ > 0`. The core `C.core ρ₀ v` of a component
`v` (of `Tree/Core.lean`) leaves out the open discs of radius `ρ₀` about the special points of
`v`, measured in the Möbius coordinates `OnePoint.centeredMatrix`, which are the centred
coordinates `TreeCurve.centeredCoord` of the plumbing at the flag points. The plumbing with
gluing parameters `τ` and radii `r` leaves out, at a branch over a node `f` with `τ f ≠ 0`, the
closed disc of radius `‖τ f‖ / r f` in the same coordinate. So when `‖τ f‖ < r f * ρ₀`, that disc
lies inside the disc of radius `ρ₀` that the core leaves out, and the core lies off the necks.
It also misses the flag points that the plumbing keeps, since it contains no special point.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.mk_mem_offNecks_of_mem_core`: a point of a core lies
  off the necks of a plumbing whose parameters are small against `ρ₀`.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_notMem_zeroFlagPoints_of_mem_core`: a point of a
  core is not a flag point that the plumbing keeps.
* `SymplecticGeometry.StableCurve.TreeCurve.mk_mem_offNecks_diff_zeroFlagPoints_of_mem_core`:
  both together.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4.
-/

public section

open TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} {ρ₀ : ℝ} {v : C.V} {z : OnePoint ℂ}

/-- **A core lies off the necks of a small plumbing.** For `0 < ρ₀`, gluing parameters `τ` and
radii `r` with `‖τ f‖ < r f * ρ₀` at every node `f` with `τ f ≠ 0`, every point of the core
`C.core ρ₀ v` lies off the necks of the plumbing in the centred coordinates. -/
theorem mk_mem_offNecks_of_mem_core (hρ₀ : 0 < ρ₀) {τ : C.Flag → ℂ} {r : C.Flag → ℝ}
    (hτ : ∀ f, τ f ≠ 0 → ‖τ f‖ < r f * ρ₀) (hz : z ∈ C.core ρ₀ v) :
    (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∈ C.offNecks C.centeredCoord τ r := by
  rw [mem_offNecks_iff]
  rintro e he rfl
  have hc := C.marking.specialPoint_snd_mem_specialPoints (.inl e)
  rw [Marking.specialPoint_inl] at hc hz ⊢
  have hle := mem_core_iff.1 hz _ hc
  dsimp only
  rw [← centeredCoord_def] at hle
  set w := (C.centeredCoord e).adjugate *ᵥ OnePoint.toHomogeneous z
  -- The first coordinate of `z` at `e` is nonzero, since otherwise both are.
  have ha : 0 < ‖w 0‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 ↦ ?_
    have hw : w ≠ 0 := Matrix.adjugate_mulVec_ne_zero (C.det_centeredCoord_ne_zero e)
      (OnePoint.toHomogeneous_ne_zero z)
    have h1 : ‖w 1‖ = 0 := le_antisymm
      (le_of_mul_le_mul_left (by rw [mul_zero, h0]; exact hle) hρ₀) (norm_nonneg _)
    refine hw (funext fun i ↦ ?_)
    fin_cases i
    · exact norm_eq_zero.1 h0.symm
    · exact norm_eq_zero.1 h1
  -- `ρ₀ * (‖τ‖ * ‖b‖) ≤ ‖τ‖ * ‖a‖ < ρ₀ * (r * ‖a‖)`.
  refine lt_of_mul_lt_mul_left ?_ hρ₀.le
  calc ρ₀ * (‖τ e.1‖ * ‖w 1‖) = ‖τ e.1‖ * (ρ₀ * ‖w 1‖) := by ring
    _ ≤ ‖τ e.1‖ * ‖w 0‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ < r e.1 * ρ₀ * ‖w 0‖ := mul_lt_mul_of_pos_right (hτ _ he) ha
    _ = ρ₀ * (r e.1 * ‖w 0‖) := by ring

/-- **A core misses the flag points that a plumbing keeps.** For `0 < ρ₀`, no point of the core
`C.core ρ₀ v` is a flag point of a node with vanishing gluing parameter, at its position. -/
theorem mk_notMem_zeroFlagPoints_of_mem_core (hρ₀ : 0 < ρ₀) (τ : C.Flag → ℂ)
    (hz : z ∈ C.core ρ₀ v) :
    (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∉ C.zeroFlagPoints C.specialVector τ := by
  intro h
  obtain ⟨e, -, he⟩ := mem_zeroFlagPoints_iff.1 h
  rw [ofHomogeneous_specialVector, Sigma.mk.inj_iff, heq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact notMem_core_of_mem_specialPoints hρ₀
    (C.marking.specialPoint_snd_mem_specialPoints (.inl e)) hz

/-- **A core lies off the necks of a small plumbing, away from the nodes it keeps.** For
`0 < ρ₀`, gluing parameters `τ` and radii `r` with `‖τ f‖ < r f * ρ₀` at every node `f` with
`τ f ≠ 0`, every point of the core `C.core ρ₀ v` lies off the necks of the plumbing in the
centred coordinates, and is not a flag point of a node with `τ f = 0`. -/
theorem mk_mem_offNecks_diff_zeroFlagPoints_of_mem_core (hρ₀ : 0 < ρ₀) {τ : C.Flag → ℂ}
    {r : C.Flag → ℝ} (hτ : ∀ f, τ f ≠ 0 → ‖τ f‖ < r f * ρ₀) (hz : z ∈ C.core ρ₀ v) :
    (⟨v, z⟩ : Σ _ : C.V, OnePoint ℂ) ∈
      C.offNecks C.centeredCoord τ r \ C.zeroFlagPoints C.specialVector τ :=
  ⟨mk_mem_offNecks_of_mem_core hρ₀ hτ hz, mk_notMem_zeroFlagPoints_of_mem_core hρ₀ τ hz⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
