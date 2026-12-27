/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homotopy.AsymptoticCylinder

/-!
# The map of the square of a cylinder closed up at its two ends

Let `f : ℝ × ℝ → Y` be a cylinder whose loops `t ↦ f (s, t)` converge to loops `γ₀` and `γ₁` as
`s → ∓∞`. Tau Ceti's `TauCeti.asymptoticLoopHomotopy` reads it as a free homotopy of loops on the
unit square, which runs through the loop of `f` at the height `s = log (r / (1 - r))` at the time
`r ∈ (0, 1)`, and is closed up by `γ₀` and `γ₁` at `r = 0` and `r = 1`.

The map `SymplecticGeometry.asymptoticLoopMap φ ψ₀ ψ₁` of the square does the same for any maps
`φ : ℝ × ℝ → Y` and `ψ₀ ψ₁ : I → Y`, with no topology and no convergence: it is `ψ₀ t` at
`(0, t)`, `ψ₁ t` at `(1, t)` and `φ (log (r / (1 - r)), t)` at `(r, t)` otherwise. A map `g`
applied to it gives the map of the square of the composites with `g`
(`SymplecticGeometry.apply_asymptoticLoopMap`), and for a cylinder and its asymptotic loops it is
the homotopy itself (`SymplecticGeometry.asymptoticLoopHomotopy_eq_asymptoticLoopMap`).

It is built like the private map of the square underlying `TauCeti.asymptoticLoopHomotopy`, but
from maps `ψ₀`, `ψ₁` that need not be paths, so that it also describes frames along the homotopy
that are continuous only as maps into a bundle.
-/

public section

open Filter Set Topology

namespace SymplecticGeometry

variable {Y : Type*}

/-- The map of the square that is `ψ₀ t` at the point `(0, t)`, `ψ₁ t` at `(1, t)`, and
`φ (log (r / (1 - r)), t)` at `(r, t)` for `0 < r < 1`. -/
noncomputable def asymptoticLoopMap (φ : ℝ × ℝ → Y) (ψ₀ ψ₁ : unitInterval → Y)
    (q : unitInterval × unitInterval) : Y :=
  if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
    else φ (Real.log (q.1 / (1 - q.1)), q.2)

theorem asymptoticLoopMap_def (φ : ℝ × ℝ → Y) (ψ₀ ψ₁ : unitInterval → Y)
    (q : unitInterval × unitInterval) :
    asymptoticLoopMap φ ψ₀ ψ₁ q = if (q.1 : ℝ) = 0 then ψ₀ q.2 else if (q.1 : ℝ) = 1 then ψ₁ q.2
      else φ (Real.log (q.1 / (1 - q.1)), q.2) :=
  (rfl)

variable {φ : ℝ × ℝ → Y} {ψ₀ ψ₁ : unitInterval → Y}

@[simp]
theorem asymptoticLoopMap_zero (t : unitInterval) : asymptoticLoopMap φ ψ₀ ψ₁ (0, t) = ψ₀ t := by
  simp [asymptoticLoopMap_def]

@[simp]
theorem asymptoticLoopMap_one (t : unitInterval) : asymptoticLoopMap φ ψ₀ ψ₁ (1, t) = ψ₁ t := by
  simp [asymptoticLoopMap_def]

theorem asymptoticLoopMap_of_mem_Ioo {r : unitInterval} (hr : (r : ℝ) ∈ Ioo 0 1)
    (t : unitInterval) :
    asymptoticLoopMap φ ψ₀ ψ₁ (r, t) = φ (Real.log (r / (1 - r)), t) := by
  simp [asymptoticLoopMap_def, hr.1.ne', hr.2.ne]

/-- A map `g` applied to the map of the square of `φ`, `ψ₀` and `ψ₁` is the map of the square of
their composites with `g`. -/
theorem apply_asymptoticLoopMap {Z : Type*} (g : Y → Z) (q : unitInterval × unitInterval) :
    g (asymptoticLoopMap φ ψ₀ ψ₁ q) = asymptoticLoopMap (g ∘ φ) (g ∘ ψ₀) (g ∘ ψ₁) q := by
  simp only [asymptoticLoopMap_def]
  split_ifs <;> rfl

/-- **The free homotopy traced by a cylinder is its map of the square.** The free homotopy of loops
`TauCeti.asymptoticLoopHomotopy` traced by a cylinder `w` with asymptotic loops `γ₀` and `γ₁`
is `SymplecticGeometry.asymptoticLoopMap w γ₀ γ₁` at every point of the square. -/
theorem asymptoticLoopHomotopy_eq_asymptoticLoopMap [TopologicalSpace Y] {w : ℝ × ℝ → Y}
    {x y : Y} {γ₀ : Path x x} {γ₁ : Path y y} (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (q : unitInterval × unitInterval) :
    TauCeti.asymptoticLoopHomotopy hw hloop h₀ h₁ q = asymptoticLoopMap w γ₀ γ₁ q := by
  obtain ⟨r, t⟩ := q
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (x := r)
      ⟨unitInterval.nonneg', unitInterval.le_one'⟩ with rfl | rfl | hr
  · simp
  · simp
  rw [TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr, asymptoticLoopMap_of_mem_Ioo hr]

end SymplecticGeometry

end
