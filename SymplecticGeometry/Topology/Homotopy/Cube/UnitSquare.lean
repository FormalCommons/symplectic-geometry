/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc

/-!
# The unit square of `ℂ` and the cube `I^2`

This file reads the cube `I^(Fin 2)` inside `ℂ`, the first coordinate as the real part and the
second as the imaginary part, and back.

## Main definitions

* `SymplecticGeometry.openSquare`: the open unit square of `ℂ`, as an open set.
* `SymplecticGeometry.projUnitSquare`: the clamp of `ℂ` onto the closed unit square, as a point of
  `I^2`.

## Main results

* `Cube.notMem_boundary_iff`: a point of the cube lies off its boundary exactly when all its
  coordinates lie in `(0, 1)`.
* `SymplecticGeometry.projUnitSquare_mem_boundary`: the clamp sends the complement of the open
  square to the boundary of `I^2`, and
  `SymplecticGeometry.projUnitSquare_notMem_boundary` sends the open square off it.
* `SymplecticGeometry.projUnitSquare_ofReal_add_ofReal_mul_I`,
  `SymplecticGeometry.ofReal_projUnitSquare_add_ofReal_projUnitSquare_mul_I`: the clamp and the map
  `v ↦ v₀ + v₁ i` from `I^2` to `ℂ` are inverse to each other, the latter on the closed unit
  square.
-/

public section

noncomputable section

open Set Complex Topology
open scoped unitInterval

/-- A point of the cube lies off the boundary exactly when its coordinates lie in `(0, 1)`. -/
theorem Cube.notMem_boundary_iff {N : Type*} {y : I^N} :
    y ∉ Cube.boundary N ↔ ∀ i, 0 < (y i : ℝ) ∧ (y i : ℝ) < 1 := by
  simp only [Cube.boundary, mem_ofPred_eq, not_exists, not_or, Subtype.ext_iff, Icc.coe_zero,
    Icc.coe_one]
  exact forall_congr' fun i ↦
    ⟨fun h ↦ ⟨(y i).property.1.lt_of_ne (Ne.symm h.1), (y i).property.2.lt_of_ne h.2⟩,
      fun h ↦ ⟨h.1.ne', h.2.ne⟩⟩

namespace SymplecticGeometry

/-- The open unit square of `ℂ`: the points `z` with `0 < re z < 1` and `0 < im z < 1`, as an
open set. -/
def openSquare : TopologicalSpace.Opens ℂ :=
  ⟨Ioo 0 1 ×ℂ Ioo 0 1, isOpen_Ioo.reProdIm isOpen_Ioo⟩

theorem coe_openSquare : (openSquare : Set ℂ) = Ioo 0 1 ×ℂ Ioo 0 1 :=
  (rfl)

@[simp]
theorem mem_openSquare_iff {z : ℂ} :
    z ∈ openSquare ↔ (0 < z.re ∧ z.re < 1) ∧ 0 < z.im ∧ z.im < 1 :=
  mem_reProdIm

/-- The open unit square lies in the closed unit square. -/
theorem coe_openSquare_subset_reProdIm_Icc : (openSquare : Set ℂ) ⊆ Icc 0 1 ×ℂ Icc 0 1 := by
  rw [coe_openSquare]
  exact reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- The open square is connected. -/
instance : ConnectedSpace openSquare := by
  have h : convexHull ℝ (openSquare : Set ℂ) = openSquare := by
    rw [coe_openSquare, convexHull_reProdIm, (convex_Ioo 0 1).convexHull_eq]
  refine Subtype.connectedSpace (Convex.isConnected (h ▸ convex_convexHull ℝ _) ?_)
  exact ⟨⟨1 / 2, 1 / 2⟩, by norm_num⟩

/-- The clamp of `ℂ` onto the closed unit square, read as a point of `I^2`: the real and the
imaginary part, each projected onto `[0, 1]` by `Set.projIcc`. It inverts `v ↦ v₀ + v₁ i`
(`SymplecticGeometry.projUnitSquare_ofReal_add_ofReal_mul_I`), is inverted by it on the closed
unit square (`SymplecticGeometry.ofReal_projUnitSquare_add_ofReal_projUnitSquare_mul_I`), and
sends every point off the open square to the boundary of `I^2`
(`SymplecticGeometry.projUnitSquare_mem_boundary`). -/
def projUnitSquare (p : ℂ) : I^(Fin 2) :=
  ![projIcc 0 1 zero_le_one p.re, projIcc 0 1 zero_le_one p.im]

theorem projUnitSquare_def (p : ℂ) :
    projUnitSquare p = ![projIcc 0 1 zero_le_one p.re, projIcc 0 1 zero_le_one p.im] :=
  (rfl)

@[simp]
theorem projUnitSquare_apply_zero (p : ℂ) : projUnitSquare p 0 = projIcc 0 1 zero_le_one p.re := by
  simp [projUnitSquare_def]

@[simp]
theorem projUnitSquare_apply_one (p : ℂ) : projUnitSquare p 1 = projIcc 0 1 zero_le_one p.im := by
  simp [projUnitSquare_def]

/-- When the real part lies in `[0, 1]`, the first coordinate of the clamp is the real part. -/
theorem coe_projUnitSquare_apply_zero {p : ℂ} (h : p.re ∈ Icc 0 1) :
    (projUnitSquare p 0 : ℝ) = p.re := by
  simp [projIcc_of_mem _ h]

/-- When the imaginary part lies in `[0, 1]`, the second coordinate of the clamp is the imaginary
part. -/
theorem coe_projUnitSquare_apply_one {p : ℂ} (h : p.im ∈ Icc 0 1) :
    (projUnitSquare p 1 : ℝ) = p.im := by
  simp [projIcc_of_mem _ h]

@[fun_prop]
theorem continuous_projUnitSquare : Continuous projUnitSquare := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [projUnitSquare_def] <;> fun_prop

/-- Off the open unit square, the clamp lands on the boundary of `I^2`. -/
theorem projUnitSquare_mem_boundary {p : ℂ} (hp : p ∉ openSquare) :
    projUnitSquare p ∈ Cube.boundary (Fin 2) := by
  by_contra h
  have h0 := Cube.notMem_boundary_iff.1 h 0
  have h1 := Cube.notMem_boundary_iff.1 h 1
  simp only [projUnitSquare_apply_zero, projUnitSquare_apply_one] at h0 h1
  refine hp (mem_openSquare_iff.2 ⟨?_, ?_⟩)
  · rcases le_or_gt p.re 0 with hle | hlt
    · simp [projIcc_of_le_left _ hle] at h0
    rcases le_or_gt 1 p.re with hle' | hlt'
    · simp [projIcc_of_right_le _ hle'] at h0
    exact ⟨hlt, hlt'⟩
  · rcases le_or_gt p.im 0 with hle | hlt
    · simp [projIcc_of_le_left _ hle] at h1
    rcases le_or_gt 1 p.im with hle' | hlt'
    · simp [projIcc_of_right_le _ hle'] at h1
    exact ⟨hlt, hlt'⟩

/-- On the open unit square, the clamp lands off the boundary of `I^2`. -/
theorem projUnitSquare_notMem_boundary {p : ℂ} (hp : p ∈ openSquare) :
    projUnitSquare p ∉ Cube.boundary (Fin 2) := by
  rw [mem_openSquare_iff] at hp
  rw [Cube.notMem_boundary_iff, Fin.forall_fin_two,
    coe_projUnitSquare_apply_zero ⟨hp.1.1.le, hp.1.2.le⟩,
    coe_projUnitSquare_apply_one ⟨hp.2.1.le, hp.2.2.le⟩]
  exact hp

/-- The clamp of `ℂ` onto the closed unit square is a left inverse of `v ↦ v₀ + v₁ i`. -/
@[simp]
theorem projUnitSquare_ofReal_add_ofReal_mul_I (v : I^(Fin 2)) :
    projUnitSquare (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) = v := by
  ext i
  fin_cases i <;> simp

/-- On the closed unit square of `ℂ`, the map `v ↦ v₀ + v₁ i` undoes the clamp. -/
theorem ofReal_projUnitSquare_add_ofReal_projUnitSquare_mul_I {p : ℂ}
    (hp : p ∈ Icc 0 1 ×ℂ Icc 0 1) :
    ((projUnitSquare p 0 : ℝ) : ℂ) + ((projUnitSquare p 1 : ℝ) : ℂ) * Complex.I = p := by
  rw [mem_reProdIm] at hp
  rw [coe_projUnitSquare_apply_zero hp.1, coe_projUnitSquare_apply_one hp.2]
  exact re_add_im p

end SymplecticGeometry

end

end
