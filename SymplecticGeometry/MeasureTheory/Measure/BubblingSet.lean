/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bubbling sets: translates of the strip into a band

This file is a part of Tau Ceti's `TauCeti/MeasureTheory/Measure/BubblingSet.lean`, copied from
Tau Ceti at commit `9417c6f053b8881b189573ee368b2d9a9610d05a`; the copied lemma is the same on
Tau Ceti's main branch at commit `017645e1e702a05c75900a92601120c608b8fde3`. It holds only
`TauCeti.exists_Ioo_translate_of_subset_strip`: for a finite set `Z` in the strip `ℝ × [0, 1)`,
a band `ℝ × (a, a + 1)` with `a ∈ (-1, 0)` and a translate of every point of `Z` into it, such
that the translates of `Z` in the band are exactly these points.

Tau Ceti kept this lemma `private` at those commits. At commit
`cfcbe3fbcc2f79cbc65825f61a23f7f969c61212` it no longer has it: its proof of the energy accounting
there uses `TauCeti.exists_lt_zero_forall_mem_Ioo_and_fract_notMem`, a band that holds the points
of `Z` themselves. The library keeps this copy for its use in
`SymplecticGeometry/MeasureTheory/Integral/ConcentrationLimit.lean`. The only change made to it
here is that it is public; its statement, proof, docstring and comments are Tau Ceti's.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6,
  on bubbling off finitely many points and the exhaustion of a noncompact domain by compact sets.
-/

public section

open Set

namespace TauCeti

/-- A band `ℝ × (a, a + 1)` with `a ∈ (-1, 0)`, and a translate `τ z = z + (0, n)` of every point
`z` of a finite set `Z` in the strip `ℝ × [0, 1)` into it, such that the translates of `Z` in the
band are the points `τ z`. -/
lemma exists_Ioo_translate_of_subset_strip {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ a ∈ Ioo (-1 : ℝ) 0, ∃ τ : ℝ × ℝ → ℝ × ℝ,
      (∀ z ∈ Z, τ z ∈ univ ×ˢ Ioo a (a + 1)) ∧ InjOn τ Z ∧
      (∀ z ∈ Z, τ z = z ∨ τ z = (z.1, z.2 + -1)) ∧
      ∀ y ∈ univ ×ˢ Ioo a (a + 1), (y.1, Int.fract y.2) ∈ Z → y ∈ τ '' Z := by
  -- Choose `a` with `a + 1` not the second coordinate of a point of `Z`, and move the points of
  -- `Z` above `a + 1` down by one period.
  obtain ⟨a, ⟨ha₁, ha₂⟩, haZ⟩ :=
    (Ioo_infinite (show (-1 : ℝ) < 0 by norm_num)).exists_notMem_finset (Z.image (·.2 - 1))
  have hZa (z : ℝ × ℝ) (hz : z ∈ Z) : z.2 ≠ a + 1 := fun h ↦
    haZ (Finset.mem_image.2 ⟨z, hz, by linarith⟩)
  refine ⟨a, ⟨ha₁, ha₂⟩, fun z ↦ if z.2 < a + 1 then z else (z.1, z.2 + -1), fun z hz ↦ ?_,
    fun z hz z' hz' h ↦ ?_, fun z _ ↦ ?_, fun y hy hyZ ↦ ?_⟩
  · obtain ⟨-, hz₀, hz₁⟩ := hZ hz
    dsimp only
    split_ifs with h
    · exact ⟨mem_univ _, by linarith, h⟩
    · have := lt_of_le_of_ne (not_lt.1 h) (hZa z hz).symm
      exact ⟨mem_univ _, by linarith, by linarith⟩
  · obtain ⟨-, hz₀, hz₁⟩ := hZ hz
    obtain ⟨-, hz₀', hz₁'⟩ := hZ hz'
    dsimp only at h
    split_ifs at h <;> simp only [Prod.ext_iff] at h ⊢ <;> exact ⟨h.1, by linarith [h.2]⟩
  · dsimp only
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · -- The second coordinate of `y` is `fract y.2`, or `fract y.2 - 1` when `y.2 < 0`.
    obtain ⟨-, hy₁, hy₂⟩ := hy
    refine ⟨_, hyZ, ?_⟩
    rcases le_or_gt 0 y.2 with h | h
    · have hf : Int.fract y.2 = y.2 := Int.fract_eq_iff.2 ⟨h, by linarith, 0, by simp⟩
      simp [hf, hy₂]
    · have hf : Int.fract y.2 = y.2 + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      simp [hf, not_lt.2 hy₁.le]

end TauCeti

end
