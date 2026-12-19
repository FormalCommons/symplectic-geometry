/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell

/-!
# The poset of strata of the cylinder of a cell

The cylinder of a cell `X` is `X × Δ¹`, with `Δ¹` the standard `1`-simplex, stratified so that
the end at `0` keeps the strata of `X` while the end at `1` is stratified by the simplices of the
triangulating complex of `X`. This file defines the poset `SymplecticGeometry.PLCell.CylinderIdx X`
that indexes these strata, and the dimension of each stratum. Its elements are of three kinds:

* `CylinderIdx.interval s`, the stratum `s × Δ¹` for a stratum `s` of `X`, of dimension
  `X.dim s + 1`;
* `CylinderIdx.atZero s`, the stratum `s × {0}` for a stratum `s` of `X`, of dimension `X.dim s`;
* `CylinderIdx.atOne σ hσ`, the stratum `σ × {1}` for a face `σ` of the triangulating complex of
  `X` (faces are nonempty), of dimension `σ.card - 1`.

They are ordered as their closed strata are included in one another: `s × Δ¹ ≤ t × Δ¹`,
`s × {0} ≤ t × Δ¹` and `s × {0} ≤ t × {0}` when `s ≤ t`, `σ × {1} ≤ t × Δ¹` when `σ` is a face of
the subcomplex of `t`, and `σ × {1} ≤ τ × {1}` when `σ ⊆ τ`. The poset is finite and its greatest
element is `⊤ × Δ¹`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
-/

public section

universe u

namespace SymplecticGeometry

namespace PLCell

variable (X : PLCell.{u})

/-- The poset that indexes the strata of the cylinder `X × Δ¹` of a cell `X`: the strata
`s × Δ¹` and `s × {0}` for the strata `s` of `X`, and the strata `σ × {1}` for the faces `σ` of the
triangulating complex of `X`. -/
inductive CylinderIdx : Type u
  /-- The stratum `s × Δ¹`. -/
  | interval (s : X.Idx)
  /-- The stratum `s × {0}`. -/
  | atZero (s : X.Idx)
  /-- The stratum `σ × {1}`, for a face `σ` of the triangulating complex. -/
  | atOne (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.triangulation.K)

namespace CylinderIdx

variable {X}

/-- The order of the strata of the cylinder: inclusion of closed strata. -/
protected def Le : X.CylinderIdx → X.CylinderIdx → Prop
  | interval s, interval t => s ≤ t
  | atZero s, interval t => s ≤ t
  | atZero s, atZero t => s ≤ t
  | atOne σ _, interval t => σ ∈ X.subcomplex t
  | atOne σ _, atOne τ _ => σ ⊆ τ
  | _, _ => False

instance : LE X.CylinderIdx :=
  ⟨CylinderIdx.Le⟩

@[simp]
theorem interval_le_interval_iff {s t : X.Idx} : interval s ≤ interval t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atZero_le_interval_iff {s t : X.Idx} : atZero s ≤ interval t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atZero_le_atZero_iff {s t : X.Idx} : atZero s ≤ atZero t ↔ s ≤ t :=
  Iff.rfl

@[simp]
theorem atOne_le_interval_iff {σ : Finset X.triangulation.ι} {hσ : σ ∈ X.triangulation.K}
    {t : X.Idx} : atOne σ hσ ≤ interval t ↔ σ ∈ X.subcomplex t :=
  Iff.rfl

@[simp]
theorem atOne_le_atOne_iff {σ τ : Finset X.triangulation.ι} {hσ : σ ∈ X.triangulation.K}
    {hτ : τ ∈ X.triangulation.K} : atOne σ hσ ≤ atOne τ hτ ↔ σ ⊆ τ :=
  Iff.rfl

@[simp]
theorem not_interval_le_atZero {s t : X.Idx} : ¬interval s ≤ atZero t :=
  id

@[simp]
theorem not_interval_le_atOne {s : X.Idx} {τ : Finset X.triangulation.ι}
    {hτ : τ ∈ X.triangulation.K} : ¬interval s ≤ atOne τ hτ :=
  id

@[simp]
theorem not_atZero_le_atOne {s : X.Idx} {τ : Finset X.triangulation.ι}
    {hτ : τ ∈ X.triangulation.K} : ¬atZero s ≤ atOne τ hτ :=
  id

@[simp]
theorem not_atOne_le_atZero {σ : Finset X.triangulation.ι} {hσ : σ ∈ X.triangulation.K}
    {t : X.Idx} : ¬atOne σ hσ ≤ atZero t :=
  id

instance : PartialOrder X.CylinderIdx where
  le_refl a := by
    cases a with
    | interval s => exact interval_le_interval_iff.mpr le_rfl
    | atZero s => exact atZero_le_atZero_iff.mpr le_rfl
    | atOne σ hσ => exact atOne_le_atOne_iff.mpr subset_rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      try first | (simp at hab; done) | (simp at hbc; done)
    · rw [interval_le_interval_iff] at hab hbc ⊢
      exact hab.trans hbc
    · rw [atZero_le_interval_iff] at hab ⊢
      rw [interval_le_interval_iff] at hbc
      exact hab.trans hbc
    · rw [atZero_le_atZero_iff] at hab
      rw [atZero_le_interval_iff] at hbc ⊢
      exact hab.trans hbc
    · rw [atZero_le_atZero_iff] at hab hbc ⊢
      exact hab.trans hbc
    · rw [atOne_le_interval_iff] at hab ⊢
      rw [interval_le_interval_iff] at hbc
      exact X.subcomplex_mono hbc hab
    · rename_i σ hσ τ _ _
      rw [atOne_le_atOne_iff] at hab
      rw [atOne_le_interval_iff] at hbc ⊢
      -- A nonempty subset of a face of a subcomplex is a face of it.
      exact ((X.subcomplex _).isRelLowerSet_faces hbc).2 hab
        (X.triangulation.K.isRelLowerSet_faces hσ).1
    · rw [atOne_le_atOne_iff] at hab hbc ⊢
      exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;>
      try first | (simp at hab; done) | (simp at hba; done)
    · rw [interval_le_interval_iff] at hab hba
      rw [le_antisymm hab hba]
    · rw [atZero_le_atZero_iff] at hab hba
      rw [le_antisymm hab hba]
    · rw [atOne_le_atOne_iff] at hab hba
      simp only [Finset.Subset.antisymm hab hba]

instance : OrderTop X.CylinderIdx where
  top := interval ⊤
  le_top a := by
    cases a with
    | interval s => exact interval_le_interval_iff.mpr le_top
    | atZero s => exact atZero_le_interval_iff.mpr le_top
    | atOne σ hσ => exact atOne_le_interval_iff.mpr (X.subcomplex_top ▸ hσ)

@[simp]
theorem top_eq_interval : (⊤ : X.CylinderIdx) = interval ⊤ :=
  (rfl)

/-- The strata of the cylinder, as a sum of the strata of `X` (twice) and the faces of its
triangulating complex. -/
private def toSum : X.CylinderIdx → X.Idx ⊕ X.Idx ⊕ Finset X.triangulation.ι
  | interval s => .inl s
  | atZero s => .inr (.inl s)
  | atOne σ _ => .inr (.inr σ)

private theorem toSum_injective : Function.Injective (toSum (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

instance : Finite X.CylinderIdx :=
  Finite.of_injective _ toSum_injective

/-- The dimension of each stratum of the cylinder: `X.dim s + 1` for `s × Δ¹`, `X.dim s` for
`s × {0}`, and `σ.card - 1` for `σ × {1}`. -/
def dim : X.CylinderIdx → ℕ
  | interval s => X.dim s + 1
  | atZero s => X.dim s
  | atOne σ _ => σ.card - 1

@[simp]
theorem dim_interval (s : X.Idx) : dim (interval s) = X.dim s + 1 :=
  (rfl)

@[simp]
theorem dim_atZero (s : X.Idx) : dim (atZero s) = X.dim s :=
  (rfl)

@[simp]
theorem dim_atOne (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.triangulation.K) :
    dim (atOne σ hσ) = σ.card - 1 :=
  (rfl)

end CylinderIdx

end PLCell

end SymplecticGeometry

end
