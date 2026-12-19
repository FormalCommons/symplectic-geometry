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
* `CylinderIdx.atOne σ`, the stratum `σ × {1}` for a face `σ` of the triangulating complex of
  `X`, bundled as a `TauCeti.SetLike.Face` (faces are nonempty), of dimension `σ.card - 1`.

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

open TauCeti.SetLike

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
  | atOne (σ : Face X.triangulation.K)

namespace CylinderIdx

variable {X}

/-- The order of the strata of the cylinder: inclusion of closed strata. -/
protected def Le : X.CylinderIdx → X.CylinderIdx → Prop
  | interval s, interval t => s ≤ t
  | atZero s, interval t => s ≤ t
  | atZero s, atZero t => s ≤ t
  | atOne σ, interval t => σ.val ∈ X.subcomplex t
  | atOne σ, atOne τ => σ ≤ τ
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
theorem atOne_le_interval_iff {σ : Face X.triangulation.K} {t : X.Idx} :
    atOne σ ≤ interval t ↔ σ.val ∈ X.subcomplex t :=
  Iff.rfl

@[simp]
theorem atOne_le_atOne_iff {σ τ : Face X.triangulation.K} : atOne σ ≤ atOne τ ↔ σ ≤ τ :=
  Iff.rfl

@[simp]
theorem not_interval_le_atZero {s t : X.Idx} : ¬interval s ≤ atZero t :=
  id

@[simp]
theorem not_interval_le_atOne {s : X.Idx} {τ : Face X.triangulation.K} :
    ¬interval s ≤ atOne τ :=
  id

@[simp]
theorem not_atZero_le_atOne {s : X.Idx} {τ : Face X.triangulation.K} : ¬atZero s ≤ atOne τ :=
  id

@[simp]
theorem not_atOne_le_atZero {σ : Face X.triangulation.K} {t : X.Idx} : ¬atOne σ ≤ atZero t :=
  id

instance : PartialOrder X.CylinderIdx where
  le_refl a := by
    cases a <;> simp
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      simp_all only [interval_le_interval_iff, atZero_le_interval_iff, atZero_le_atZero_iff,
        atOne_le_interval_iff, atOne_le_atOne_iff, not_interval_le_atZero, not_interval_le_atOne,
        not_atZero_le_atOne, not_atOne_le_atZero]
    case atOne.interval.interval => exact X.subcomplex_mono hbc hab
    case atOne.atOne.interval σ τ _ =>
      -- A nonempty subset of a face of a subcomplex is a face of it.
      exact ((X.subcomplex _).isRelLowerSet_faces hbc).2 hab
        (X.triangulation.K.isRelLowerSet_faces σ.property).1
    all_goals exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [le_antisymm_iff]

@[simp]
theorem interval_lt_interval_iff {s t : X.Idx} : interval s < interval t ↔ s < t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atZero_lt_interval_iff {s t : X.Idx} : atZero s < interval t ↔ s ≤ t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atZero_lt_atZero_iff {s t : X.Idx} : atZero s < atZero t ↔ s < t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atOne_lt_interval_iff {σ : Face X.triangulation.K} {t : X.Idx} :
    atOne σ < interval t ↔ σ.val ∈ X.subcomplex t := by
  simp [lt_iff_le_not_ge]

@[simp]
theorem atOne_lt_atOne_iff {σ τ : Face X.triangulation.K} : atOne σ < atOne τ ↔ σ < τ := by
  simp [lt_iff_le_not_ge]

instance : OrderTop X.CylinderIdx where
  top := interval ⊤
  le_top a := by
    cases a with
    | interval s => exact interval_le_interval_iff.mpr le_top
    | atZero s => exact atZero_le_interval_iff.mpr le_top
    | atOne σ => exact atOne_le_interval_iff.mpr (X.subcomplex_top ▸ σ.property)

@[simp]
theorem top_eq_interval : (⊤ : X.CylinderIdx) = interval ⊤ :=
  (rfl)

/-- The strata of the cylinder are those of `X`, twice, and the faces of its triangulating
complex: `s × Δ¹` goes to the first summand, `s × {0}` to the second and `σ × {1}` to the
third. -/
def equivSum : X.CylinderIdx ≃ X.Idx ⊕ X.Idx ⊕ Face X.triangulation.K where
  toFun
    | interval s => .inl s
    | atZero s => .inr (.inl s)
    | atOne σ => .inr (.inr σ)
  invFun
    | .inl s => interval s
    | .inr (.inl s) => atZero s
    | .inr (.inr σ) => atOne σ
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with _ | _ | _ <;> rfl

instance : Finite X.CylinderIdx :=
  Finite.of_equiv _ equivSum.symm

/-- The dimension of each stratum of the cylinder: `X.dim s + 1` for `s × Δ¹`, `X.dim s` for
`s × {0}`, and `σ.card - 1` for `σ × {1}`. -/
def dim : X.CylinderIdx → ℕ
  | interval s => X.dim s + 1
  | atZero s => X.dim s
  | atOne σ => σ.val.card - 1

@[simp]
theorem dim_interval (s : X.Idx) : dim (interval s) = X.dim s + 1 :=
  (rfl)

@[simp]
theorem dim_atZero (s : X.Idx) : dim (atZero s) = X.dim s :=
  (rfl)

@[simp]
theorem dim_atOne (σ : Face X.triangulation.K) : dim (atOne σ) = σ.val.card - 1 :=
  (rfl)

end CylinderIdx

end PLCell

end SymplecticGeometry

end
