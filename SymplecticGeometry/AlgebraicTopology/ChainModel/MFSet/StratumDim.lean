/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Simplicial
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoStratumDim
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# Face identifications of an MF-set keep the dimensions of strata

The face identification `Y.faceIso i s` of an MF-set `Y` is an isomorphism of cells, so by
`SymplecticGeometry.PLCell.Iso.dim_idxIso` it keeps the dimensions of strata. Since the strata of
the face of `Y.cell i` at `s` have the dimensions they have in `Y.cell i`
(`SymplecticGeometry.PLCell.face_dim`), the cell `Y.cell (Y.faceIdx i s)` has greatest stratum of
the dimension of `s`, and each of its strata has the dimension of the stratum of `Y.cell i` it
comes from.

So the indices of `Y` in the range of a morphism `ψ : X ⟶ Y`, or of dimension below `n`, contain
their faces (`SymplecticGeometry.MFSet.faceIdx_mem_rangeUnionDimLt`). For `n = 0, 1, 2, …` these
are the stages of the inductions on dimension that extend a structure given on the range of `ψ`.

## Main results

* `SymplecticGeometry.MFSet.dim_top_faceIdx`: the greatest stratum of `Y.cell (Y.faceIdx i s)`
  has the dimension of `s`.
* `SymplecticGeometry.MFSet.dim_idxIso_faceIso`: the face identification at `s` keeps the
  dimensions of the strata of the face at `s`.
* `SymplecticGeometry.MFSet.dim_top_faceIdx_le`: the cells of the face indices of `i` have
  dimension at most that of `Y.cell i`.
* `SymplecticGeometry.MFSet.codimOneFaceEquiv`: the strata of codimension one of
  `Y.cell (Y.faceIdx i s)` correspond to the strata `t < s` of `Y.cell i` of codimension one in
  `s`.
* `SymplecticGeometry.MFSet.map_injective_of_simplicial`: a morphism from the standard simplicial
  MF-set is injective on indices, its cells having distinct dimensions.
* `SymplecticGeometry.MFSet.faceIdx_mem_rangeUnionDimLt`: the indices in the range of a morphism
  or of dimension below `n` (`SymplecticGeometry.MFSet.rangeUnionDimLt`) contain their faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

namespace SymplecticGeometry

universe u

namespace MFSet

variable {Y : MFSet.{u}}

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` sends the greatest stratum of
the face at `s` to the greatest stratum of `Y.cell (Y.faceIdx i s)`, so the latter has the
dimension of `s`. -/
@[simp]
theorem dim_top_faceIdx (i : Y.ι) (s : (Y.cell i).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ⊤ = (Y.cell i).dim s := by
  rw [← (Y.faceIso i s).idxIso.map_top, PLCell.Iso.dim_idxIso, PLCell.face_dim,
    PLCell.coe_top_face]

/-- The face identification of `Y` at a stratum `s` of `Y.cell i` preserves the dimension of the
strata of the face at `s`. -/
theorem dim_idxIso_faceIso (i : Y.ι) (s : (Y.cell i).Idx) (u : ((Y.cell i).face s).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ((Y.faceIso i s).idxIso u) = (Y.cell i).dim u.val := by
  rw [PLCell.Iso.dim_idxIso, PLCell.face_dim]

/-- The greatest stratum of the cell of a face index of `i` has dimension at most that of the
greatest stratum of `Y.cell i`. -/
theorem dim_top_faceIdx_le (i : Y.ι) (s : (Y.cell i).Idx) :
    (Y.cell (Y.faceIdx i s)).dim ⊤ ≤ (Y.cell i).dim ⊤ := by
  rw [dim_top_faceIdx]
  exact (Y.cell i).dim_strictMono.monotone le_top

/-- The strata of codimension one of the cell `Y.cell (Y.faceIdx i s)` correspond to the strata
`t < s` of `Y.cell i` of codimension one in `s`, through the face identification of `Y` at `s`. -/
noncomputable def codimOneFaceEquiv (i : Y.ι) (s : (Y.cell i).Idx) :
    {t : (Y.cell i).Idx // t < s ∧ (Y.cell i).dim s = (Y.cell i).dim t + 1} ≃
      {t' : (Y.cell (Y.faceIdx i s)).Idx //
        (Y.cell (Y.faceIdx i s)).dim ⊤ = (Y.cell (Y.faceIdx i s)).dim t' + 1} where
  toFun t := ⟨(Y.faceIso i s).idxIso ⟨t.val, t.property.1.le⟩,
    (dim_top_faceIdx i s).trans (t.property.2.trans
      (congrArg (· + 1) (dim_idxIso_faceIso i s ⟨t.val, t.property.1.le⟩).symm))⟩
  invFun t' :=
    have hdim : (Y.cell (Y.faceIdx i s)).dim t'.val =
        (Y.cell i).dim ((Y.faceIso i s).idxIso.symm t'.val).val :=
      (congrArg _ (OrderIso.apply_symm_apply _ t'.val).symm).trans (dim_idxIso_faceIso _ _ _)
    have htop := dim_top_faceIdx i s
    ⟨((Y.faceIso i s).idxIso.symm t'.val).val,
      lt_of_le_of_ne ((Y.faceIso i s).idxIso.symm t'.val).property fun h => by
        have := t'.property; rw [h] at hdim; omega,
      by have := t'.property; omega⟩
  left_inv t := Subtype.ext (congrArg (fun v : ((Y.cell i).face s).Idx => v.val)
    ((Y.faceIso i s).idxIso.symm_apply_apply ⟨t.val, t.property.1.le⟩))
  right_inv t' := Subtype.ext ((Y.faceIso i s).idxIso.apply_symm_apply t'.val)

@[simp]
theorem codimOneFaceEquiv_apply_coe (i : Y.ι) (s : (Y.cell i).Idx)
    (t : {t : (Y.cell i).Idx // t < s ∧ (Y.cell i).dim s = (Y.cell i).dim t + 1}) :
    (codimOneFaceEquiv i s t).val = (Y.faceIso i s).idxIso ⟨t.val, t.property.1.le⟩ :=
  (rfl)

@[simp]
theorem codimOneFaceEquiv_symm_apply_coe (i : Y.ι) (s : (Y.cell i).Idx)
    (t' : {t' : (Y.cell (Y.faceIdx i s)).Idx //
      (Y.cell (Y.faceIdx i s)).dim ⊤ = (Y.cell (Y.faceIdx i s)).dim t' + 1}) :
    ((codimOneFaceEquiv i s).symm t').val = ((Y.faceIso i s).idxIso.symm t'.val).val :=
  (rfl)

/-- A morphism from the standard simplicial MF-set is injective on indices: the cell of the image
of `n` is isomorphic to the standard `n`-simplex, so its greatest stratum has dimension `n`. -/
theorem map_injective_of_simplicial (f : simplicial.{u} ⟶ Y) : Function.Injective f.map := by
  have h (n : simplicial.{u}.ι) : (Y.cell (f.map n)).dim ⊤ = n.down := by
    rw [← (f.iso n).idxIso.map_top, PLCell.Iso.dim_idxIso]
    exact PLCell.simplex_dim_top
  exact fun m n hmn => ULift.ext ((h m).symm.trans (hmn ▸ h n))

/-! ### The indices of a morphism's range or of small dimension -/

section RangeUnionDimLt

variable {X : MFSet.{u}} (ψ : X ⟶ Y)

/-- The indices of `Y` in the range of the map of indices of `ψ`, or whose cell has dimension
below `n` (`MFSet.mem_rangeUnionDimLt_iff`). It is defined by adding at `n + 1` the indices of
dimension `n`, the stages of an induction on dimension that starts from the range of `ψ`. -/
@[expose]
def rangeUnionDimLt : ℕ → Set Y.ι
  | 0 => Set.range ψ.map
  | n + 1 => rangeUnionDimLt n ∪ {k | (Y.cell k).dim ⊤ = n}

theorem rangeUnionDimLt_zero : rangeUnionDimLt ψ 0 = Set.range ψ.map :=
  (rfl)

theorem rangeUnionDimLt_succ (n : ℕ) :
    rangeUnionDimLt ψ (n + 1) = rangeUnionDimLt ψ n ∪ {k | (Y.cell k).dim ⊤ = n} :=
  (rfl)

theorem mem_rangeUnionDimLt_iff {n : ℕ} {k : Y.ι} :
    k ∈ rangeUnionDimLt ψ n ↔ k ∈ Set.range ψ.map ∨ (Y.cell k).dim ⊤ < n := by
  induction n with
  | zero => simp [rangeUnionDimLt_zero]
  | succ n ih =>
    simp [rangeUnionDimLt_succ, ih, le_iff_lt_or_eq, or_assoc]

theorem mem_rangeUnionDimLt_of_dim_lt {n : ℕ} {k : Y.ι} (h : (Y.cell k).dim ⊤ < n) :
    k ∈ rangeUnionDimLt ψ n :=
  (mem_rangeUnionDimLt_iff ψ).mpr (Or.inr h)

/-- Every index `k` lies in `rangeUnionDimLt ψ (dim k + 1)`. -/
theorem mem_rangeUnionDimLt_dim_add_one (k : Y.ι) :
    k ∈ rangeUnionDimLt ψ ((Y.cell k).dim ⊤ + 1) :=
  mem_rangeUnionDimLt_of_dim_lt ψ (Nat.lt_succ_self _)

theorem range_subset_rangeUnionDimLt (n : ℕ) : Set.range ψ.map ⊆ rangeUnionDimLt ψ n :=
  fun _ h => (mem_rangeUnionDimLt_iff ψ).mpr (Or.inl h)

theorem rangeUnionDimLt_mono : Monotone (rangeUnionDimLt ψ) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- The faces of an index of dimension `n` at the strata other than the greatest have smaller
dimension, so they lie in `rangeUnionDimLt ψ n`. -/
theorem faceIdx_mem_rangeUnionDimLt_of_ne_top (n : ℕ) :
    ∀ k ∈ {k : Y.ι | (Y.cell k).dim ⊤ = n}, ∀ s, s ≠ ⊤ → Y.faceIdx k s ∈ rangeUnionDimLt ψ n := by
  intro k (hk : _ = n) s hs
  refine mem_rangeUnionDimLt_of_dim_lt ψ ?_
  rw [dim_top_faceIdx, ← hk]
  exact (Y.cell k).dim_strictMono (lt_top_iff_ne_top.mpr hs)

/-- The set `rangeUnionDimLt ψ n` contains the face indices of its members. -/
theorem faceIdx_mem_rangeUnionDimLt (n : ℕ) :
    ∀ i ∈ rangeUnionDimLt ψ n, ∀ s, Y.faceIdx i s ∈ rangeUnionDimLt ψ n := by
  intro i hi s
  rw [mem_rangeUnionDimLt_iff] at hi ⊢
  exact hi.imp (fun h => faceIdx_mem_range_map ψ i h s) (dim_top_faceIdx_le i s).trans_lt

end RangeUnionDimLt

end MFSet

end SymplecticGeometry

end
