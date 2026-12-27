/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.Data.Finset.Sort

/-!
# The faces of a flag of a simplex

Let `K` be an abstract simplicial complex on a linearly ordered vertex type and `σ` a simplex of
`K` with `d + 1` vertices, listed in increasing order by `σ.orderEmbOfFin`. A permutation
`π : Equiv.Perm (Fin (d + 1))` gives a flag of faces of `σ`: for `k = 0, …, d`, the face spanned
by the vertices of indices `π k, …, π d` (`AbstractSimplicialComplex.flagFace`). These faces
strictly decrease from `σ` itself, and the `k`-th one has `d + 1 - k` vertices.
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag` takes their barycenters
as the vertices of a simplex of the barycentric subdivision of a cell.

## Main definitions

* `AbstractSimplicialComplex.flagFace hσ hσc π k`: the face of `σ` spanned by its vertices of
  indices `π k, …, π d`.

## Main results

* `AbstractSimplicialComplex.orderEmbOfFin_mem_flagFace_iff`: the vertex of `σ` of index `i` lies
  in `flagFace hσ hσc π k` exactly when `k ≤ π⁻¹ i`.
* `AbstractSimplicialComplex.flagFace_zero_val`, `AbstractSimplicialComplex.antitone_flagFace`
  and `AbstractSimplicialComplex.flagFace_injective`: the flag starts at `σ`, and its faces
  decrease and are distinct.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {d : ℕ} {σ : Finset ι}

/-- The **face of a flag** of a simplex `σ` with `d + 1` vertices of an abstract simplicial
complex on a linearly ordered vertex type: for a permutation `π` of `Fin (d + 1)` and
`k : Fin (d + 1)`, the face of `σ` spanned by its vertices of indices `π k, …, π d` in increasing
order. -/
def flagFace (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) : Face K :=
  ⟨(Finset.Ici k).map (π.toEmbedding.trans (σ.orderEmbOfFin hσc).toEmbedding),
    K.isRelLowerSet_faces.mem_of_le hσ
      (by rw [← Finset.map_map]; exact Finset.map_orderEmbOfFin_subset hσc _)
      Finset.nonempty_Ici.map⟩

theorem flagFace_val (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) :
    (flagFace hσ hσc π k).val =
      (Finset.Ici k).map (π.toEmbedding.trans (σ.orderEmbOfFin hσc).toEmbedding) :=
  (rfl)

/-- The face `flagFace hσ hσc π k` lies in `σ`. -/
theorem flagFace_subset (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) : (flagFace hσ hσc π k).val ⊆ σ := by
  rw [flagFace_val, ← Finset.map_map]
  exact Finset.map_orderEmbOfFin_subset hσc _

/-- The vertex of `σ` of index `i` lies in the face `flagFace hσ hσc π k` exactly when
`k ≤ π⁻¹ i`. -/
@[simp]
theorem orderEmbOfFin_mem_flagFace_iff {hσ : σ ∈ K} {hσc : σ.card = d + 1}
    {π : Equiv.Perm (Fin (d + 1))} {k i : Fin (d + 1)} :
    σ.orderEmbOfFin hσc i ∈ (flagFace hσ hσc π k).val ↔ k ≤ π.symm i := by
  simp [flagFace_val, ← Equiv.eq_symm_apply]

/-- The face `flagFace hσ hσc π k` has `d + 1 - k` vertices. -/
theorem card_flagFace (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) : (flagFace hσ hσc π k).val.card = d + 1 - k := by
  rw [flagFace_val, Finset.card_map, Fin.card_Ici]

/-- The first face of a flag of `σ` is `σ` itself. -/
@[simp]
theorem flagFace_zero_val (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) :
    (flagFace hσ hσc π 0).val = σ :=
  Finset.eq_of_subset_of_card_le (flagFace_subset hσ hσc π 0)
    (by rw [card_flagFace, hσc, Fin.val_zero, Nat.sub_zero])

/-- The faces of a flag decrease. -/
theorem antitone_flagFace (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) :
    Antitone (flagFace hσ hσc π) := fun _ _ hkl =>
  face_le_iff.mpr <| by
    rw [flagFace_val, flagFace_val]
    exact Finset.map_subset_map.mpr (Finset.Ici_subset_Ici.mpr hkl)

/-- The faces of a flag are distinct. -/
theorem flagFace_injective (hσ : σ ∈ K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) :
    Function.Injective (flagFace hσ hσc π) := fun k l h => by
  have := congrArg (fun τ : Face K => τ.val.card) h
  simp only [card_flagFace] at this
  exact Fin.ext (by omega)

end AbstractSimplicialComplex

end
