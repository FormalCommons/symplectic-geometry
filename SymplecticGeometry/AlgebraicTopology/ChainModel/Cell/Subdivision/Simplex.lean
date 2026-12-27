/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag

/-!
# The top simplices of the subdivided standard simplex

The vertices of the subdivision `(PLCell.simplex n).subdivision` of the standard `n`-simplex are
the barycenters of the nonempty subsets of `ULift (Fin (n + 1))`. A permutation
`π : Equiv.Perm (Fin (n + 1))` gives the flag of faces `π '' {k, …, n}`, `k = 0, …, n`, and so
the set of `n + 1` vertices `SymplecticGeometry.PLCell.simplexFlag π` of the subdivision at their
barycenters. This file shows that these sets are exactly the top simplices of the subdivision,
that is the faces with `n + 1` vertices of the subcomplex of its top stratum, and that distinct
permutations give distinct simplices.

These are the flag simplices of
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag` for the top simplex
`Finset.univ` of the standard simplex: `simplexFlag π` and `simplexFlagCell π` are defined as
`PLCell.flagSimplex` and `PLCell.flagCell` of `Finset.univ` and `π`, and every result here is
read off the general one there. The faces, the vertices and the order of the vertices of a flag of
the standard simplex are those of the general flag API,
`AbstractSimplicialComplex.flagFace`, `PLCell.flagVertex` and `PLCell.orderEmbOfFin_flagSimplex`,
at `Finset.univ`.

## Main definitions

* `SymplecticGeometry.PLCell.simplexFlag π`: the set of the vertices of the subdivision at the
  barycenters of the faces `π '' {k, …, n}`, `k = 0, …, n`.
* `SymplecticGeometry.PLCell.simplexFlagCell π`: the `n`-cell of the triangulating complex of the
  subdivision with vertex set `simplexFlag π`.

## Main results

* `SymplecticGeometry.PLCell.simplexFlag_mem_subcomplex` and
  `SymplecticGeometry.PLCell.card_simplexFlag`: `simplexFlag π` is a face of the subcomplex of the
  top stratum of the subdivision with `n + 1` vertices.
* `SymplecticGeometry.PLCell.simplexFlag_injective`: distinct permutations give distinct
  simplices.
* `SymplecticGeometry.PLCell.exists_simplexFlag_eq`: every face of the subcomplex of the top
  stratum of the subdivision with `n + 1` vertices is `simplexFlag π` for some `π`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open AbstractSimplicialComplex TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

universe u

variable {n : ℕ}

/-- The vertex set of the standard simplex is a simplex of its triangulating complex. -/
theorem univ_mem_simplex_triangulation_K :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) ∈ (simplex.{u} n).triangulation.K :=
  TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty

/-- The standard `n`-simplex has `n + 1` vertices. -/
theorem card_univ_simplex :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card = n + 1 := by
  simp

/-- The **simplex of a flag** of the subdivided standard simplex: the set of the vertices of
`(simplex n).subdivision` at the barycenters of the faces `π '' {k, …, n}`, `k = 0, …, n`. It is
the flag simplex of the top simplex and `π`. -/
def simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    Finset (simplex.{u} n).subdivision.triangulation.ι :=
  flagSimplex univ_mem_simplex_triangulation_K card_univ_simplex π

theorem simplexFlag_def (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π = flagSimplex univ_mem_simplex_triangulation_K card_univ_simplex π :=
  (rfl)

/-- The simplex of a flag has `n + 1` vertices. -/
@[simp]
theorem card_simplexFlag (π : Equiv.Perm (Fin (n + 1))) : (simplexFlag.{u} π).card = n + 1 :=
  card_flagSimplex _ _ π

/-- **The simplex of a flag is a top simplex.** `simplexFlag π` is a face of the subcomplex of the
top stratum of the subdivided standard simplex, which is the stratum subcomplex of the top stratum
for `(simplex n).subdivisionRetriangulation` (`PLCell.subdivision_subcomplex`). -/
theorem simplexFlag_mem_subcomplex (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π ∈ (simplex.{u} n).subdivision.subcomplex ⊤ := by
  refine (flagSimplex_mem_subdivision_subcomplex_iff _ _ π).mpr ?_
  rw [simplex_subcomplex, PreAbstractSimplicialComplex.mem_simplex, coe_top_simplex]
  exact ⟨Finset.univ_nonempty, Finset.subset_univ _⟩

/-- **Distinct permutations give distinct top simplices.** -/
theorem simplexFlag_injective : Function.Injective (simplexFlag.{u} (n := n)) :=
  fun _ _ h => (flagSimplex_inj.mp h).2

/-- **Every top simplex is the simplex of a flag.** A face of the subcomplex of the top stratum of
the subdivided standard simplex with `n + 1` vertices is `simplexFlag π` for some permutation
`π`. -/
theorem exists_simplexFlag_eq {σ : Finset (simplex.{u} n).subdivision.triangulation.ι}
    (hσ : σ ∈ (simplex.{u} n).subdivision.subcomplex ⊤) (hσc : σ.card = n + 1) :
    ∃ π, simplexFlag π = σ := by
  obtain ⟨ρ, hρ, hρc, π, rfl⟩ := exists_flagSimplex_eq_of_card_le
    ((simplex.{u} n).mem_subdivision_subcomplex_iff.mp hσ).1 hσc fun v _ =>
      (Finset.card_le_univ (α := ULift.{u} (Fin (n + 1))) _).trans_eq (by simp)
  obtain rfl : ρ = (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) :=
    Finset.eq_univ_of_card (α := ULift.{u} (Fin (n + 1))) _ (by simp [hρc])
  exact ⟨π, simplexFlag_def π⟩

/-- The **cell of a flag**: the `n`-cell of the triangulating complex of the subdivided standard
`n`-simplex whose vertices are the barycenters of the faces `π '' {k, …, n}`, `k = 0, …, n`. It
is the cell `flagCell` of the flag of the top simplex. -/
def simplexFlagCell (π : Equiv.Perm (Fin (n + 1))) :
    RealizationCell (simplex.{u} n).subdivision.triangulation.K n :=
  flagCell univ_mem_simplex_triangulation_K card_univ_simplex π

theorem simplexFlagCell_def (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlagCell.{u} π = flagCell univ_mem_simplex_triangulation_K card_univ_simplex π :=
  (rfl)

/-- The vertex set of the cell of a flag is `simplexFlag π`. -/
@[simp]
theorem simplexFlagCell_val (π : Equiv.Perm (Fin (n + 1))) :
    (simplexFlagCell.{u} π).val.val = simplexFlag π :=
  flagCell_val _ _ π

end PLCell

end SymplecticGeometry

end
