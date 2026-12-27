/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag

/-!
# The top simplices of the subdivided standard simplex

The vertices of the subdivision `(PLCell.simplex n).subdivision` of the standard `n`-simplex are
the barycenters of the nonempty subsets of `ULift (Fin (n + 1))`. A permutation
`π : Equiv.Perm (Fin (n + 1))` gives the flag of faces `π '' {k, …, n}`, `k = 0, …, n`
(`SymplecticGeometry.PLCell.simplexFlagFace`), and so the set of `n + 1` vertices
`SymplecticGeometry.PLCell.simplexFlag π` of the subdivision at their barycenters. This file shows
that these sets are exactly the top simplices of the subdivision, that is the faces with `n + 1`
vertices of the subcomplex of its top stratum, and that distinct permutations give distinct
simplices.

The vertices of the subdivision are ordered by the order dual of a linear extension of inclusion
of faces, so along `simplexFlag π` the barycenter of the largest face comes first: the `k`-th
vertex in increasing order is that of `π '' {k, …, n}`
(`SymplecticGeometry.PLCell.orderEmbOfFin_simplexFlag`). Its coordinates are the weights of Tau
Ceti's `TauCeti.BarycentricSubdivision.vertex π k`, read along `ULift.down`
(`SymplecticGeometry.PLCell.simplexFlagVertex_val`), which is how
`SymplecticGeometry.PLCell.simplexHomeomorphToTop` reads the points of the standard simplex. So
`simplexFlag π`, with its vertices in increasing order, is the simplex of the barycentric
subdivision that Tau Ceti's `TauCeti.singularSubdivisionX` attaches to `π`.

These are the flag simplices of
`SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag` for the top simplex
`Finset.univ` of the standard simplex, whose vertices in increasing order are `ULift.up`
(`Finset.orderEmbOfFin_univ_ulift`), and every result here is read off the general one there.

## Main definitions

* `SymplecticGeometry.PLCell.simplexFlagFace π k`: the face `π '' {k, …, n}` of the standard
  simplex.
* `SymplecticGeometry.PLCell.simplexFlagVertex π k`: the vertex of the subdivision at its
  barycenter.
* `SymplecticGeometry.PLCell.simplexFlag π`: the set of these vertices for `k = 0, …, n`.
* `SymplecticGeometry.PLCell.simplexFlagCell π`: the `n`-cell of the triangulating complex of the
  subdivision with vertex set `simplexFlag π`; its `k`-th vertex in increasing order is
  `simplexFlagVertex π k` (`SymplecticGeometry.PLCell.vertexEmbedding_simplexFlagCell`).

## Main results

* `SymplecticGeometry.PLCell.simplexFlag_mem_subcomplex` and
  `SymplecticGeometry.PLCell.card_simplexFlag`: `simplexFlag π` is a face of the subcomplex of the
  top stratum of the subdivision with `n + 1` vertices.
* `SymplecticGeometry.PLCell.orderEmbOfFin_simplexFlag`: its `k`-th vertex in increasing order is
  `simplexFlagVertex π k`, whose coordinates are the weights of
  `TauCeti.BarycentricSubdivision.vertex π k` (`SymplecticGeometry.PLCell.simplexFlagVertex_val`).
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

/-- Listed in increasing order, the elements of `ULift (Fin (n + 1))` are `ULift.up i` for
`i : Fin (n + 1)`, in the order of `i`. -/
theorem _root_.Finset.orderEmbOfFin_univ_ulift
    (h : (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card = n + 1) (i : Fin (n + 1)) :
    Finset.univ.orderEmbOfFin h i = ULift.up i :=
  congrFun (Finset.orderEmbOfFin_unique h (fun _ => Finset.mem_univ _)
    (fun _ _ hij => ULift.up_lt.mpr hij)).symm i

/-- The vertex set of the standard simplex is a simplex of its triangulating complex. -/
theorem univ_mem_simplex_triangulation_K :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) ∈ (simplex.{u} n).triangulation.K :=
  TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty

/-- The standard `n`-simplex has `n + 1` vertices. -/
theorem card_univ_simplex :
    (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card = n + 1 := by
  simp

/-- The **face of a flag** of the standard `n`-simplex: for a permutation `π` of `Fin (n + 1)`
and `k : Fin (n + 1)`, the face spanned by the vertices `π k, …, π n`, read in
`ULift (Fin (n + 1))`. It is the face `flagFace` of the flag of the top simplex. -/
def simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Face (simplex.{u} n).triangulation.K :=
  flagFace univ_mem_simplex_triangulation_K card_univ_simplex π k

theorem simplexFlagFace_def (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    simplexFlagFace.{u} π k = flagFace univ_mem_simplex_triangulation_K card_univ_simplex π k :=
  (rfl)

theorem simplexFlagFace_val (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlagFace.{u} π k).val = (Finset.Ici k).map (π.trans Equiv.ulift.symm).toEmbedding := by
  rw [simplexFlagFace_def, flagFace_val]
  congr 1
  refine Function.Embedding.ext fun i => ULift.ext ?_
  simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, Equiv.coe_toEmbedding,
    Equiv.trans_apply, Equiv.ulift_symm_down]
  -- The vertex type of the triangulation of `simplex n` is `ULift (Fin (n + 1))` by definition.
  exact congrArg ULift.down (Finset.orderEmbOfFin_univ_ulift _ _)

/-- A vertex of the standard simplex lies in the face `π '' {k, …, n}` exactly when `π` sends to
it an index at least `k`. -/
@[simp]
theorem mem_simplexFlagFace_iff {π : Equiv.Perm (Fin (n + 1))} {k : Fin (n + 1)}
    {i : ULift.{u} (Fin (n + 1))} : i ∈ (simplexFlagFace.{u} π k).val ↔ k ≤ π.symm i.down := by
  rw [simplexFlagFace_val, Finset.mem_map_equiv, Finset.mem_Ici, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.ulift_apply]

/-- The face `π '' {k, …, n}` has `n + 1 - k` vertices. -/
theorem card_simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlagFace.{u} π k).val.card = n + 1 - k :=
  card_flagFace _ _ π k

/-- The faces of a flag decrease: `π '' {l, …, n} ⊆ π '' {k, …, n}` for `k ≤ l`. -/
theorem antitone_simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) :
    Antitone (simplexFlagFace.{u} π) :=
  antitone_flagFace _ _ π

/-- The faces of a flag are distinct. -/
theorem simplexFlagFace_injective (π : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (simplexFlagFace.{u} π) :=
  flagFace_injective _ _ π

/-- The **vertex of a flag** of the subdivided standard simplex: the vertex of
`(simplex n).subdivision` at the barycenter of the face `π '' {k, …, n}`. -/
def simplexFlagVertex (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplex.{u} n).subdivision.triangulation.ι :=
  flagVertex univ_mem_simplex_triangulation_K card_univ_simplex π k

theorem simplexFlagVertex_def (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    simplexFlagVertex.{u} π k = (simplex.{u} n).subdivisionVertexEquiv.symm (simplexFlagFace π k) :=
  flagVertex_def _ _ π k

/-- The face of the vertex `simplexFlagVertex π k` is `π '' {k, …, n}`. -/
@[simp]
theorem subdivisionVertexEquiv_simplexFlagVertex (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (simplex.{u} n).subdivisionVertexEquiv (simplexFlagVertex π k) = simplexFlagFace π k :=
  subdivisionVertexEquiv_flagVertex _ _ π k

/-- The vertices of a flag are distinct. -/
theorem simplexFlagVertex_injective (π : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (simplexFlagVertex.{u} π) :=
  flagVertex_injective _ _ π

/-- **The coordinates of a vertex of a flag.** The vertex `simplexFlagVertex π k`, as a point of
the coordinate space `ULift (Fin (n + 1)) → ℝ`, has the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k` as coordinates, read along `ULift.down`, as
`simplexHomeomorphToTop` reads them. -/
theorem simplexFlagVertex_val (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Geometry.SimplicialComplex.Vertex.val (simplexFlagVertex.{u} π k) =
      fun i => (TauCeti.BarycentricSubdivision.vertex π k).weights i.down := by
  classical
  funext i
  rw [simplexFlagVertex_def, subdivisionVertexEquiv_symm_apply_val, coordFaceBarycenter_apply,
    TauCeti.BarycentricSubdivision.vertex_def, Convexity.StdSimplex.weights_subBarycenter,
    card_simplexFlagFace, Finset.card_map, Fin.card_Ici]
  by_cases h : k ≤ π.symm i.down
  · rw [ite_eq_left (mem_simplexFlagFace_iff.mpr h)]
    simp [Finsupp.single_apply, ← Equiv.symm_apply_eq, h]
  · rw [ite_eq_right (mt mem_simplexFlagFace_iff.mp h)]
    simp [Finsupp.single_apply, ← Equiv.symm_apply_eq, h]

/-- The **simplex of a flag** of the subdivided standard simplex: the set of the vertices of
`(simplex n).subdivision` at the barycenters of the faces `π '' {k, …, n}`, `k = 0, …, n`. It is
the flag simplex of the top simplex and `π`. -/
def simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    Finset (simplex.{u} n).subdivision.triangulation.ι :=
  flagSimplex univ_mem_simplex_triangulation_K card_univ_simplex π

theorem simplexFlag_def (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π = flagSimplex univ_mem_simplex_triangulation_K card_univ_simplex π :=
  (rfl)

/-- The vertices of `simplexFlag π` are the vertices `simplexFlagVertex π k`. -/
@[simp]
theorem mem_simplexFlag_iff {π : Equiv.Perm (Fin (n + 1))}
    {v : (simplex.{u} n).subdivision.triangulation.ι} :
    v ∈ simplexFlag π ↔ ∃ k, simplexFlagVertex π k = v :=
  mem_flagSimplex_iff

/-- The simplex of a flag has `n + 1` vertices. -/
@[simp]
theorem card_simplexFlag (π : Equiv.Perm (Fin (n + 1))) : (simplexFlag.{u} π).card = n + 1 :=
  card_flagSimplex _ _ π

/-- The simplex of a flag is a simplex of the subdivided standard simplex: its faces form a
chain. -/
theorem simplexFlag_mem_triangulation_K (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π ∈ (simplex.{u} n).subdivision.triangulation.K :=
  flagSimplex_mem_triangulation_K _ _ π

/-- **The simplex of a flag is a top simplex.** `simplexFlag π` is a face of the subcomplex of the
top stratum of the subdivided standard simplex, which is the stratum subcomplex of the top stratum
for `(simplex n).subdivisionRetriangulation` (`PLCell.subdivision_subcomplex`). -/
theorem simplexFlag_mem_subcomplex (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π ∈ (simplex.{u} n).subdivision.subcomplex ⊤ := by
  refine (flagSimplex_mem_subdivision_subcomplex_iff _ _ π).mpr ?_
  rw [simplex_subcomplex, PreAbstractSimplicialComplex.mem_simplex, coe_top_simplex]
  exact ⟨Finset.univ_nonempty, Finset.subset_univ _⟩

/-- The vertices of a flag are strictly increasing in the order of the vertices of the
subdivision: the larger the face, the earlier its barycenter. -/
theorem strictMono_simplexFlagVertex (π : Equiv.Perm (Fin (n + 1))) :
    StrictMono (simplexFlagVertex.{u} π) :=
  strictMono_flagVertex _ _ π

/-- The `k`-th vertex of `simplexFlag π` in increasing order is `simplexFlagVertex π k`, the
barycenter of `π '' {k, …, n}`. -/
theorem orderEmbOfFin_simplexFlag (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlag.{u} π).orderEmbOfFin (card_simplexFlag π) k = simplexFlagVertex π k :=
  orderEmbOfFin_flagSimplex _ _ π k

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
`n`-simplex whose vertices are the barycenters `simplexFlagVertex π k` of the faces
`π '' {k, …, n}`, `k = 0, …, n`. -/
def simplexFlagCell (π : Equiv.Perm (Fin (n + 1))) :
    RealizationCell (simplex.{u} n).subdivision.triangulation.K n :=
  ⟨⟨simplexFlag π, simplexFlag_mem_triangulation_K π⟩, card_simplexFlag π⟩

/-- The vertex set of the cell of a flag is `simplexFlag π`. -/
@[simp]
theorem simplexFlagCell_val (π : Equiv.Perm (Fin (n + 1))) :
    (simplexFlagCell.{u} π).val.val = simplexFlag π :=
  (rfl)

/-- The `k`-th vertex of the cell of a flag, in increasing order, is `simplexFlagVertex π k`, the
barycenter of `π '' {k, …, n}`. -/
@[simp]
theorem vertexEmbedding_simplexFlagCell (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlagCell.{u} π).vertexEmbedding k = simplexFlagVertex π k :=
  (congrFun (RealizationCell.coe_vertexEmbedding _) k).trans (orderEmbOfFin_simplexFlag π k)

end PLCell

end SymplecticGeometry

end
