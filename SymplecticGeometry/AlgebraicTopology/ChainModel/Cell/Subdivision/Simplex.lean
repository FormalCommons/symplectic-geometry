/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Flag
import SymplecticGeometry.Data.Finset.Flag

/-!
# The top simplices of the subdivided standard simplex

The standard `n`-simplex `PLCell.simplex n` has one `n`-cell in its triangulating complex, the
set of all its vertices `ULift (Fin (n + 1))` (`SymplecticGeometry.PLCell.simplexCell n`), whose
`k`-th vertex in increasing order is `ULift.up k`. A permutation `π : Equiv.Perm (Fin (n + 1))`
gives the flag of its faces `π '' {k, …, n}`, `k = 0, …, n`, and so the simplex
`SymplecticGeometry.PLCell.flag (simplexCell n) π` of the subdivision
`(PLCell.simplex n).subdivision`, as for any cell in `SymplecticGeometry.PLCell.flagFace` and
`SymplecticGeometry.PLCell.flag`. This file shows that these simplices are exactly the top
simplices of the subdivision, that is the faces with `n + 1` vertices of the subcomplex of its
top stratum. Distinct permutations give distinct simplices by
`SymplecticGeometry.PLCell.flag_injective`.

The coordinates of the vertex `flagVertex (simplexCell n) π k` are the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k`, read along `ULift.down`
(`SymplecticGeometry.PLCell.flagVertex_simplexCell_val`), which is how
`SymplecticGeometry.PLCell.simplexHomeomorphToTop` reads the points of the standard simplex.

That every top simplex is a flag rests on a statement about finite sets, proved in
`SymplecticGeometry.Data.Finset.Flag` (`Finset.exists_equiv_map_Ici_eq_of_strictAnti`): a strictly
decreasing sequence of `n + 1` nonempty subsets of a type with `n + 1` elements is the sequence
of the images of the final segments `{k, …, n}` under an equivalence.

## Main definitions

* `SymplecticGeometry.PLCell.simplexCell n`: the `n`-cell of the triangulating complex of the
  standard `n`-simplex with all its vertices.

## Main results

* `SymplecticGeometry.PLCell.vertexEmbedding_simplexCell`: its `k`-th vertex is `ULift.up k`.
* `SymplecticGeometry.PLCell.flagVertex_simplexCell_val`: the coordinates of the vertices of its
  flags are the weights of `TauCeti.BarycentricSubdivision.vertex π k`.
* `SymplecticGeometry.PLCell.flag_simplexCell_mem_subcomplex`: the simplex of a flag of
  `simplexCell n` is a face of the subcomplex of the top stratum of the subdivision.
* `SymplecticGeometry.PLCell.exists_flag_simplexCell_eq`: every face of the subcomplex of the top
  stratum of the subdivision with `n + 1` vertices is the simplex of such a flag.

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

/-- The **top cell of the standard `n`-simplex**: the `n`-cell of its triangulating complex whose
vertex set is all of `ULift (Fin (n + 1))`. -/
def simplexCell (n : ℕ) : RealizationCell (simplex.{u} n).triangulation.K n :=
  ⟨⟨(Finset.univ : Finset (ULift.{u} (Fin (n + 1)))),
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    (by simp : (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))).card = n + 1)⟩

/-- The vertex set of the top cell of the standard simplex is the set of all its vertices. -/
@[simp]
theorem simplexCell_val (n : ℕ) :
    (simplexCell.{u} n).val.val = (Finset.univ : Finset (ULift.{u} (Fin (n + 1)))) :=
  (rfl)

/-- The `k`-th vertex of the top cell of the standard simplex, in increasing order, is
`ULift.up k`. -/
@[simp]
theorem vertexEmbedding_simplexCell (k : Fin (n + 1)) :
    (simplexCell.{u} n).vertexEmbedding k = ULift.up k :=
  (congrFun (RealizationCell.coe_vertexEmbedding _) k).trans
    (congrFun (Finset.orderEmbOfFin_unique (simplexCell.{u} n).property
      (fun _ => Finset.mem_univ (α := ULift.{u} (Fin (n + 1))) _)
      fun _ _ h => ULift.down_lt.mp h).symm k)

/-- The face of a flag of the top cell of the standard simplex is the face spanned by the
vertices `π k, …, π n`, read in `ULift (Fin (n + 1))`. -/
theorem flagFace_simplexCell_val (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (flagFace (simplexCell.{u} n) π k).val =
      (Finset.Ici k).map (π.trans Equiv.ulift.symm).toEmbedding := by
  rw [flagFace_val]
  congr 1
  ext j
  simp

/-- **The coordinates of a vertex of a flag of the standard simplex.** The vertex
`flagVertex (simplexCell n) π k`, as a point of the coordinate space `ULift (Fin (n + 1)) → ℝ`,
has the weights of Tau Ceti's `TauCeti.BarycentricSubdivision.vertex π k` as coordinates, read
along `ULift.down`, as `simplexHomeomorphToTop` reads them. -/
theorem flagVertex_simplexCell_val (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Geometry.SimplicialComplex.Vertex.val (flagVertex (simplexCell.{u} n) π k) =
      fun i => (TauCeti.BarycentricSubdivision.vertex π k).weights i.down := by
  funext ⟨i⟩
  rw [flagVertex_val, Convexity.StdSimplex.weights_map]
  have h := Finsupp.mapDomain_apply_of_injective (simplexCell.{u} n).vertexEmbedding.injective
    (TauCeti.BarycentricSubdivision.vertex π k).weights i
  rwa [vertexEmbedding_simplexCell] at h

/-- **The simplex of a flag is a top simplex.** The simplex of a flag of the top cell of the
standard simplex is a face of the subcomplex of the top stratum of the subdivided standard
simplex, which is the stratum subcomplex of the top stratum for
`(simplex n).subdivisionRetriangulation` (`PLCell.subdivision_subcomplex`). -/
theorem flag_simplexCell_mem_subcomplex (π : Equiv.Perm (Fin (n + 1))) :
    flag (simplexCell.{u} n) π ∈ (simplex.{u} n).subdivision.subcomplex ⊤ := by
  refine (simplex.{u} n).mem_subdivision_subcomplex_iff.mpr
    ⟨flag_mem_triangulation_K _ π, fun v _ => ?_⟩
  rw [simplex_subcomplex, PreAbstractSimplicialComplex.mem_simplex]
  exact ⟨((simplex.{u} n).subdivisionVertexEquiv v).property, fun x _ => by
    rw [coe_top_simplex]
    exact Finset.mem_univ (α := ULift.{u} (Fin (n + 1))) x⟩

/-- **Every top simplex is the simplex of a flag.** A face of the subcomplex of the top stratum of
the subdivided standard simplex with `n + 1` vertices is the simplex `flag (simplexCell n) π` of a
flag of the top cell, for some permutation `π`. -/
theorem exists_flag_simplexCell_eq {σ : Finset (simplex.{u} n).subdivision.triangulation.ι}
    (hσ : σ ∈ (simplex.{u} n).subdivision.subcomplex ⊤) (hσc : σ.card = n + 1) :
    ∃ π, flag (simplexCell.{u} n) π = σ := by
  have hK := ((simplex.{u} n).mem_subdivision_subcomplex_iff.mp hσ).1
  let φ := (simplex.{u} n).subdivisionVertexEquiv
  let v := σ.orderEmbOfFin hσc
  -- The faces of the vertices of `σ`, in increasing order of the vertices, strictly decrease.
  have hF : StrictAnti fun k => ((φ (v k)).val : Finset (ULift.{u} (Fin (n + 1)))) :=
    fun k l hkl => face_lt_iff.mp ((simplex.{u} n).strictAntiOn_subdivisionVertexEquiv hK
      (σ.orderEmbOfFin_mem hσc k) (σ.orderEmbOfFin_mem hσc l) (v.strictMono hkl))
  obtain ⟨e, he⟩ := Finset.exists_equiv_map_Ici_eq_of_strictAnti (α := ULift.{u} (Fin (n + 1)))
    (by simp) hF
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp (φ (v (Fin.last n))).property)
  have hv : ∀ k, flagVertex (simplexCell.{u} n) (e.trans Equiv.ulift) k = v k := fun k => by
    rw [flagVertex_def, Equiv.symm_apply_eq]
    refine Subtype.ext ((flagFace_simplexCell_val _ k).trans ?_)
    rw [he k, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  refine ⟨e.trans Equiv.ulift, Finset.ext fun w => ?_⟩
  rw [mem_flag_iff]
  simp_rw [hv]
  rw [← Finset.mem_coe, ← σ.range_orderEmbOfFin hσc]
  rfl

end PLCell

end SymplecticGeometry

end
