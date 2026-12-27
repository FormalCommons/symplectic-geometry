/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Barycenter

/-!
# The flags of a simplex of a cell in its subdivision

Let `c` be an `m`-cell of the triangulating complex of a cell `X`, with vertices
`c.vertexEmbedding 0 < ⋯ < c.vertexEmbedding m`. A permutation `π : Equiv.Perm (Fin (m + 1))`
gives the flag of faces of `c` spanned by the vertices `c.vertexEmbedding (π j)` with `j ≥ k`,
`k = 0, …, m` (`SymplecticGeometry.PLCell.flagFace c π k`), and so the set of `m + 1` vertices
of the subdivision `X.subdivision` at their barycenters (`SymplecticGeometry.PLCell.flag c π`).
These faces form a chain, so this set is an `m`-cell `SymplecticGeometry.PLCell.flagCell c π` of
the triangulating complex of `X.subdivision`.

The vertices of the subdivision are ordered by the order dual of a linear extension of inclusion
of faces, so along `flag c π` the barycenter of the largest face comes first: the `k`-th vertex
of `flagCell c π` in increasing order is the barycenter of `flagFace c π k`
(`SymplecticGeometry.PLCell.vertexEmbedding_flagCell`). As a point of the coordinate space of the
triangulation of `X`, this barycenter has the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k`, pushed forward along the vertices of `c`
(`SymplecticGeometry.PLCell.flagVertex_val`). So `flagCell c π` is the simplex of the barycentric
subdivision of `c` that Tau Ceti's `TauCeti.singularSubdivisionX` attaches to `π`.

## Main definitions

* `SymplecticGeometry.PLCell.flagFace c π k`: the face of `c` spanned by the vertices
  `c.vertexEmbedding (π j)`, `k ≤ j`.
* `SymplecticGeometry.PLCell.flagVertex c π k`: the vertex of `X.subdivision` at its barycenter.
* `SymplecticGeometry.PLCell.flag c π`: the set of these vertices for `k = 0, …, m`.
* `SymplecticGeometry.PLCell.flagCell c π`: the `m`-cell of the triangulating complex of
  `X.subdivision` with vertex set `flag c π`.

## Main results

* `SymplecticGeometry.PLCell.flag_mem_triangulation_K`, `SymplecticGeometry.PLCell.card_flag`:
  `flag c π` is a simplex of the subdivision with `m + 1` vertices.
* `SymplecticGeometry.PLCell.flag_injective`: distinct permutations give distinct simplices.
* `SymplecticGeometry.PLCell.vertexEmbedding_flagCell`: the `k`-th vertex of `flagCell c π` in
  increasing order is `flagVertex c π k`.
* `SymplecticGeometry.PLCell.flagVertex_val`: the coordinates of `flagVertex c π k` are the
  weights of `TauCeti.BarycentricSubdivision.vertex π k` pushed forward along `c.vertexEmbedding`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the barycentric
  subdivision of simplices in the proof of Proposition 2.21.
-/

public section

noncomputable section

open AbstractSimplicialComplex TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}} {m : ℕ}

/-- The **face of a flag** of an `m`-cell `c` of the triangulating complex of a cell: for a
permutation `π` of `Fin (m + 1)` and `k : Fin (m + 1)`, the face of `c` spanned by its vertices
`c.vertexEmbedding (π j)` for `k ≤ j`. -/
def flagFace (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : Face X.triangulation.K :=
  ⟨(Finset.Ici k).map (π.toEmbedding.trans c.vertexEmbedding),
    X.triangulation.K.isRelLowerSet_faces.mem_of_le c.val.property
      (fun _ hi => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
        exact c.vertexEmbedding_mem _)
      Finset.nonempty_Ici.map⟩

theorem flagFace_val (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) :
    (flagFace c π k).val = (Finset.Ici k).map (π.toEmbedding.trans c.vertexEmbedding) :=
  (rfl)

/-- The vertex `c.vertexEmbedding j` of `c` lies in the face of the flag at `k` exactly when
`π` sends to `j` an index at least `k`. -/
@[simp]
theorem vertexEmbedding_mem_flagFace_iff {c : RealizationCell X.triangulation.K m}
    {π : Equiv.Perm (Fin (m + 1))} {k j : Fin (m + 1)} :
    c.vertexEmbedding j ∈ (flagFace c π k).val ↔ k ≤ π.symm j := by
  rw [flagFace_val, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, hij⟩
    rw [← c.vertexEmbedding.injective hij]
    simpa using hi
  · exact fun h => ⟨π.symm j, Finset.mem_Ici.mpr h, by simp⟩

/-- The faces of a flag of `c` are faces of `c`. -/
theorem flagFace_val_subset (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) : (flagFace c π k).val ⊆ c.val.val := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
  exact c.vertexEmbedding_mem _

/-- The face of the flag of `c` at `k` has `m + 1 - k` vertices. -/
theorem card_flagFace (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : (flagFace c π k).val.card = m + 1 - k := by
  rw [flagFace_val, Finset.card_map, Fin.card_Ici]

/-- The faces of a flag decrease. -/
theorem antitone_flagFace (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) : Antitone (flagFace c π) := fun k l hkl =>
  face_le_iff.mpr fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Ici.mpr (hkl.trans (Finset.mem_Ici.mp hj)), rfl⟩

/-- The faces of a flag are distinct. -/
theorem flagFace_injective (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) : Function.Injective (flagFace c π) := fun k l h => by
  have := congrArg (fun σ : Face X.triangulation.K => σ.val.card) h
  simp only [card_flagFace] at this
  exact Fin.ext (by omega)

/-- The **vertex of a flag** of `c` in the subdivision: the vertex of `X.subdivision` at the
barycenter of the face `flagFace c π k`. -/
def flagVertex (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : X.subdivision.triangulation.ι :=
  X.subdivisionVertexEquiv.symm (flagFace c π k)

theorem flagVertex_def (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) : flagVertex c π k = X.subdivisionVertexEquiv.symm (flagFace c π k) :=
  (rfl)

/-- The face of the vertex `flagVertex c π k` is `flagFace c π k`. -/
@[simp]
theorem subdivisionVertexEquiv_flagVertex (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    X.subdivisionVertexEquiv (flagVertex c π k) = flagFace c π k := by
  rw [flagVertex_def, Equiv.apply_symm_apply]

/-- The vertices of a flag are distinct. -/
theorem flagVertex_injective (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) : Function.Injective (flagVertex c π) :=
  X.subdivisionVertexEquiv.symm.injective.comp (flagFace_injective c π)

/-- **The coordinates of a vertex of a flag.** The vertex `flagVertex c π k`, as a point of the
coordinate space of the triangulation of `X`, has the weights of Tau Ceti's
`TauCeti.BarycentricSubdivision.vertex π k` pushed forward along the vertices of `c`. -/
theorem flagVertex_val (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) :
    Geometry.SimplicialComplex.Vertex.val (flagVertex c π k) =
      ⇑((TauCeti.BarycentricSubdivision.vertex π k).map c.vertexEmbedding).weights := by
  classical
  funext i
  rw [flagVertex_def, subdivisionVertexEquiv_symm_apply_val, coordFaceBarycenter_apply,
    TauCeti.BarycentricSubdivision.vertex_def, Convexity.StdSimplex.map_subBarycenter,
    Convexity.StdSimplex.weights_subBarycenter, Finset.map_map, ← flagFace_val]
  simp [Finsupp.single_apply]

/-- The **simplex of a flag** of `c` in the subdivision: the set of the vertices of
`X.subdivision` at the barycenters of the faces `flagFace c π k`, `k = 0, …, m`. -/
def flag (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1))) :
    Finset X.subdivision.triangulation.ι :=
  Finset.univ.map ⟨flagVertex c π, flagVertex_injective c π⟩

/-- The vertices of `flag c π` are the vertices `flagVertex c π k`. -/
@[simp]
theorem mem_flag_iff {c : RealizationCell X.triangulation.K m} {π : Equiv.Perm (Fin (m + 1))}
    {v : X.subdivision.triangulation.ι} : v ∈ flag c π ↔ ∃ k, flagVertex c π k = v := by
  simp [flag]

/-- The simplex of a flag has `m + 1` vertices. -/
@[simp]
theorem card_flag (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1))) :
    (flag c π).card = m + 1 := by
  rw [flag, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The simplex of a flag is a simplex of the subdivision: its faces form a chain. -/
theorem flag_mem_triangulation_K (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) : flag c π ∈ X.subdivision.triangulation.K := by
  rw [mem_subdivision_triangulation_K_iff]
  refine ⟨⟨_, mem_flag_iff.mpr ⟨0, rfl⟩⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
  obtain ⟨k, rfl⟩ := mem_flag_iff.mp hv
  obtain ⟨l, rfl⟩ := mem_flag_iff.mp hw
  rw [subdivisionVertexEquiv_flagVertex, subdivisionVertexEquiv_flagVertex]
  exact (le_total k l).symm.imp (antitone_flagFace c π ·) (antitone_flagFace c π ·)

/-- The vertices of a flag are strictly increasing in the order of the vertices of the
subdivision: the larger the face, the earlier its barycenter. -/
theorem strictMono_flagVertex (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) : StrictMono (flagVertex c π) :=
  strictMonoOn_univ.mp <| X.strictMonoOn_of_subdivisionRank_eq
    (r := fun k : Fin (m + 1) => m - k.val)
    (fun k _ l _ hkl => show m - l.val < m - k.val by
      have := Fin.lt_def.mp hkl
      have := l.isLt
      omega)
    (fun k _ => by
      rw [flagVertex_def, subdivisionRank_symm_apply, card_flagFace]
      omega)
    (flag_mem_triangulation_K c π) fun k _ => mem_flag_iff.mpr ⟨k, rfl⟩

/-- The `k`-th vertex of `flag c π` in increasing order is `flagVertex c π k`. -/
theorem orderEmbOfFin_flag (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    (flag c π).orderEmbOfFin (card_flag c π) k = flagVertex c π k :=
  congrFun (Finset.orderEmbOfFin_unique (card_flag c π)
    (fun k => mem_flag_iff.mpr ⟨k, rfl⟩) (strictMono_flagVertex c π)).symm k

/-- **Distinct permutations give distinct simplices of flags** of `c`. -/
theorem flag_injective (c : RealizationCell X.triangulation.K m) : Function.Injective (flag c) := by
  intro π π' h
  have hv : ∀ k, flagFace c π k = flagFace c π' k := fun k => by
    rw [← subdivisionVertexEquiv_flagVertex, ← subdivisionVertexEquiv_flagVertex,
      ← orderEmbOfFin_flag, ← orderEmbOfFin_flag]
    simp_rw [h]
  have hs : π.symm = π'.symm := Equiv.ext fun j => by
    have hj := fun k => congrArg (fun σ : Face X.triangulation.K =>
      c.vertexEmbedding j ∈ σ.val) (hv k)
    simp only [vertexEmbedding_mem_flagFace_iff, eq_iff_iff] at hj
    exact le_antisymm ((hj _).mp le_rfl) ((hj _).mpr le_rfl)
  exact Equiv.symm_bijective.injective hs

/-- The **cell of a flag** of `c`: the `m`-cell of the triangulating complex of `X.subdivision`
whose vertices are the barycenters `flagVertex c π k` of the faces `flagFace c π k`,
`k = 0, …, m`. -/
def flagCell (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1))) :
    RealizationCell X.subdivision.triangulation.K m :=
  ⟨⟨flag c π, flag_mem_triangulation_K c π⟩, card_flag c π⟩

/-- The vertex set of the cell of a flag is `flag c π`. -/
@[simp]
theorem flagCell_val (c : RealizationCell X.triangulation.K m) (π : Equiv.Perm (Fin (m + 1))) :
    (flagCell c π).val.val = flag c π :=
  (rfl)

/-- The `k`-th vertex of the cell of a flag, in increasing order, is `flagVertex c π k`. -/
@[simp]
theorem vertexEmbedding_flagCell (c : RealizationCell X.triangulation.K m)
    (π : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) :
    (flagCell c π).vertexEmbedding k = flagVertex c π k :=
  (congrFun (RealizationCell.coe_vertexEmbedding _) k).trans (orderEmbOfFin_flag c π k)

end PLCell

end SymplecticGeometry

end
