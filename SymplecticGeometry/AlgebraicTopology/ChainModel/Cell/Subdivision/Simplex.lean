/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import SymplecticGeometry.Data.Finset.Flag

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

That every top simplex is a flag rests on a statement about finite sets, proved in
`SymplecticGeometry.Data.Finset.Flag` (`Finset.exists_equiv_map_Ici_eq_of_strictAnti`): a strictly
decreasing sequence of `n + 1` nonempty subsets of a type with `n + 1` elements is the sequence
of the images of the final segments `{k, …, n}` under an equivalence.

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

/-- The **face of a flag** of the standard `n`-simplex: for a permutation `π` of `Fin (n + 1)`
and `k : Fin (n + 1)`, the face spanned by the vertices `π k, …, π n`, read in
`ULift (Fin (n + 1))`. -/
def simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Face (simplex.{u} n).triangulation.K :=
  ⟨(Finset.Ici k).map (π.trans Equiv.ulift.symm).toEmbedding,
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.nonempty_Ici.map)⟩

theorem simplexFlagFace_val (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlagFace.{u} π k).val = (Finset.Ici k).map (π.trans Equiv.ulift.symm).toEmbedding :=
  (rfl)

/-- A vertex of the standard simplex lies in the face `π '' {k, …, n}` exactly when `π` sends to
it an index at least `k`. -/
@[simp]
theorem mem_simplexFlagFace_iff {π : Equiv.Perm (Fin (n + 1))} {k : Fin (n + 1)}
    {i : ULift.{u} (Fin (n + 1))} : i ∈ (simplexFlagFace.{u} π k).val ↔ k ≤ π.symm i.down := by
  rw [simplexFlagFace_val, Finset.mem_map_equiv, Finset.mem_Ici, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.ulift_apply]

/-- The face `π '' {k, …, n}` has `n + 1 - k` vertices. -/
theorem card_simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlagFace.{u} π k).val.card = n + 1 - k := by
  rw [simplexFlagFace_val, Finset.card_map, Fin.card_Ici]

/-- The faces of a flag decrease: `π '' {l, …, n} ⊆ π '' {k, …, n}` for `k ≤ l`. -/
theorem antitone_simplexFlagFace (π : Equiv.Perm (Fin (n + 1))) :
    Antitone (simplexFlagFace.{u} π) := fun _ _ hkl => face_le_iff.mpr fun _ hi =>
  mem_simplexFlagFace_iff.mpr (hkl.trans (mem_simplexFlagFace_iff.mp hi))

/-- The faces of a flag are distinct. -/
theorem simplexFlagFace_injective (π : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (simplexFlagFace.{u} π) := fun k l h => by
  have := congrArg (fun σ : Face (simplex.{u} n).triangulation.K => σ.val.card) h
  simp only [card_simplexFlagFace] at this
  exact Fin.ext (by omega)

/-- The **vertex of a flag** of the subdivided standard simplex: the vertex of
`(simplex n).subdivision` at the barycenter of the face `π '' {k, …, n}`. -/
def simplexFlagVertex (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplex.{u} n).subdivision.triangulation.ι :=
  (simplex.{u} n).subdivisionVertexEquiv.symm (simplexFlagFace π k)

theorem simplexFlagVertex_def (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    simplexFlagVertex.{u} π k = (simplex.{u} n).subdivisionVertexEquiv.symm (simplexFlagFace π k) :=
  (rfl)

/-- The face of the vertex `simplexFlagVertex π k` is `π '' {k, …, n}`. -/
@[simp]
theorem subdivisionVertexEquiv_simplexFlagVertex (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (simplex.{u} n).subdivisionVertexEquiv (simplexFlagVertex π k) = simplexFlagFace π k := by
  rw [simplexFlagVertex_def, Equiv.apply_symm_apply]

/-- The vertices of a flag are distinct. -/
theorem simplexFlagVertex_injective (π : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (simplexFlagVertex.{u} π) :=
  (simplex.{u} n).subdivisionVertexEquiv.symm.injective.comp (simplexFlagFace_injective π)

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
`(simplex n).subdivision` at the barycenters of the faces `π '' {k, …, n}`, `k = 0, …, n`. -/
def simplexFlag (π : Equiv.Perm (Fin (n + 1))) :
    Finset (simplex.{u} n).subdivision.triangulation.ι :=
  Finset.univ.map ⟨simplexFlagVertex π, simplexFlagVertex_injective π⟩

/-- The vertices of `simplexFlag π` are the vertices `simplexFlagVertex π k`. -/
@[simp]
theorem mem_simplexFlag_iff {π : Equiv.Perm (Fin (n + 1))}
    {v : (simplex.{u} n).subdivision.triangulation.ι} :
    v ∈ simplexFlag π ↔ ∃ k, simplexFlagVertex π k = v := by
  simp [simplexFlag]

/-- The simplex of a flag has `n + 1` vertices. -/
@[simp]
theorem card_simplexFlag (π : Equiv.Perm (Fin (n + 1))) : (simplexFlag.{u} π).card = n + 1 := by
  rw [simplexFlag, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The simplex of a flag is a simplex of the subdivided standard simplex: its faces form a
chain. -/
theorem simplexFlag_mem_triangulation_K (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π ∈ (simplex.{u} n).subdivision.triangulation.K := by
  rw [mem_subdivision_triangulation_K_iff]
  refine ⟨⟨_, mem_simplexFlag_iff.mpr ⟨0, rfl⟩⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
  obtain ⟨k, rfl⟩ := mem_simplexFlag_iff.mp hv
  obtain ⟨l, rfl⟩ := mem_simplexFlag_iff.mp hw
  rw [subdivisionVertexEquiv_simplexFlagVertex, subdivisionVertexEquiv_simplexFlagVertex]
  exact (le_total k l).symm.imp (antitone_simplexFlagFace π ·) (antitone_simplexFlagFace π ·)

/-- **The simplex of a flag is a top simplex.** `simplexFlag π` is a face of the subcomplex of the
top stratum of the subdivided standard simplex, which is the stratum subcomplex of the top stratum
for `(simplex n).subdivisionRetriangulation` (`PLCell.subdivision_subcomplex`). -/
theorem simplexFlag_mem_subcomplex (π : Equiv.Perm (Fin (n + 1))) :
    simplexFlag.{u} π ∈ (simplex.{u} n).subdivision.subcomplex ⊤ := by
  refine (simplex.{u} n).mem_subdivision_subcomplex_iff.mpr
    ⟨simplexFlag_mem_triangulation_K π, fun v _ => ?_⟩
  rw [simplex_subcomplex, PreAbstractSimplicialComplex.mem_simplex]
  exact ⟨((simplex.{u} n).subdivisionVertexEquiv v).property, fun x _ => by
    rw [coe_top_simplex]
    exact Finset.mem_univ (α := ULift.{u} (Fin (n + 1))) x⟩

/-- The vertices of a flag are strictly increasing in the order of the vertices of the
subdivision: the larger the face, the earlier its barycenter. -/
theorem strictMono_simplexFlagVertex (π : Equiv.Perm (Fin (n + 1))) :
    StrictMono (simplexFlagVertex.{u} π) :=
  strictMonoOn_univ.mp <| (simplex.{u} n).strictMonoOn_of_subdivisionRank_eq
    (r := fun k : Fin (n + 1) => n - k.val)
    (fun k _ l _ hkl => show n - l.val < n - k.val by
      have := Fin.lt_def.mp hkl
      have := l.isLt
      omega)
    (fun k _ => by
      rw [simplexFlagVertex_def, subdivisionRank_symm_apply, card_simplexFlagFace]
      omega)
    (simplexFlag_mem_triangulation_K π) fun k _ => mem_simplexFlag_iff.mpr ⟨k, rfl⟩

/-- The `k`-th vertex of `simplexFlag π` in increasing order is `simplexFlagVertex π k`, the
barycenter of `π '' {k, …, n}`. -/
theorem orderEmbOfFin_simplexFlag (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    (simplexFlag.{u} π).orderEmbOfFin (card_simplexFlag π) k = simplexFlagVertex π k :=
  congrFun (Finset.orderEmbOfFin_unique (card_simplexFlag π)
    (fun k => mem_simplexFlag_iff.mpr ⟨k, rfl⟩) (strictMono_simplexFlagVertex π)).symm k

/-- **Distinct permutations give distinct top simplices.** -/
theorem simplexFlag_injective : Function.Injective (simplexFlag.{u} (n := n)) := by
  intro π π' h
  have hv : ∀ k, simplexFlagFace.{u} π k = simplexFlagFace π' k := fun k => by
    rw [← subdivisionVertexEquiv_simplexFlagVertex, ← subdivisionVertexEquiv_simplexFlagVertex,
      ← orderEmbOfFin_simplexFlag, ← orderEmbOfFin_simplexFlag]
    simp_rw [h]
  have hs : π.symm = π'.symm := Equiv.ext fun i => by
    have hi := fun k => congrArg (fun σ : Face (simplex.{u} n).triangulation.K =>
      ULift.up.{u} i ∈ σ.val) (hv k)
    simp only [mem_simplexFlagFace_iff, eq_iff_iff] at hi
    exact le_antisymm ((hi _).mp le_rfl) ((hi _).mpr le_rfl)
  exact Equiv.symm_bijective.injective hs

/-- **Every top simplex is the simplex of a flag.** A face of the subcomplex of the top stratum of
the subdivided standard simplex with `n + 1` vertices is `simplexFlag π` for some permutation
`π`. -/
theorem exists_simplexFlag_eq {σ : Finset (simplex.{u} n).subdivision.triangulation.ι}
    (hσ : σ ∈ (simplex.{u} n).subdivision.subcomplex ⊤) (hσc : σ.card = n + 1) :
    ∃ π, simplexFlag π = σ := by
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
  have hv : ∀ k, simplexFlagVertex (e.trans Equiv.ulift) k = v k := fun k => by
    rw [simplexFlagVertex_def, Equiv.symm_apply_eq]
    refine Subtype.ext ((simplexFlagFace_val _ k).trans ?_)
    rw [he k, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  refine ⟨e.trans Equiv.ulift, Finset.ext fun w => ?_⟩
  rw [mem_simplexFlag_iff]
  simp_rw [hv]
  rw [← Finset.mem_coe, ← σ.range_orderEmbOfFin hσc]
  rfl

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
