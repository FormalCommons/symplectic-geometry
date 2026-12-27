/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Basic
import SymplecticGeometry.Data.Finset.Flag

/-!
# The flag simplices of a subdivided cell

Let `X` be a cell and `σ` a simplex of its triangulating complex with `d + 1` vertices, listed in
increasing order by `σ.orderEmbOfFin`. A permutation `π : Equiv.Perm (Fin (d + 1))` gives the flag
of faces of `σ` spanned by the vertices of indices `π k, …, π d`, `k = 0, …, d`
(`SymplecticGeometry.PLCell.flagFace`), and so the set of `d + 1` vertices of the subdivision
`X.subdivision` at their barycenters, the **flag simplex** of `(σ, π)`
(`SymplecticGeometry.PLCell.flagSimplex`). It is a simplex of the subdivision, and it lies in the
subcomplex of a stratum `s` of the subdivision exactly when `σ` lies in the subcomplex of `s`
of `X`.

The vertices of the subdivision are ordered by the order dual of a linear extension of inclusion
of faces, so along a flag simplex the barycenter of the largest face, `σ` itself, comes first: its
`k`-th vertex in increasing order is the barycenter of the `k`-th face of the flag
(`SymplecticGeometry.PLCell.orderEmbOfFin_flagSimplex`). From this, the pair `(σ, π)` can be read
off its flag simplex (`SymplecticGeometry.PLCell.flagSimplex_inj`), and every face with
`X.dim s + 1` vertices of the subcomplex of a stratum `s` of the subdivision is the flag simplex of
a top simplex `σ` of the subcomplex of `s` of `X` and a permutation
(`SymplecticGeometry.PLCell.exists_flagSimplex_eq`): the faces of its vertices strictly
decrease, and pulled back along `σ.orderEmbOfFin` they are the images of the final segments of
`Fin (X.dim s + 1)` under a permutation (`Finset.exists_equiv_map_Ici_eq_of_strictAnti`).

`SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.Simplex` reads these results
off for the top simplex of the standard simplex (`SymplecticGeometry.PLCell.simplexFlag`).

## Main definitions

* `SymplecticGeometry.PLCell.flagFace hσ hσc π k`: the face of `σ` spanned by its vertices of
  indices `π k, …, π d`.
* `SymplecticGeometry.PLCell.flagVertex hσ hσc π k`: the vertex of the subdivision at its
  barycenter.
* `SymplecticGeometry.PLCell.flagSimplex hσ hσc π`: the set of these vertices for
  `k = 0, …, d`.

## Main results

* `SymplecticGeometry.PLCell.flagSimplex_mem_subdivision_subcomplex_iff` and
  `SymplecticGeometry.PLCell.card_flagSimplex`: the flag simplex lies in the subcomplex of a
  stratum `s` of the subdivision exactly when `σ` lies in that of `X`, and has `d + 1` vertices.
* `SymplecticGeometry.PLCell.orderEmbOfFin_flagSimplex`: its `k`-th vertex in increasing order is
  `flagVertex hσ hσc π k`.
* `SymplecticGeometry.PLCell.flagSimplex_inj`: distinct pairs `(σ, π)` give distinct flag
  simplices.
* `SymplecticGeometry.PLCell.exists_flagSimplex_eq`: every face with `X.dim s + 1` vertices of the
  subcomplex of a stratum `s` of the subdivision is a flag simplex; more generally
  (`SymplecticGeometry.PLCell.exists_flagSimplex_eq_of_card_le`), so is every simplex of the
  subdivision with `d + 1` vertices whose vertices are barycenters of faces with at most `d + 1`
  vertices.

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

variable {X : PLCell.{u}} {d : ℕ} {σ : Finset X.triangulation.ι}

/-! ### The faces of a flag -/

/-- The **face of a flag** of a simplex `σ` of the triangulating complex of a cell, with `d + 1`
vertices: for a permutation `π` of `Fin (d + 1)` and `k : Fin (d + 1)`, the face of `σ` spanned
by its vertices of indices `π k, …, π d` in increasing order. -/
def flagFace (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 1)) : Face X.triangulation.K :=
  ⟨(Finset.Ici k).map (π.toEmbedding.trans (σ.orderEmbOfFin hσc).toEmbedding),
    X.triangulation.K.isRelLowerSet_faces.mem_of_le hσ
      (fun _ hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
        exact σ.orderEmbOfFin_mem hσc _)
      Finset.nonempty_Ici.map⟩

theorem flagFace_val (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (flagFace hσ hσc π k).val =
      (Finset.Ici k).map (π.toEmbedding.trans (σ.orderEmbOfFin hσc).toEmbedding) :=
  (rfl)

/-- The face `flagFace hσ hσc π k` lies in `σ`. -/
theorem flagFace_subset (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) : (flagFace hσ hσc π k).val ⊆ σ :=
  fun _ hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ((flagFace_val hσ hσc π k).symm ▸ hx)
    exact σ.orderEmbOfFin_mem hσc _

/-- The vertex of `σ` of index `i` lies in the face `flagFace hσ hσc π k` exactly when
`k ≤ π⁻¹ i`. -/
@[simp]
theorem orderEmbOfFin_mem_flagFace_iff {hσ : σ ∈ X.triangulation.K} {hσc : σ.card = d + 1}
    {π : Equiv.Perm (Fin (d + 1))} {k i : Fin (d + 1)} :
    σ.orderEmbOfFin hσc i ∈ (flagFace hσ hσc π k).val ↔ k ≤ π.symm i := by
  simp [flagFace_val, ← Equiv.eq_symm_apply]

/-- The face `flagFace hσ hσc π k` has `d + 1 - k` vertices. -/
theorem card_flagFace (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (flagFace hσ hσc π k).val.card = d + 1 - k := by
  rw [flagFace_val, Finset.card_map, Fin.card_Ici]

/-- The first face of a flag of `σ` is `σ` itself. -/
@[simp]
theorem flagFace_zero_val (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : (flagFace hσ hσc π 0).val = σ :=
  Finset.eq_of_subset_of_card_le (flagFace_subset hσ hσc π 0)
    (by rw [card_flagFace, hσc, Fin.val_zero, Nat.sub_zero])

/-- The faces of a flag decrease. -/
theorem antitone_flagFace (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : Antitone (flagFace hσ hσc π) := fun _ _ hkl =>
  face_le_iff.mpr <| by
    rw [flagFace_val, flagFace_val]
    exact Finset.map_subset_map.mpr (Finset.Ici_subset_Ici.mpr hkl)

/-- The faces of a flag are distinct. -/
theorem flagFace_injective (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : Function.Injective (flagFace hσ hσc π) := fun k l h => by
  have := congrArg (fun τ : Face X.triangulation.K => τ.val.card) h
  simp only [card_flagFace] at this
  exact Fin.ext (by omega)

/-! ### The vertices and the simplex of a flag -/

/-- The **vertex of a flag** of the subdivision of a cell: the vertex of `X.subdivision` at the
barycenter of the face `flagFace hσ hσc π k`. -/
def flagVertex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) : X.subdivision.triangulation.ι :=
  X.subdivisionVertexEquiv.symm (flagFace hσ hσc π k)

theorem flagVertex_def (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    flagVertex hσ hσc π k = X.subdivisionVertexEquiv.symm (flagFace hσ hσc π k) :=
  (rfl)

/-- The face of the vertex `flagVertex hσ hσc π k` is `flagFace hσ hσc π k`. -/
@[simp]
theorem subdivisionVertexEquiv_flagVertex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    X.subdivisionVertexEquiv (flagVertex hσ hσc π k) = flagFace hσ hσc π k := by
  rw [flagVertex_def, Equiv.apply_symm_apply]

/-- The vertices of a flag are distinct. -/
theorem flagVertex_injective (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : Function.Injective (flagVertex hσ hσc π) :=
  X.subdivisionVertexEquiv.symm.injective.comp (flagFace_injective hσ hσc π)

/-- The **flag simplex** of a simplex `σ` with `d + 1` vertices of the triangulating complex of a
cell and a permutation `π` of `Fin (d + 1)`: the set of the vertices of `X.subdivision` at the
barycenters of the faces `flagFace hσ hσc π k`, `k = 0, …, d`. -/
def flagSimplex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : Finset X.subdivision.triangulation.ι :=
  Finset.univ.map ⟨flagVertex hσ hσc π, flagVertex_injective hσ hσc π⟩

/-- The vertices of the flag simplex are the vertices `flagVertex hσ hσc π k`. -/
@[simp]
theorem mem_flagSimplex_iff {hσ : σ ∈ X.triangulation.K} {hσc : σ.card = d + 1}
    {π : Equiv.Perm (Fin (d + 1))} {v : X.subdivision.triangulation.ι} :
    v ∈ flagSimplex hσ hσc π ↔ ∃ k, flagVertex hσ hσc π k = v := by
  simp [flagSimplex]

/-- The flag simplex has `d + 1` vertices. -/
@[simp]
theorem card_flagSimplex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : (flagSimplex hσ hσc π).card = d + 1 := by
  rw [flagSimplex, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The flag simplex is a simplex of the subdivision: its faces form a chain. -/
theorem flagSimplex_mem_triangulation_K (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : flagSimplex hσ hσc π ∈ X.subdivision.triangulation.K := by
  rw [mem_subdivision_triangulation_K_iff]
  refine ⟨⟨_, mem_flagSimplex_iff.mpr ⟨0, rfl⟩⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ -
  obtain ⟨k, rfl⟩ := mem_flagSimplex_iff.mp hv
  obtain ⟨l, rfl⟩ := mem_flagSimplex_iff.mp hw
  rw [subdivisionVertexEquiv_flagVertex, subdivisionVertexEquiv_flagVertex]
  exact (le_total k l).symm.imp (antitone_flagFace hσ hσc π ·) (antitone_flagFace hσ hσc π ·)

/-- **The flag simplex lies in a stratum exactly when `σ` does.** The flag simplex of `(σ, π)`
lies in the subcomplex of a stratum `s` of the subdivision exactly when `σ` lies in the
subcomplex of `s` of `X`. -/
theorem flagSimplex_mem_subdivision_subcomplex_iff (hσ : σ ∈ X.triangulation.K)
    (hσc : σ.card = d + 1) (π : Equiv.Perm (Fin (d + 1))) {s : X.Idx} :
    flagSimplex hσ hσc π ∈ X.subdivision.subcomplex s ↔ σ ∈ X.subcomplex s := by
  rw [mem_subdivision_subcomplex_iff]
  refine ⟨fun h => ?_, fun h => ⟨flagSimplex_mem_triangulation_K hσ hσc π, fun v hv => ?_⟩⟩
  · simpa using h.2 _ (mem_flagSimplex_iff.mpr ⟨0, rfl⟩)
  · obtain ⟨k, rfl⟩ := mem_flagSimplex_iff.mp hv
    rw [subdivisionVertexEquiv_flagVertex]
    exact (X.subcomplex s).isRelLowerSet_faces.mem_of_le h (flagFace_subset hσ hσc π k)
      ((X.triangulation.K.isRelLowerSet_faces.prop_of_mem (flagFace hσ hσc π k).property))

/-- The vertices of a flag are strictly increasing in the order of the vertices of the
subdivision: the larger the face, the earlier its barycenter. -/
theorem strictMono_flagVertex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) : StrictMono (flagVertex hσ hσc π) :=
  strictMonoOn_univ.mp <| X.strictMonoOn_of_subdivisionRank_eq
    (r := fun k : Fin (d + 1) => d - k.val)
    (fun k _ l _ hkl => show d - l.val < d - k.val by
      have := Fin.lt_def.mp hkl
      have := l.isLt
      omega)
    (fun k _ => by
      rw [flagVertex_def, subdivisionRank_symm_apply, card_flagFace]
      omega)
    (flagSimplex_mem_triangulation_K hσ hσc π) fun k _ => mem_flagSimplex_iff.mpr ⟨k, rfl⟩

/-- The `k`-th vertex of the flag simplex in increasing order is `flagVertex hσ hσc π k`, the
barycenter of the `k`-th face of the flag; the barycenter of `σ` comes first. -/
theorem orderEmbOfFin_flagSimplex (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
    (π : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1)) :
    (flagSimplex hσ hσc π).orderEmbOfFin (card_flagSimplex hσ hσc π) k = flagVertex hσ hσc π k :=
  congrFun (Finset.orderEmbOfFin_unique (card_flagSimplex hσ hσc π)
    (fun k => mem_flagSimplex_iff.mpr ⟨k, rfl⟩) (strictMono_flagVertex hσ hσc π)).symm k

/-- **Distinct pairs give distinct flag simplices.** The flag simplices of `(σ, π)` and
`(σ', π')` agree exactly when `σ = σ'` and `π = π'`. -/
theorem flagSimplex_inj {σ' : Finset X.triangulation.ι} {hσ : σ ∈ X.triangulation.K}
    {hσc : σ.card = d + 1} {hσ' : σ' ∈ X.triangulation.K} {hσc' : σ'.card = d + 1}
    {π π' : Equiv.Perm (Fin (d + 1))} :
    flagSimplex hσ hσc π = flagSimplex hσ' hσc' π' ↔ σ = σ' ∧ π = π' := by
  refine ⟨fun h => ?_, ?_⟩
  · have hv : ∀ k, flagFace hσ hσc π k = flagFace hσ' hσc' π' k := fun k => by
      rw [← subdivisionVertexEquiv_flagVertex, ← subdivisionVertexEquiv_flagVertex,
        ← orderEmbOfFin_flagSimplex, ← orderEmbOfFin_flagSimplex]
      simp_rw [h]
    have hσσ' : σ = σ' := by
      rw [← flagFace_zero_val hσ hσc π, ← flagFace_zero_val hσ' hσc' π', hv]
    subst hσσ'
    refine ⟨rfl, Equiv.symm_bijective.injective (Equiv.ext fun i => ?_)⟩
    have hi := fun k => congrArg (fun τ : Face X.triangulation.K =>
      σ.orderEmbOfFin hσc i ∈ τ.val) (hv k)
    simp only [orderEmbOfFin_mem_flagFace_iff, eq_iff_iff] at hi
    exact le_antisymm ((hi _).mp le_rfl) ((hi _).mpr le_rfl)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **A simplex of the subdivision with small faces is a flag simplex.** A simplex `τ` with
`d + 1` vertices of the subdivision of a cell `X`, whose vertices are the barycenters of faces with
at most `d + 1` vertices, is the flag simplex of a face `σ` with `d + 1` vertices of the
triangulating complex of `X` and a permutation `π`. -/
theorem exists_flagSimplex_eq_of_card_le {τ : Finset X.subdivision.triangulation.ι}
    (hK : τ ∈ X.subdivision.triangulation.K) (hτc : τ.card = d + 1)
    (hle : ∀ v ∈ τ, (X.subdivisionVertexEquiv v).val.card ≤ d + 1) :
    ∃ (σ : Finset X.triangulation.ι) (hσ : σ ∈ X.triangulation.K) (hσc : σ.card = d + 1)
      (π : Equiv.Perm (Fin (d + 1))), flagSimplex hσ hσc π = τ := by
  classical
  let φ := X.subdivisionVertexEquiv
  let v := τ.orderEmbOfFin hτc
  -- The faces of the vertices of `τ`, in increasing order of the vertices, strictly decrease.
  have hF : StrictAnti fun k => φ (v k) := fun k l hkl =>
    X.strictAntiOn_subdivisionVertexEquiv hK (τ.orderEmbOfFin_mem hτc k)
      (τ.orderEmbOfFin_mem hτc l) (v.strictMono hkl)
  -- The face of the first vertex has `d + 1` vertices.
  set σ := (φ (v 0)).val
  have hσc : σ.card = d + 1 := by
    have := add_one_le_card_of_strictMono (hF.comp Fin.rev_strictAnti) (Fin.last _)
    simp only [Function.comp_apply, Fin.rev_last, Fin.val_last] at this
    exact le_antisymm (hle _ (τ.orderEmbOfFin_mem hτc 0)) this
  have hsub : ∀ k, (φ (v k)).val ⊆ σ := fun k =>
    face_le_iff.mp (hF.antitone (Fin.zero_le k))
  -- Pulled back along the vertices of `σ`, the faces are a flag of final segments.
  let e := σ.orderEmbOfFin hσc
  let G : Fin (d + 1) → Finset (Fin (d + 1)) := fun k =>
    (φ (v k)).val.preimage e e.injective.injOn
  have hG : ∀ k, (G k).map e.toEmbedding = (φ (v k)).val := fun k => by
    rw [Finset.map_eq_image, RelEmbedding.coe_toEmbedding]
    simp only [G]
    rw [Finset.image_preimage, Finset.filter_true_of_mem]
    intro x hx
    rw [Finset.range_orderEmbOfFin]
    exact hsub k hx
  obtain ⟨π, hπ⟩ := Finset.exists_equiv_map_Ici_eq_of_strictAnti (α := Fin (d + 1))
    (Fintype.card_fin _)
    (fun k l hkl => Finset.map_ssubset_map.mp (by
      rw [hG l, hG k]; exact face_lt_iff.mp (hF hkl)))
    (Finset.map_nonempty.mp (by
      rw [hG]; exact X.triangulation.K.isRelLowerSet_faces.prop_of_mem (φ (v _)).property))
  have hv : ∀ k, flagVertex (φ (v 0)).property hσc π k = v k := fun k => by
    rw [flagVertex_def, Equiv.symm_apply_eq]
    refine Subtype.ext ((flagFace_val _ hσc π k).trans ?_)
    rw [← hG k, hπ k, Finset.map_map]
  refine ⟨σ, (φ (v 0)).property, hσc, π, Finset.ext fun w => ?_⟩
  rw [mem_flagSimplex_iff]
  simp_rw [hv]
  rw [← Finset.mem_coe, ← τ.range_orderEmbOfFin hτc, Set.mem_range]

/-- **Every top simplex of a subdivided stratum is a flag simplex.** A face with `X.dim s + 1`
vertices of the subcomplex of a stratum `s` of the subdivision of a cell `X` is the flag simplex
of a face `σ` with `X.dim s + 1` vertices of the subcomplex of `s` of `X` and a permutation
`π`. -/
theorem exists_flagSimplex_eq {s : X.Idx} {τ : Finset X.subdivision.triangulation.ι}
    (hτ : τ ∈ X.subdivision.subcomplex s) (hτc : τ.card = X.dim s + 1) :
    ∃ (σ : Finset X.triangulation.ι) (hσs : σ ∈ X.subcomplex s) (hσc : σ.card = X.dim s + 1)
      (π : Equiv.Perm (Fin (X.dim s + 1))), flagSimplex (X.subcomplex_le s hσs) hσc π = τ := by
  obtain ⟨hK, hτs⟩ := X.mem_subdivision_subcomplex_iff.mp hτ
  obtain ⟨σ, hσ, hσc, π, rfl⟩ := exists_flagSimplex_eq_of_card_le hK hτc fun v hv =>
    (X.isPseudomanifold s).isPure.card_le (hτs v hv)
  exact ⟨σ, (flagSimplex_mem_subdivision_subcomplex_iff hσ hσc π).mp hτ, hσc, π, rfl⟩

end PLCell

end SymplecticGeometry

end
