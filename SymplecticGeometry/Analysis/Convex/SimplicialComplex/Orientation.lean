/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.Side
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent

/-!
# The chain induced on a subdivision by a top-dimensional chain

Let `K` and `L` be geometric simplicial complexes in a real normed space `E`, with linear orders
on their vertices, and `L` finite. An `(n + 1)`-chain `c` of the vertex scheme of `K`, in the
sense of Tau Ceti's ordered simplicial chains on `PreAbstractSimplicialComplex.addSingletons`
(as in `PreAbstractSimplicialComplex.IsCoherentOrientation`), induces an `(n + 1)`-chain
`Geometry.SimplicialComplex.subdivisionChain K L hL c` of the vertex scheme of `L`. Its
coefficient at an `(n + 1)`-simplex `t` of `L` is `c σ * simplexSign ℝ t σ`, where `σ` is an
`(n + 1)`-simplex of `K` whose convex hull contains that of `t`, and the sign
`SymplecticGeometry.simplexSign` compares the vertices of `t` and of `σ`, each enumerated in
increasing order. Where there is no such `σ`, the coefficient is `0`.

There is at most one such `σ`, by `Geometry.SimplicialComplex.eq_of_convexHull_subset_of_card_eq`,
so the coefficient is given by this formula for every such `σ`. When `L` subdivides `K` and `K`
is pure of dimension `n + 1`, there is one for every `t`
(`Geometry.SimplicialComplex.IsSubdivision.exists_convexHull_subset_card_eq`), so the new chain
has unit coefficients when `c` does: this is the first condition of a coherent orientation.

The boundary of the new chain is read off that of `c` at an `n`-simplex `τ` of `L` whose convex
hull lies in that of an `n`-simplex `ρ` of `K`. The cofacets of `τ` in `L` correspond one to one
to those of `ρ` in `K`, each lying in the convex hull of its partner
(`Geometry.SimplicialComplex.IsSubdivision.existsUnique_mem_cofacets_convexHull_subset` and
`Geometry.SimplicialComplex.IsSubdivision.exists_mem_cofacets_convexHull_subset`). For partners
`t ⊇ τ` and `σ ⊇ ρ`, the vertex of `t` off `τ` lies strictly on the same side of the affine span
of `ρ` as the vertex of `σ` off `ρ` (`AffineSubspace.sSameSide_of_mem_convexHull_insert`), so
`SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq` turns the term of `t` in the
boundary into the term of `σ`, times the sign of `τ` against `ρ`.

This is the orientation of a subdivision used in the proof of [Pardon2016], Lemma 8.7.4.

## Main definitions

* `Geometry.SimplicialComplex.subdivisionChain`: the induced chain.

## Main results

* `Geometry.SimplicialComplex.subdivisionChain_apply_of_convexHull_subset`: its coefficient at
  `t` for any `(n + 1)`-simplex `σ` of `K` whose convex hull contains that of `t`;
  `Geometry.SimplicialComplex.subdivisionChain_apply_of_forall_not_subset`: it is `0` where there
  is none.
* `Geometry.SimplicialComplex.isUnit_subdivisionChain_apply`: on a finite subdivision of a pure
  complex, its coefficients are units when those of `c` are.
* `Geometry.SimplicialComplex.boundary_subdivisionChain_apply_of_convexHull_subset`: its boundary
  at an `n`-simplex whose convex hull lies in that of an `n`-simplex `ρ` of `K` is the boundary of
  `c` at `ρ`, times the sign comparing the two.
* `Geometry.SimplicialComplex.affineIndependent_vertexEmbedding_of_realizationCell`: the vertices
  of a cell of the vertex scheme, read as points, are affinely independent.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex SymplecticGeometry

namespace Geometry.SimplicialComplex

/-- The vertices of a cell of the vertex scheme of a geometric complex `L`, read as points, form
a face of `L`. -/
theorem map_subtype_mem_faces_of_realizationCell {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {k : ℕ}
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k) :
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈ L.faces :=
  mem_vertexScheme_iff.1 (addSingletons_le_iff.2 le_rfl t.val.property)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K L : SimplicialComplex ℝ E)
  [LinearOrder K.vertices] [LinearOrder L.vertices] {n : ℕ}

open scoped Classical in
/-- The `(n + 1)`-chain of the vertex scheme of a finite geometric complex `L` induced by an
`(n + 1)`-chain `c` of the vertex scheme of a geometric complex `K`. Its coefficient at an
`(n + 1)`-simplex `t` of `L` is `c σ` times the sign comparing the vertices of `t` with those of
`σ`, each in increasing order, for an `(n + 1)`-simplex `σ` of `K` whose convex hull contains that
of `t`; it is `0` if there is no such `σ`. When `L` subdivides `K` and `K` is pure of dimension
`n + 1`, this `σ` exists and is unique. -/
noncomputable def subdivisionChain (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)) :
    TauCeti.OrderedSimplicialChain
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1) :=
  haveI : Finite L.vertices := (finite_vertices hL).to_subtype
  Finsupp.equivFunOnFinite.symm fun t =>
    if h : ∃ σ : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
        convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) then
      c h.choose * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
        (fun i => (h.choose.vertexEmbedding i : E))
    else 0

open scoped Classical in
/-- The coefficient of `subdivisionChain K L hL c` at an `(n + 1)`-simplex `t` of `L`, as the
definition gives it. -/
theorem subdivisionChain_def (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    subdivisionChain K L hL c t =
      if h : ∃ σ : RealizationCell
          (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
          convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
            convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) then
        c h.choose * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
          (fun i => (h.choose.vertexEmbedding i : E))
      else 0 := (rfl)

variable {K L}

/-- **The coefficients of the induced chain.** The coefficient of `subdivisionChain K L hL c` at
an `(n + 1)`-simplex `t` of `L` is `c σ` times the sign comparing the vertices of `t` with those of
`σ`, each in increasing order, for any `(n + 1)`-simplex `σ` of `K` whose convex hull contains that
of `t`. -/
theorem subdivisionChain_apply_of_convexHull_subset (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (hσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    subdivisionChain K L hL c t = c σ * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
      (fun i => (σ.vertexEmbedding i : E)) := by
  have h : ∃ σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) :=
    ⟨σ, hσ⟩
  -- The simplex of `K` chosen in the definition is `σ`.
  have he : h.choose = σ := by
    refine RealizationCell.ext (Finset.map_injective (Function.Embedding.subtype _) ?_)
    exact eq_of_convexHull_subset_of_card_eq (map_subtype_mem_faces_of_realizationCell t)
      (map_subtype_mem_faces_of_realizationCell _) (map_subtype_mem_faces_of_realizationCell σ)
      (by rw [Finset.card_map, Finset.card_map, t.property, h.choose.property])
      (by rw [Finset.card_map, Finset.card_map, t.property, σ.property]) h.choose_spec hσ
  rw [subdivisionChain_def, dite_eq_left h, he]

/-- The coefficient of `subdivisionChain K L hL c` at an `(n + 1)`-simplex `t` of `L` is `0` when
the convex hull of `t` lies in that of no `(n + 1)`-simplex of `K`. -/
theorem subdivisionChain_apply_of_forall_not_subset (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (ht : ∀ σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      ¬convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    subdivisionChain K L hL c t = 0 := by
  rw [subdivisionChain_def, dite_eq_right_of_eq_false (eq_false fun h => ht _ h.choose_spec)]

/-- **The induced chain has unit coefficients.** Let `L` be a finite subdivision of a geometric
complex `K` that is pure of dimension `n + 1`. If every coefficient of an `(n + 1)`-chain `c` of
the vertex scheme of `K` is a unit, so is every coefficient of `subdivisionChain K L hL c`. -/
theorem isUnit_subdivisionChain_apply (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hc : ∀ σ, IsUnit (c σ))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    IsUnit (subdivisionChain K L hL c t) := by
  obtain ⟨σ, hσ, hσn, htσ⟩ :=
    h.exists_convexHull_subset_card_eq hK (map_subtype_mem_faces_of_realizationCell t)
  obtain ⟨σ', hσ', rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ
  rw [Finset.card_map] at hσn
  rw [subdivisionChain_apply_of_convexHull_subset hL c t
    (addSingletonsCell (mem_toPreAbstractSimplicialComplex.2 hσ') hσn)
    (by rwa [addSingletonsCell_val_val])]
  exact (hc _).mul (Units.isUnit _)

/-- The vertices of a cell of the vertex scheme of a geometric complex `L`, listed in increasing
order and read as points, are affinely independent. -/
theorem affineIndependent_vertexEmbedding_of_realizationCell {𝕜 E : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E}
    [LinearOrder L.vertices] {k : ℕ}
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k) :
    AffineIndependent 𝕜 (fun i => (t.vertexEmbedding i : E)) := by
  have hf : Function.Injective fun i => (⟨t.vertexEmbedding i,
      Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i)⟩ :
        t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :=
    fun a b hab => by
      have := congrArg Subtype.val hab
      exact t.vertexEmbedding.injective (Subtype.val_injective this)
  exact (L.indep (map_subtype_mem_faces_of_realizationCell t)).comp_embedding ⟨_, hf⟩

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- The sign that relates the boundary coefficients of an `(n + 1)`-simplex `t` of `L` at its
facet `τ` and of an `(n + 1)`-simplex `σ` of `K` at its facet `ρ`, when the convex hull of `t`
lies in that of `σ` and the convex hull of `τ` in that of `ρ`. -/
private theorem simplexSign_mul_boundaryCell_eq
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτt : τ.val.val ⊆ t.val.val) (hρσ : ρ.val.val ⊆ σ.val.val)
    (htσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    (simplexSign ℝ (fun i => (t.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) :
      ℤ) * boundaryCell ℤ t τ =
      boundaryCell ℤ σ ρ *
        simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
          (fun i => (ρ.vertexEmbedding i : E)) := by
  obtain ⟨i, rfl⟩ := (t.exists_face_eq_iff_subset τ).2 hτt
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).2 hρσ
  rw [boundaryCell_apply_face, boundaryCell_apply_face]
  have hpts : ∀ {V : Set E} (s : Finset V),
      ((s.map (Function.Embedding.subtype (· ∈ V)) : Finset E) : Set E) =
        Subtype.val '' (s : Set V) :=
    fun s => by rw [Finset.coe_map, Function.Embedding.coe_subtype]
  have hspan := affineSpan_eq_of_convexHull_subset (map_subtype_mem_faces_of_realizationCell t)
    (map_subtype_mem_faces_of_realizationCell σ)
    (by rw [Finset.card_map, Finset.card_map, t.property, σ.property]) htσ
  have hfacet := affineSpan_eq_of_convexHull_subset
    (map_subtype_mem_faces_of_realizationCell (t.face i))
    (map_subtype_mem_faces_of_realizationCell (σ.face j))
    (by rw [Finset.card_map, Finset.card_map, (t.face i).property, (σ.face j).property]) hτρ
  -- The vertex of `t` off `τ` lies strictly on the side of `ρ` of the vertex of `σ` off `ρ`.
  have hside : (affineSpan ℝ (((σ.face j).val.val.map
      (Function.Embedding.subtype (· ∈ K.vertices)) : Finset E) : Set E)).SSameSide
      (t.vertexEmbedding i : E) (σ.vertexEmbedding j : E) := by
    have hσins : (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) =
        insert (σ.vertexEmbedding j : E)
          ((σ.face j).val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
      conv_lhs => rw [← Finset.insert_erase (σ.vertexEmbedding_mem j), ← face_val]
      rw [Finset.coe_map, Finset.coe_insert, Set.image_insert_eq, ← Finset.coe_map,
        Function.Embedding.coe_subtype]
    refine AffineSubspace.sSameSide_of_mem_convexHull_insert (subset_affineSpan ℝ _)
      (Finset.coe_nonempty.2 (Finset.card_pos.1
        (by rw [Finset.card_map, (σ.face j).property]; omega)))
      (hσins ▸ htσ (subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i))))) ?_
    rw [← hfacet]
    refine AffineIndependent.notMem_affineSpan_of_subset
      (L.indep (map_subtype_mem_faces_of_realizationCell t))
      (Finset.map_subset_map.2 hτt)
      (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i)) ?_
    intro hmem
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hmem
    rw [Function.Embedding.coe_subtype, Subtype.val_inj] at hxe
    rw [hxe, face_val] at hx
    exact Finset.notMem_erase _ _ hx
  have key := neg_one_pow_mul_simplexSign_orderEmbOfFin_eq (k := ℝ) (v := Subtype.val)
    (w := Subtype.val) t.property σ.property i j
    (by have := affineIndependent_vertexEmbedding_of_realizationCell t
        rw [coe_vertexEmbedding] at this
        exact this)
    (by have := affineIndependent_vertexEmbedding_of_realizationCell σ
        rw [coe_vertexEmbedding] at this
        exact this)
    (by rw [← hpts, ← hpts]; exact hspan)
    (by rw [← coe_vertexEmbedding t, ← coe_vertexEmbedding σ, ← face_val,
      ← face_val, ← hpts, ← hpts]; exact hfacet)
    (by rw [← coe_vertexEmbedding t, ← coe_vertexEmbedding σ, ← face_val, ← hpts,
      hfacet]; exact hside)
  -- The facets, listed in increasing order, are the faces `t.face i` and `σ.face j`.
  have hface : ∀ {V : Set E} [LinearOrder V] {M : PreAbstractSimplicialComplex V}
      (s : RealizationCell (addSingletons V M) (n + 1)) (l : Fin (n + 2)),
      ⇑((s.val.val.erase (s.val.val.orderEmbOfFin s.property l)).orderEmbOfFin
        (Finset.card_erase_orderEmbOfFin s.property l)) = ⇑(s.face l).vertexEmbedding :=
    fun s l => (Finset.orderEmbOfFin_unique _ (fun x => by
      rw [← coe_vertexEmbedding, ← face_val]
      exact RealizationCell.vertexEmbedding_mem _ x) (s.face l).strictMono_vertexEmbedding).symm
  rw [hface, hface, ← coe_vertexEmbedding, ← coe_vertexEmbedding] at key
  have := congrArg Units.val key
  push_cast at this
  rw [mul_comm]
  exact this

/-- The cells of the vertex scheme of `L` containing a cell `τ`, read as faces of `L`, are
cofacets of `τ`. -/
private theorem mem_cofacets_map_subtype {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} [LinearOrder L.vertices]
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hτt : τ.val.val ⊆ t.val.val) :
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈
      L.cofacets (n + 1) (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :=
  mem_cofacets.2 ⟨map_subtype_mem_faces_of_realizationCell t,
    by rw [Finset.card_map, t.property], Finset.map_subset_map.2 hτt⟩

/-- The matching of `IsSubdivision.existsUnique_mem_cofacets_convexHull_subset`, read on the
cells of the vertex schemes. -/
private theorem existsUnique_realizationCell_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hρσ : ρ.val.val ⊆ σ.val.val) :
    ∃! t : RealizationCell
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      τ.val.val ⊆ t.val.val ∧
        convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  have hu := h.existsUnique_mem_cofacets_convexHull_subset hL hK
    (map_subtype_mem_faces_of_realizationCell τ) (by rw [Finset.card_map, τ.property])
    (by rw [Finset.card_map, ρ.property]) hτρ (mem_cofacets_map_subtype hρσ)
  obtain ⟨t', ht', ht'σ⟩ := hu.exists
  obtain ⟨ht'L, ht'k, hτt'⟩ := mem_cofacets.1 ht'
  obtain ⟨t, htL, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 ht'L
  rw [Finset.card_map] at ht'k
  refine ⟨addSingletonsCell (mem_toPreAbstractSimplicialComplex.2 htL) ht'k,
    ⟨by rw [addSingletonsCell_val_val]; exact Finset.map_subset_map.1 hτt',
      by rwa [addSingletonsCell_val_val]⟩, fun s ⟨hτs, hsσ⟩ => ?_⟩
  refine RealizationCell.ext (Finset.map_injective (Function.Embedding.subtype _) ?_)
  rw [addSingletonsCell_val_val]
  exact hu.unique ⟨mem_cofacets_map_subtype hτs, hsσ⟩ ⟨ht', ht'σ⟩

omit [LinearOrder K.vertices] in
/-- The other half of the matching, read on the cells of the vertex schemes: the convex hull of
each cofacet of `τ` lies in that of a cofacet of `ρ`. -/
private theorem exists_realizationCell_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hτt : τ.val.val ⊆ t.val.val) :
    ∃ σ : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      ρ.val.val ⊆ σ.val.val ∧
        convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  obtain ⟨σ', hσ', htσ'⟩ := h.exists_mem_cofacets_convexHull_subset hK
    (map_subtype_mem_faces_of_realizationCell τ) (by rw [Finset.card_map, τ.property])
    (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property]) hτρ
    (mem_cofacets_map_subtype hτt)
  obtain ⟨hσ'K, hσ'k, hρσ'⟩ := mem_cofacets.1 hσ'
  obtain ⟨σ, hσK, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ'K
  rw [Finset.card_map] at hσ'k
  exact ⟨addSingletonsCell (mem_toPreAbstractSimplicialComplex.2 hσK) hσ'k,
    by rw [addSingletonsCell_val_val]; exact Finset.map_subset_map.1 hρσ',
    by rwa [addSingletonsCell_val_val]⟩

open TauCeti.OrderedSimplicialChain in
/-- **The boundary of the induced chain over a codimension-one simplex.** Let `L` be a finite
subdivision of a geometric complex `K` that is pure of dimension `n + 1`, and `c` an
`(n + 1)`-chain of the vertex scheme of `K`. Let `τ` be an `n`-simplex of `L` whose convex hull
lies in that of an `n`-simplex `ρ` of `K`. Then the coefficient of `τ` in the boundary of
`subdivisionChain K L hL c` is the coefficient of `ρ` in the boundary of `c`, times the sign
comparing the vertices of `τ` with those of `ρ`, each in increasing order. -/
theorem boundary_subdivisionChain_apply_of_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    boundary ℤ n (subdivisionChain K L hL c) τ = boundary ℤ n c ρ *
      simplexSign ℝ (fun i => (τ.vertexEmbedding i : E)) (fun i => (ρ.vertexEmbedding i : E)) := by
  classical
  have hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E) :=
    haveI : Finite L.faces := hL.to_subtype
    locallyFinite_of_finite _
  -- Each `(n + 1)`-simplex `σ ⊇ ρ` of `K` receives exactly one cofacet of `τ`, and each cofacet of
  -- `τ` lies in only one `(n + 1)`-simplex of `K`.
  have hex := fun (σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1))
      (hρσ : ρ.val.val ⊆ σ.val.val) =>
    (existsUnique_realizationCell_convexHull_subset h hLf hK hτρ hρσ).exists
  have huniq' : ∀ (t : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1))
      (σ σ' : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)),
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) →
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ'.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) →
      σ = σ' := fun t σ σ' htσ htσ' =>
    RealizationCell.ext <| Finset.map_injective _ <| eq_of_convexHull_subset_of_card_eq
      (map_subtype_mem_faces_of_realizationCell t) (map_subtype_mem_faces_of_realizationCell σ)
      (map_subtype_mem_faces_of_realizationCell σ')
      (by rw [Finset.card_map, Finset.card_map, t.property, σ.property])
      (by rw [Finset.card_map, Finset.card_map, t.property, σ'.property]) htσ htσ'
  -- Matched simplices contribute the same term.
  have hterm : ∀ (t : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1))
      (σ : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)),
      τ.val.val ⊆ t.val.val → ρ.val.val ⊆ σ.val.val →
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) →
      subdivisionChain K L hL c t * boundaryCell ℤ t τ =
        c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
          (fun i => (ρ.vertexEmbedding i : E)) := fun t σ hτt hρσ htσ => by
    rw [subdivisionChain_apply_of_convexHull_subset hL c t σ htσ, mul_assoc, mul_assoc,
      simplexSign_mul_boundaryCell_eq t σ τ ρ hτt hρσ htσ hτρ]
  have hτt : ∀ t, subdivisionChain K L hL c t * boundaryCell ℤ t τ ≠ 0 →
      τ.val.val ⊆ t.val.val := fun t ht => by
    by_contra hτt
    exact ht (by rw [boundaryCell_apply_eq_zero_of_not_subset ℤ t τ hτt, mul_zero])
  have hρσ : ∀ σ, c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
      (fun i => (ρ.vertexEmbedding i : E)) ≠ 0 → ρ.val.val ⊆ σ.val.val := fun σ hσ => by
    by_contra hρσ
    exact hσ (by rw [boundaryCell_apply_eq_zero_of_not_subset ℤ σ ρ hρσ, mul_zero, zero_mul])
  rw [boundary_apply, boundary_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ hσ => (hex σ (hρσ σ hσ)).choose)
    (fun σ _ hσ => ?_) (fun σ _ hσ σ' _ hσ' he => ?_) (fun t _ ht => ?_)
    (fun σ _ hσ => ?_)
  · obtain ⟨hτt, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    rw [← hterm _ σ hτt (hρσ σ hσ) htσ] at hσ
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hσ)
  · obtain ⟨-, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    obtain ⟨-, htσ'⟩ := (hex σ' (hρσ σ' hσ')).choose_spec
    rw [he] at htσ
    exact huniq' _ σ σ' htσ htσ'
  · have hτt₀ := hτt t ht
    obtain ⟨σ, hρσ', htσ⟩ := exists_realizationCell_convexHull_subset h hK hτρ hτt₀
    have hσ : c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
        (fun i => (ρ.vertexEmbedding i : E)) ≠ 0 := by
      rwa [← hterm t σ hτt₀ hρσ' htσ]
    obtain ⟨hτt', htσ'⟩ := (hex σ (hρσ σ hσ)).choose_spec
    exact ⟨σ, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hσ)), hσ,
      (existsUnique_realizationCell_convexHull_subset h hLf hK hτρ (hρσ σ hσ)).unique
        ⟨hτt', htσ'⟩ ⟨hτt₀, htσ⟩⟩
  · obtain ⟨hτt, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    exact (hterm _ σ hτt (hρσ σ hσ) htσ).symm

end Geometry.SimplicialComplex

end
