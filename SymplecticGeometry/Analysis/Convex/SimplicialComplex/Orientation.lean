/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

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

The boundary of the new chain vanishes at an `n`-simplex `τ` of `L` whose convex hull lies in that
of no `n`-simplex of `K`, whatever `c` is. Such a `τ` is a face of exactly two `(n + 1)`-simplices
`t` and `t'` of `L` (`Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_two`), both in
the convex hull of one `(n + 1)`-simplex `σ` of `K`, and their vertices off `τ` lie strictly on
opposite sides of the affine span of `τ`
(`Geometry.SimplicialComplex.IsSubdivision.sOppSide_affineSpan_of_mem_cofacets`). Both terms of
the boundary at `τ` carry the factor `c σ`, and
`SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide` shows that their
signs are opposite.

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
* `Geometry.SimplicialComplex.boundary_subdivisionChain_apply_eq_zero`: on a finite subdivision of
  a pure complex, its boundary vanishes at the `n`-simplices lying in no `n`-simplex of `K`.
* `Geometry.SimplicialComplex.affineIndependent_vertexEmbedding_of_realizationCell`: the vertices
  of a cell of the vertex scheme, read as points, are affinely independent.
* `Geometry.SimplicialComplex.map_subtype_mem_cofacets_of_realizationCell`: a cell of the vertex
  scheme containing a cell with one vertex fewer is, read as points, a cofacet of it.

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

/-- If a cell `τ` of the vertex scheme of a geometric complex `L` lies in a cell `t` with one
more vertex, then the vertices of `t`, read as points, form a cofacet in `L` of the face that
the vertices of `τ` form. -/
theorem map_subtype_mem_cofacets_of_realizationCell {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {n : ℕ}
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hτt : τ.val.val ⊆ t.val.val) :
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈
      L.cofacets (n + 1) (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :=
  mem_cofacets.2 ⟨map_subtype_mem_faces_of_realizationCell t,
    by rw [Finset.card_map, t.property], Finset.map_subset_map.2 hτt⟩

/-- Vertex `j` of a cell `s` of the vertex scheme of a geometric complex `L`, read as a point, is
not among the points of the face of `s` opposite to it. -/
theorem vertexEmbedding_notMem_map_subtype_face {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} [LinearOrder L.vertices] {n : ℕ}
    (s : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) (j : Fin (n + 2)) :
    (s.vertexEmbedding j : E) ∉
      (s.face j).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) := fun hm => by
  obtain ⟨v, hv, hve⟩ := Finset.mem_map.1 hm
  rw [Function.Embedding.coe_subtype, Subtype.val_inj] at hve
  rw [hve, RealizationCell.face_val] at hv
  exact Finset.notMem_erase _ _ hv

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

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- The two terms of the boundary of the induced chain at an `n`-simplex `τ` of `L` lying in no
`n`-simplex of `K` cancel: if `t ≠ t'` are `(n + 1)`-simplices of `L` containing `τ` whose convex
hulls lie in that of an `(n + 1)`-simplex `σ` of `K`, their signs against `σ`, weighted by their
boundary coefficients at `τ`, add up to `0`. -/
private theorem simplexSign_mul_boundaryCell_add_eq_zero (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτ : ∀ ρ ∈ K.faces, ρ.card = n + 1 →
      ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E))
    {t t' : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)}
    (htt' : t ≠ t') (hτt : τ.val.val ⊆ t.val.val) (hτt' : τ.val.val ⊆ t'.val.val)
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    (htσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (ht'σ : convexHull ℝ (t'.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    (simplexSign ℝ (fun i => (t.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) :
      ℤ) * boundaryCell ℤ t τ +
      simplexSign ℝ (fun i => (t'.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) *
        boundaryCell ℤ t' τ = 0 := by
  obtain ⟨i, rfl⟩ := (t.exists_face_eq_iff_subset τ).2 hτt
  obtain ⟨i', hi'⟩ := (t'.exists_face_eq_iff_subset (t.face i)).2 hτt'
  rw [boundaryCell_apply_face, ← hi', boundaryCell_apply_face]
  have hrange : ∀ {V : Set E} [LinearOrder V] (A : Finset V) (hA : A.card = n + 2),
      Set.range (Subtype.val ∘ A.orderEmbOfFin hA) =
        ((A.map (Function.Embedding.subtype (· ∈ V)) : Finset E) : Set E) := fun A hA => by
    rw [Set.range_comp, Finset.range_orderEmbOfFin, Finset.coe_map,
      Function.Embedding.coe_subtype]
  -- Both simplices have the affine span of `σ`, and their outer vertices lie strictly on
  -- opposite sides of that of `τ`.
  have hspan : ∀ s : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      convexHull ℝ (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) →
      affineSpan ℝ (Set.range (Subtype.val ∘ s.val.val.orderEmbOfFin s.property)) =
        affineSpan ℝ (Set.range (Subtype.val ∘ σ.val.val.orderEmbOfFin σ.property)) :=
    fun s hs => by
      rw [hrange, hrange]
      exact affineSpan_eq_of_convexHull_subset (map_subtype_mem_faces_of_realizationCell s)
        (map_subtype_mem_faces_of_realizationCell σ)
        (by rw [Finset.card_map, Finset.card_map, s.property, σ.property]) hs
  have hside := h.sOppSide_affineSpan_of_mem_cofacets hK
    (map_subtype_mem_faces_of_realizationCell (t.face i))
    (by rw [Finset.card_map, (t.face i).property]) hτ
    (map_subtype_mem_cofacets_of_realizationCell hτt)
    (map_subtype_mem_cofacets_of_realizationCell hτt')
    (fun he => htt' (RealizationCell.ext (Finset.map_injective _ he)))
    (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i))
    (vertexEmbedding_notMem_map_subtype_face t i)
    (Finset.mem_map_of_mem _ (t'.vertexEmbedding_mem i'))
    (hi' ▸ vertexEmbedding_notMem_map_subtype_face t' i')
  rw [Finset.coe_map, Function.Embedding.coe_subtype, face_val, coe_vertexEmbedding t,
    coe_vertexEmbedding t'] at hside
  have ht := affineIndependent_vertexEmbedding_of_realizationCell (𝕜 := ℝ) t
  have ht' := affineIndependent_vertexEmbedding_of_realizationCell (𝕜 := ℝ) t'
  have hσ := affineIndependent_vertexEmbedding_of_realizationCell (𝕜 := ℝ) σ
  rw [coe_vertexEmbedding] at ht ht' hσ
  have key := congrArg Units.val
    (neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide t.property t'.property ht ht'
      hσ (hspan t htσ) (hspan t' ht'σ)
      (by rw [← coe_vertexEmbedding, ← coe_vertexEmbedding, ← face_val, ← face_val, hi'])
      hside)
  push_cast [Function.comp_def] at key
  rw [coe_vertexEmbedding t, coe_vertexEmbedding t', coe_vertexEmbedding σ]
  linear_combination key

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- **The boundary of the induced chain away from the codimension-one simplices.** Let `L` be a
finite subdivision of a geometric complex `K` that is pure of dimension `n + 1`, and `c` an
`(n + 1)`-chain of the vertex scheme of `K`. If the convex hull of an `n`-simplex `τ` of `L` lies
in the convex hull of no face of `K` with `n + 1` vertices, then the coefficient of `τ` in the
boundary of `subdivisionChain K L hL c` is `0`. -/
theorem boundary_subdivisionChain_apply_eq_zero (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτ : ∀ ρ ∈ K.faces, ρ.card = n + 1 →
      ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E)) :
    boundary ℤ n (subdivisionChain K L hL c) τ = 0 := by
  have hLf : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E) :=
    haveI : Finite L.faces := hL.to_subtype
    locallyFinite_of_finite _
  have hτL := map_subtype_mem_faces_of_realizationCell τ
  have hτk : (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))).card = n + 1 := by
    rw [Finset.card_map, τ.property]
  have hlift : ∀ x ∈ L.cofacets (n + 1)
      (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))),
      ∃ t : RealizationCell
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
        τ.val.val ⊆ t.val.val ∧ t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) = x :=
    fun x hx => by
      obtain ⟨hxL, hxk, hτx⟩ := mem_cofacets.1 hx
      obtain ⟨t, htL, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hxL
      rw [Finset.card_map] at hxk
      exact ⟨addSingletonsCell (mem_toPreAbstractSimplicialComplex.2 htL) hxk,
        by rw [addSingletonsCell_val_val]; exact Finset.map_subset_map.1 hτx,
        by rw [addSingletonsCell_val_val]⟩
  -- There are two such cells, `t` and `t'`, both inside one `(n + 1)`-simplex `σ` of `K`.
  obtain ⟨σ, hσ, hσk, -, hset⟩ := h.exists_cofacets_eq_setOf_convexHull_subset hK hτL hτk hτ
  have h2 := h.ncard_cofacets_eq_two hLf hK hτL hτk hτ
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 h2
  obtain ⟨t, hτt, rfl⟩ := hlift x (hxy' ▸ Set.mem_insert _ _)
  obtain ⟨t', hτt', rfl⟩ := hlift y (hxy' ▸ Set.mem_insert_of_mem _ rfl)
  have htt' : t ≠ t' := fun he => hxy (by rw [he])
  obtain ⟨σ, hσK, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hσ
  rw [Finset.card_map] at hσk
  have hsub : ∀ s : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      τ.val.val ⊆ s.val.val →
      convexHull ℝ (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ ((addSingletonsCell (mem_toPreAbstractSimplicialComplex.2 hσK)
          hσk).val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) :=
    fun s hs => by
      have := map_subtype_mem_cofacets_of_realizationCell hs
      rw [hset] at this
      rw [addSingletonsCell_val_val]
      exact this.2.2.2
  rw [boundary_apply_eq_add_of_ncard_cofacets_eq_two _ htt' hτt hτt'
      ((ncard_cofacets_vertexScheme L (n + 1) τ.val.val).trans h2),
    subdivisionChain_apply_of_convexHull_subset hL c t _ (hsub t hτt),
    subdivisionChain_apply_of_convexHull_subset hL c t' _ (hsub t' hτt'), mul_assoc, mul_assoc,
    ← mul_add, simplexSign_mul_boundaryCell_add_eq_zero h hK hτ htt' hτt hτt' (hsub t hτt)
      (hsub t' hτt'), mul_zero]

end Geometry.SimplicialComplex

end
