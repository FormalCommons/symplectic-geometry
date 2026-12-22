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
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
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
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈ L.faces := by
  rcases (mem_addSingletons _).mp t.val.property with h | ⟨v, hv⟩
  · exact mem_vertexScheme_iff.1 (mem_toPreAbstractSimplicialComplex.1 h)
  · rw [hv, Finset.map_singleton]
    exact v.property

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

end Geometry.SimplicialComplex

end
