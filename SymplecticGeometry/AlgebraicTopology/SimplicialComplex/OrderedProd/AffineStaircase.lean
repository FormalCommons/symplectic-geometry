/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
import SymplecticGeometry.Algebra.Homology.OrderedCech.IntervalDiagram.Staircase.Sum
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure
import SymplecticGeometry.Data.Finset.Sort
import SymplecticGeometry.Order.Extension.Linear

/-!
# The affine simplex of a staircase flag

Let `K` and `L` be abstract simplicial complexes on linearly ordered types `α` and `β`, let `σ`
be a `p`-cell of `K` with vertices `v₀ < ⋯ < vₚ` and `τ` a `q`-cell of `L` with vertices
`w₀ < ⋯ < w_q`, and let `c` be a `(p, q)`-shuffle, a set of `p` of the `p + q` steps of a lattice
path. The staircase flag of `σ` and `τ` along `c`, carried to `α ×ₗ β` as in
`SymplecticGeometry.staircaseProd_apply_staircaseFlag`, is the `(p + q)`-cell `σ.staircaseCell τ hc`
of `K.orderedProdLex L` whose `k`-th vertex is `(v_i, w_(k - i))`, with
`i = staircaseFst c k` the number of steps among the first `k` that are in `c`.

Under the identification of the realization of `K.orderedProdLex L` with the product of the
realizations (`AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`), the affine simplex
of this cell is the pair of the affine simplices of `σ` and `τ`, precomposed with the affine maps
`Δ^(p+q) → Δ^p` and `Δ^(p+q) → Δ^q` that send the `k`-th vertex to the `staircaseFst c k`-th and
to the `staircaseSnd c k`-th vertex. As `c` runs over the shuffles, the images of these simplices
are the simplices of the triangulation of `Δ^p × Δ^q` along lattice paths.

## Main definitions

* `AbstractSimplicialComplex.RealizationCell.staircaseCell`: the staircase flag of two cells along
  a shuffle, as a cell of the ordered product.

## Main results

* `AbstractSimplicialComplex.RealizationCell.vertexEmbedding_staircaseCell`: its `k`-th vertex is
  the pair of the `staircaseFst c k`-th vertex of `σ` and the `staircaseSnd c k`-th vertex of `τ`.
* `AbstractSimplicialComplex.RealizationCell.finsetCongr_staircaseFlag_mem_orderedProdLex`: the
  staircase flag, carried to `α ×ₗ β`, is a face of `K.orderedProdLex L`.
* `AbstractSimplicialComplex.RealizationCell.finsetCongr_staircaseFlag_mem_orderedProdLex_of_mem`,
  `AbstractSimplicialComplex.RealizationCell.staircaseCell_val_val_mem_orderedProdLex`: more
  generally, it is a face of `M.orderedProdLex M'` when `M` and `M'` contain the vertex sets of
  `σ` and `τ`.
* `RealizationCell.orderedProdLexRealizationHomeomorph_affineSimplexMap_staircaseCell`:
  the affine simplex of the staircase cell, read in the product of the realizations, is the pair of
  the affine simplices of `σ` and `τ` at the pushed-forward barycentric coordinates.

## References

* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953), the triangulation of a product of simplices.
-/

public section

noncomputable section

open Finset TauCeti TauCeti.IntervalDiagram Convexity

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {K : AbstractSimplicialComplex α}
  {L : AbstractSimplicialComplex β} {p q : ℕ}

/-- The vertex set of a `p`-cell, read in the linear extension, still has `p + 1` elements. -/
theorem card_finsetCongr_linearExtensionEquiv (σ : RealizationCell K p) :
    #(Equiv.finsetCongr linearExtensionEquiv σ.val.val) = p + 1 := by
  rw [Equiv.finsetCongr_apply, card_map, σ.property]

variable {c : Finset (Fin (p + q))}

/-- The staircase flag of the vertex sets of a `p`-cell `σ` of `K` and a `q`-cell `τ` of `L`
along a `(p, q)`-shuffle `c`, carried to `α ×ₗ β`, is a face of `M.orderedProdLex M'` for any
families of faces `M` containing the vertex set of `σ` and `M'` containing that of `τ`. -/
theorem finsetCongr_staircaseFlag_mem_orderedProdLex_of_mem {M : PreAbstractSimplicialComplex α}
    {M' : PreAbstractSimplicialComplex β} (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) (hσM : σ.val.val ∈ M) (hτM : τ.val.val ∈ M') :
    Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)
        (staircaseFlag σ.card_finsetCongr_linearExtensionEquiv
          τ.card_finsetCongr_linearExtensionEquiv hc) ∈ M.orderedProdLex M' := by
  have hσ := σ.card_finsetCongr_linearExtensionEquiv
  have hτ := τ.card_finsetCongr_linearExtensionEquiv
  have hsub := image_ofLinearExtension_staircaseFlag_subset hσ hτ hc
  simp only [Equiv.finsetCongr_apply, image_ofLinearExtension_map_linearExtensionEquiv] at hsub
  rw [PreAbstractSimplicialComplex.mem_orderedProdLex_iff,
    image_ofLex_finsetCongr_linearExtensionEquiv_symm_trans_toLex]
  exact PreAbstractSimplicialComplex.mem_orderedProd_of_subset_product hσM hτM hsub
    ⟨_, mem_image_of_mem _ (staircaseVertex_mem_staircaseFlag hσ hτ hc 0)⟩
    (isChain_image_ofLinearExtension_staircaseFlag (.of_nonempty (card_pos.1 (by omega)))
      (.of_nonempty (card_pos.1 (by omega))) hσ hτ hc)

/-- The staircase flag of the vertex sets of a `p`-cell `σ` of `K` and a `q`-cell `τ` of `L`
along a `(p, q)`-shuffle `c`, carried to `α ×ₗ β`, is a face of `K.orderedProdLex L`. -/
theorem finsetCongr_staircaseFlag_mem_orderedProdLex (σ : RealizationCell K p)
    (τ : RealizationCell L q) (hc : #c = p) :
    Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)
        (staircaseFlag σ.card_finsetCongr_linearExtensionEquiv
          τ.card_finsetCongr_linearExtensionEquiv hc) ∈ K.orderedProdLex L := by
  rw [← mem_toPreAbstractSimplicialComplex, orderedProdLex_toPreAbstractSimplicialComplex]
  exact finsetCongr_staircaseFlag_mem_orderedProdLex_of_mem σ τ hc σ.val.property τ.val.property

/-- The **staircase cell** of a `p`-cell `σ` of `K` and a `q`-cell `τ` of `L` along a
`(p, q)`-shuffle `c`: the `(p + q)`-cell of `K.orderedProdLex L` whose vertex set is the staircase
flag of the vertex sets of `σ` and `τ` along `c`, carried to `α ×ₗ β`. Its `k`-th vertex is given
by `vertexEmbedding_staircaseCell`. -/
def staircaseCell (σ : RealizationCell K p) (τ : RealizationCell L q) (hc : #c = p) :
    RealizationCell (K.orderedProdLex L) (p + q) :=
  ⟨⟨_, finsetCongr_staircaseFlag_mem_orderedProdLex σ τ hc⟩, by
    simp only [Equiv.finsetCongr_apply, card_map, card_staircaseFlag]⟩

/-- The vertex set of the staircase cell is the staircase flag, carried to `α ×ₗ β`. -/
@[simp]
theorem staircaseCell_val_val (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) :
    (σ.staircaseCell τ hc).val.val =
      Equiv.finsetCongr (linearExtensionEquiv.symm.trans toLex)
        (staircaseFlag σ.card_finsetCongr_linearExtensionEquiv
          τ.card_finsetCongr_linearExtensionEquiv hc) :=
  (rfl)

/-- The staircase cell of a `p`-cell `σ` of `K` whose vertex set lies in `M` and a `q`-cell `τ`
of `L` whose vertex set lies in `M'` is a face of `M.orderedProdLex M'`. -/
theorem staircaseCell_val_val_mem_orderedProdLex {M : PreAbstractSimplicialComplex α}
    {M' : PreAbstractSimplicialComplex β} (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) (hσM : σ.val.val ∈ M) (hτM : τ.val.val ∈ M') :
    (σ.staircaseCell τ hc).val.val ∈ M.orderedProdLex M' := by
  rw [staircaseCell_val_val]
  exact finsetCongr_staircaseFlag_mem_orderedProdLex_of_mem σ τ hc hσM hτM

/-- The `k`-th vertex of the staircase cell of `σ` and `τ` along `c` is the pair of the
`staircaseFst c k`-th vertex of `σ` and the `staircaseSnd c k`-th vertex of `τ`. -/
@[simp]
theorem vertexEmbedding_staircaseCell (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) (k : Fin (p + q + 1)) :
    (σ.staircaseCell τ hc).vertexEmbedding k =
      toLex (σ.vertexEmbedding ⟨staircaseFst c k, staircaseFst_lt hc k⟩,
        τ.vertexEmbedding ⟨staircaseSnd c k, staircaseSnd_lt hc rfl k⟩) := by
  have hσ := σ.card_finsetCongr_linearExtensionEquiv
  have hτ := τ.card_finsetCongr_linearExtensionEquiv
  -- The vertices of the staircase flag increase in the order of `α × β`, so also in `α ×ₗ β`.
  have hmono : StrictMono fun k ↦ toLex (ofLinearExtension (staircaseVertex hσ hτ hc k)) :=
    Prod.Lex.toLex_strictMono.comp (strictMono_ofLinearExtension_staircaseVertex
      (.of_nonempty (card_pos.1 (by omega))) (.of_nonempty (card_pos.1 (by omega))) hσ hτ hc)
  have h := orderEmbOfFin_unique (σ.staircaseCell τ hc).property
    (fun k ↦ by
      rw [staircaseCell_val_val, Equiv.finsetCongr_apply]
      exact mem_map.2 ⟨_, staircaseVertex_mem_staircaseFlag hσ hτ hc k, by simp⟩) hmono
  rw [coe_vertexEmbedding, ← h]
  -- Read in the linear extension, a set keeps its increasing enumeration.
  have heα : StrictMonoOn (linearExtensionEquiv (S := α)).toEmbedding σ.val.val := by
    simpa using TauCeti.strictMono_toLinearExtension.strictMonoOn _
  have heβ : StrictMonoOn (linearExtensionEquiv (S := β)).toEmbedding τ.val.val := by
    simpa using TauCeti.strictMono_toLinearExtension.strictMonoOn _
  refine congrArg toLex (Prod.ext ?_ ?_) <;>
    simp [coe_vertexEmbedding, Equiv.finsetCongr_apply, orderEmbOfFin_map_of_strictMonoOn heα,
      orderEmbOfFin_map_of_strictMonoOn heβ]

/-- The affine simplex of the staircase cell of `σ` and `τ` along `c`, read in the product of the
realizations of `K` and `L`, is the pair of the affine simplices of `σ` and `τ` at the barycentric
coordinates pushed forward along `k ↦ staircaseFst c k` and `k ↦ staircaseSnd c k`. -/
theorem orderedProdLexRealizationHomeomorph_affineSimplexMap_staircaseCell
    (hprod : (K.orderedProd L).faces.Finite) (σ : RealizationCell K p) (τ : RealizationCell L q)
    (hc : #c = p) (w : StdSimplex ℝ (Fin (p + q + 1))) :
    K.orderedProdLexRealizationHomeomorph L hprod ((σ.staircaseCell τ hc).affineSimplexMap w) =
      (σ.affineSimplexMap
          (w.map fun k : Fin (p + q + 1) ↦ ⟨staircaseFst c k, staircaseFst_lt hc k⟩),
        τ.affineSimplexMap
          (w.map fun k : Fin (p + q + 1) ↦ ⟨staircaseSnd c k, staircaseSnd_lt hc rfl k⟩)) := by
  ext : 1 <;> apply Subtype.ext <;>
    simp [← Finsupp.mapDomain_comp, Function.comp_def]

end AbstractSimplicialComplex.RealizationCell

end
