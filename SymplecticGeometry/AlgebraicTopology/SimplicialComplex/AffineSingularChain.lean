/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The affine singular simplex of an ordered face

Let `K` be an abstract simplicial complex on a linearly ordered vertex type. An `n`-cell `c` of
`K`, a face `{v₀ < ⋯ < vₙ}`, gives the continuous map from the standard `n`-simplex to the
realization `|K|` that sends barycentric coordinates `(t₀, …, tₙ)` to the point of `|K|` with
coordinate `tᵢ` at `vᵢ` and `0` elsewhere. Read as a singular `n`-simplex of `|K|`, it is the
affine singular simplex of `c`. Its `j`-th singular face is the affine singular simplex of the
face of `c` without `vⱼ`.

Extending linearly, the affine singular simplices give, for a coefficient ring `R`, a chain map
from the ordered simplicial chain complex `TauCeti.orderedSimplicialChainComplex K R` to the
singular chain complex of `|K|` with coefficients in `R`, in the form
`(TopCat.toSSet.obj (TopCat.of (Realization K))).chainComplex (ModuleCat.of R R)` on which Tau
Ceti's relative singular chains are built. That it commutes with the differentials is the face
formula above, compared with the ordered boundary `TauCeti.OrderedSimplicialChain.boundary_single`.

The construction of the affine map follows that of the private `TauCeti.chainSimplex` of Tau
Ceti's `TauCeti.AlgebraicTopology.SimplicialSet.Realization.OrderComplex`, which does the same for
chains of a poset in its order complex.

## Main definitions and results

* `AbstractSimplicialComplex.RealizationCell.affineSimplexMap`: the affine map of the standard
  simplex onto the closed simplex of a cell.
* `AbstractSimplicialComplex.RealizationCell.affineSingularSimplex`: the same map as a singular
  simplex of the realization.
* `AbstractSimplicialComplex.RealizationCell.δ_affineSingularSimplex`: its `j`-th face is the
  affine singular simplex of `c.face j`.
* `TauCeti.affineSingularChainMap`: the chain map from ordered simplicial chains to singular
  chains of the realization, with its value on a multiple of a single cell
  (`TauCeti.affineSingularChainMap_f_single`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the map from simplicial
  to singular chains used for Theorem 2.27.
-/

public section

noncomputable section

open CategoryTheory Convexity Finsupp
open scoped Simplicial

universe u

namespace AbstractSimplicialComplex.RealizationCell

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}

/-- The affine map of the standard `n`-simplex onto the closed simplex of an `n`-cell `c` of `K`
in the realization `|K|`: barycentric weights `w` go to the point with weight `w i` at the `i`-th
vertex `c.vertexEmbedding i` of `c`. -/
def affineSimplexMap (c : RealizationCell K n) : C(StdSimplex ℝ (Fin (n + 1)), Realization K) where
  toFun w := faceInclusion K c.val ⟨(w.map c.vertexEmbedding).weights, by
    simp only [Finset.coe_image, mem_standardSimplex_iff]
    refine ⟨(w.map c.vertexEmbedding).nonneg, (w.map c.vertexEmbedding).total, ?_⟩
    rw [StdSimplex.weights_map]
    refine Finsupp.mapDomain_support.trans ?_
    rw [Finset.image_subset_iff]
    exact fun i _ ↦ c.vertexEmbedding_mem i⟩
  continuous_toFun := by
    classical
    let g : Fin (n + 1) → c.val.val := fun i ↦ ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i⟩
    convert (continuous_faceInclusion K c.val).comp
      ((Finset.standardSimplexHomeomorph _).symm.continuous.comp
        (StdSimplex.continuous_map ℝ g)) using 1
    funext w
    apply Subtype.ext
    simp [faceInclusion_val, Finset.standardSimplexHomeomorph_symm_val, StdSimplex.weights_map,
      ← Finsupp.mapDomain_comp, g]

/-- The barycentric coordinates of the image of `w` under the affine map of a cell `c` are the
weights of `w` pushed forward along the vertex enumeration of `c`. -/
@[simp]
theorem affineSimplexMap_apply_val (c : RealizationCell K n) (w : StdSimplex ℝ (Fin (n + 1))) :
    (c.affineSimplexMap w).val = (w.map c.vertexEmbedding).weights := by
  simp [affineSimplexMap, faceInclusion_val]

/-- The affine map of a cell sends the `i`-th vertex of the standard simplex to the `i`-th vertex
of the cell. -/
theorem affineSimplexMap_single (c : RealizationCell K n) (i : Fin (n + 1)) :
    c.affineSimplexMap (StdSimplex.single i) =
      _root_.AbstractSimplicialComplex.vertex K (c.vertexEmbedding i) := by
  apply Subtype.ext
  rw [affineSimplexMap_apply_val, StdSimplex.map_single, StdSimplex.weights_single,
    _root_.AbstractSimplicialComplex.vertex_val]

/-- On the `j`-th facet of the standard simplex, the affine map of a cell `c` is the affine map of
its face `c.face j`. -/
theorem affineSimplexMap_map_succAbove (c : RealizationCell K (n + 1)) (j : Fin (n + 2))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    c.affineSimplexMap (w.map j.succAbove) = (c.face j).affineSimplexMap w := by
  apply Subtype.ext
  rw [affineSimplexMap_apply_val, affineSimplexMap_apply_val, vertexEmbedding_face,
    StdSimplex.map_comp]

/-- The **affine singular simplex** of an `n`-cell `c` of `K`: the affine map
`c.affineSimplexMap` of the standard `n`-simplex onto the closed simplex of `c`, as a singular
`n`-simplex of the realization `|K|`. -/
def affineSingularSimplex (c : RealizationCell K n) :
    (TopCat.toSSet.obj (TopCat.of (Realization K))) _⦋n⦌ :=
  ((TopCat.of (Realization K)).toSSetObjEquiv _).symm c.affineSimplexMap

/-- The affine singular simplex of `c` is the singular simplex of the affine map of `c`. -/
theorem affineSingularSimplex_def (c : RealizationCell K n) :
    c.affineSingularSimplex =
      ((TopCat.of (Realization K)).toSSetObjEquiv _).symm c.affineSimplexMap :=
  (rfl)

/-- The continuous map that the affine singular simplex of `c` stands for is the affine map of
`c`. -/
@[simp]
theorem toSSetObjEquiv_affineSingularSimplex (c : RealizationCell K n) :
    (TopCat.of (Realization K)).toSSetObjEquiv _ c.affineSingularSimplex = c.affineSimplexMap := by
  rw [affineSingularSimplex_def, Equiv.apply_symm_apply]

/-- The `j`-th face of the affine singular simplex of a cell `c` is the affine singular simplex of
the face `c.face j` of `c` without its `j`-th vertex. -/
@[simp]
theorem δ_affineSingularSimplex (c : RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of (Realization K))).δ j c.affineSingularSimplex =
      (c.face j).affineSingularSimplex :=
  TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq _ j _ (c.affineSimplexMap_map_succAbove j)

end AbstractSimplicialComplex.RealizationCell

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type u) [Ring R]

/-- The linear map from ordered simplicial `n`-chains of `K` to singular `n`-chains of `|K|` that
sends a cell to its affine singular simplex. -/
def affineSingularChainLinearMap (n : ℕ) : OrderedSimplicialChain K R n →ₗ[R]
    ((TopCat.toSSet.obj (TopCat.of (Realization K))).chainComplex (ModuleCat.of R R)).X n :=
  linearCombination R fun c ↦ ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
    (R := ModuleCat.of R R) c.affineSingularSimplex).hom 1

variable {K R} in
/-- The linear map `affineSingularChainLinearMap` sends `a` times a cell `c` to the summand of
coefficient `a` at the affine singular simplex of `c`. -/
theorem affineSingularChainLinearMap_single {n : ℕ} (c : RealizationCell K n) (a : R) :
    affineSingularChainLinearMap K R n (single c a) =
      ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := ModuleCat.of R R) c.affineSingularSimplex).hom a := by
  rw [affineSingularChainLinearMap, linearCombination_single, ← LinearMap.map_smul,
    smul_eq_mul, mul_one]

/-- The affine singular chains commute with the boundaries: the singular boundary of the affine
chain of an ordered chain is the affine chain of its ordered boundary. -/
theorem d_comp_affineSingularChainLinearMap (n : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of (Realization K))).chainComplex
        (ModuleCat.of R R)).d (n + 1) n).hom ∘ₗ affineSingularChainLinearMap K R (n + 1) =
      affineSingularChainLinearMap K R n ∘ₗ OrderedSimplicialChain.boundary R n := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
    affineSingularChainLinearMap_single, OrderedSimplicialChain.boundary_single, map_sum,
    map_smul]
  rw [← ModuleCat.comp_apply, SSet.ιChainComplex_d]
  simp [← Int.cast_smul_eq_zsmul R]

/-- The **affine singular chain map** of `K` with coefficients in `R`: the chain map from the
ordered simplicial chains of `K` to the singular chains of its realization `|K|` that sends an
ordered cell to its affine singular simplex. -/
def affineSingularChainMap : orderedSimplicialChainComplex K R ⟶
    (TopCat.toSSet.obj (TopCat.of (Realization K))).chainComplex (ModuleCat.of R R) where
  f n := eqToHom (orderedSimplicialChainComplex_X R n) ≫
    ModuleCat.ofHom (affineSingularChainLinearMap K R n)
  comm' i j hij := by
    subst i
    rw [orderedSimplicialChainComplex_d]
    ext : 1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [d_comp_affineSingularChainLinearMap]

/-- In degree `n` the affine singular chain map is the linear map `affineSingularChainLinearMap`,
after the identification of ordered `n`-chains with the free module on the `n`-cells. -/
theorem affineSingularChainMap_f (n : ℕ) :
    (affineSingularChainMap K R).f n = eqToHom (orderedSimplicialChainComplex_X R n) ≫
      ModuleCat.ofHom (affineSingularChainLinearMap K R n) :=
  (rfl)

/-- Read on ordered `n`-chains, through the identification
`TauCeti.orderedSimplicialChainComplex_X`, the affine singular chain map in degree `n` is the
linear map `affineSingularChainLinearMap`. -/
@[simp]
theorem eqToHom_comp_affineSingularChainMap_f (n : ℕ) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (affineSingularChainMap K R).f n =
      ModuleCat.ofHom (affineSingularChainLinearMap K R n) := by
  rw [affineSingularChainMap_f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable {K R} in
/-- The affine singular chain map sends `a` times an `n`-cell `c` to the singular chain with
coefficient `a` at the affine singular simplex of `c`. -/
@[simp]
theorem affineSingularChainMap_f_single {n : ℕ} (c : RealizationCell K n) (a : R) :
    ((affineSingularChainMap K R).f n).hom
        ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom (single c a)) =
      ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := ModuleCat.of R R) c.affineSingularSimplex).hom a := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_comp_affineSingularChainMap_f,
    ModuleCat.hom_ofHom, affineSingularChainLinearMap_single]
end TauCeti

end
