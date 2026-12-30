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
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The affine singular simplex of an ordered face, and the affine singular chain maps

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

A subspace `S` of `|K|` that contains the closed simplex of `c` also contains those of its faces,
and the affine map of `c` with codomain restricted to `S`, read as a singular simplex of `S`, is
the affine singular simplex of `c` in `S`. Its `j`-th face is the affine singular simplex of
`c.face j` in `S`, or in any subspace `T ⊆ S` that contains the closed simplex of `c.face j`,
followed by the inclusion of `T` into `S`; the inclusion of `S` into `|K|` sends it to the
affine singular simplex of `c`. The polyhedra below and the skeleta of the CW
structure on `|K|` are such subspaces.

For a family `M` of finite vertex sets closed under nonempty subsets
(`PreAbstractSimplicialComplex`), the closed simplex of a cell of `M` lies in the polyhedron of `M`,
the subspace of `|K|` of the points whose barycentric support is in `M`. So the affine singular
simplices also give a chain map from the ordered chains supported on `M` to the singular chains of
that polyhedron; followed by the inclusion of the polyhedron into `|K|`, it is the absolute chain
map above. For `L ≤ M` it carries the chains supported on `L` into the singular chains of the
polyhedron of `L`, so it descends to a chain map from the relative ordered chains
`TauCeti.relativeOrderedSimplicialChainComplex K R M L` to the relative singular chains of the pair
of polyhedra `AbstractSimplicialComplex.realizationPolyhedronPair K h`, in Tau Ceti's form
`TopPair.singularChainComplex` (the object of `TopPair.singularChainComplexFunctor` by
`TopPair.singularChainComplexFunctor_obj_obj`). That the chain map on `M` commutes with the
differentials is checked after the inclusion into `|K|`, whose map of singular chains is injective.

The affine map is the composite of two homeomorphisms of Tau Ceti: the standard simplex with the
realization of the full complex on `Fin (n + 1)` (`realizationTopHomeomorphStdSimplex`), and that
realization with the closed simplex of the cell (`realizationTopHomeomorphFace`).

## Main definitions and results

* `AbstractSimplicialComplex.RealizationCell.affineSimplexMap`: the affine map of the standard
  simplex onto the closed simplex of a cell, with its barycentric coordinates at the vertices of
  the cell (`AbstractSimplicialComplex.RealizationCell.affineSimplexMap_apply_val_vertexEmbedding`)
  and off them.
* `PreAbstractSimplicialComplex.SimplicialMap.realizationMap_affineSimplexMap`: a simplicial map
  strictly increasing on a cell sends its affine map to the affine map of the image cell.
* `AbstractSimplicialComplex.RealizationCell.affineSingularSimplex`: the same map as a singular
  simplex of the realization.
* `AbstractSimplicialComplex.RealizationCell.δ_affineSingularSimplex`: its `j`-th face is the
  affine singular simplex of `c.face j`.
* `AbstractSimplicialComplex.RealizationCell.toSSet_map_realizationMap_affineSingularSimplex`: the
  realization of a simplicial map strictly increasing on a cell sends its affine singular simplex
  to that of the image cell.
* `TauCeti.affineSingularChainMap`: the chain map from ordered simplicial chains to singular
  chains of the realization, with its value on a multiple of a single cell
  (`TauCeti.affineSingularChainMap_f_single`), and its compatibility, followed by the singular
  chains of a continuous map, with moving chains to an equal degree
  (`TauCeti.XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap`). Its target is the
  chain complex of the singular simplicial set of `|K|`, which is `singularChains` by
  `TauCeti.singularChains_obj` (in
  `SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex`).
* `TauCeti.singularChains_map_realizationMap_affineSingularChainLinearMap`: the realization of a
  simplicial map strictly increasing on the cells of a chain sends its affine singular chain to
  the affine singular chain of its image under the chain map of the simplicial map.
* `AbstractSimplicialComplex.RealizationCell.affineSingularSimplexOn`: the affine singular simplex
  of a cell in a subspace `S` of `|K|` that contains its closed simplex, with its face formula
  `AbstractSimplicialComplex.RealizationCell.δ_affineSingularSimplexOn` and its images under the
  inclusion of `S` into `|K|` and under any map to another subspace that fixes every point
  (`AbstractSimplicialComplex.RealizationCell.toSSet_map_affineSingularSimplexOn_of_val`).
* `AbstractSimplicialComplex.RealizationCell.affineSimplexMap_mem_realizationPolyhedron`: the
  closed simplex of a cell of `M` lies in the polyhedron of `M`.
* `TauCeti.affineSingularChainLinearMapIn`: the affine singular chains, supported on `M`, in a
  subspace of `|K|` that contains the closed simplices of the cells of `M` of one dimension, with
  their boundary formula `TauCeti.d_comp_affineSingularChainLinearMapIn`.
* `TauCeti.affineSingularChainMapOn`: the chain map from the ordered chains supported on `M` to the
  singular chains of the polyhedron of `M`, with its value on a single cell
  (`TauCeti.affineSingularChainMapOn_f_single`) and its compatibility with the absolute map
  (`TauCeti.affineSingularChainMapOn_comp_chainComplexMap_subtypeVal`).
* `TauCeti.relativeAffineSingularChainMap`: for `L ≤ M`, the chain map from the relative ordered
  chains of `(M, L)` to the relative singular chains of the pair of polyhedra, compatible with the
  quotient maps on both sides
  (`TauCeti.relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap`), with its
  value on the class of a single cell (`TauCeti.relativeAffineSingularChainMap_f_mk`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.1, the map from simplicial
  to singular chains used for Theorem 2.27, and its relative form.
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
def affineSimplexMap (c : RealizationCell K n) : C(StdSimplex ℝ (Fin (n + 1)), Realization K) :=
  (ContinuousMap.mk Subtype.val continuous_subtypeVal).comp
    ((realizationTopHomeomorphFace K c.vertexEmbedding (by simp)).toContinuousMap.comp
      realizationTopHomeomorphStdSimplex.symm.toContinuousMap)

/-- The barycentric coordinates of the image of `w` under the affine map of a cell `c` are the
weights of `w` pushed forward along the vertex enumeration of `c`. -/
@[simp]
theorem affineSimplexMap_apply_val (c : RealizationCell K n) (w : StdSimplex ℝ (Fin (n + 1))) :
    (c.affineSimplexMap w).val = (w.map c.vertexEmbedding).weights := by
  have h : (realizationTopHomeomorphStdSimplex.symm w).val = w.weights :=
    Finsupp.ext (realizationTopHomeomorphStdSimplex_symm_apply_val w)
  simp [affineSimplexMap, realizationTopHomeomorphFace_val, h, StdSimplex.weights_map]

/-- The affine map of a cell sends the `i`-th vertex of the standard simplex to the `i`-th vertex
of the cell. -/
@[simp]
theorem affineSimplexMap_single (c : RealizationCell K n) (i : Fin (n + 1)) :
    c.affineSimplexMap (StdSimplex.single i) =
      _root_.AbstractSimplicialComplex.vertex K (c.vertexEmbedding i) := by
  apply Subtype.ext
  rw [affineSimplexMap_apply_val, StdSimplex.map_single, StdSimplex.weights_single,
    _root_.AbstractSimplicialComplex.vertex_val]

/-- The barycentric coordinate of the image of `w` under the affine map of a cell `c` at the
`i`-th vertex of `c` is the weight of `w` at `i`. -/
theorem affineSimplexMap_apply_val_vertexEmbedding (c : RealizationCell K n)
    (w : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (c.affineSimplexMap w).val (c.vertexEmbedding i) = w.weights i := by
  rw [affineSimplexMap_apply_val, StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective c.vertexEmbedding.injective _ _

/-- The barycentric coordinate of the image of `w` under the affine map of a cell `c` at a vertex
that is not a vertex of `c` is `0`. -/
theorem affineSimplexMap_apply_val_of_notMem_range (c : RealizationCell K n)
    (w : StdSimplex ℝ (Fin (n + 1))) {j : ι} (hj : j ∉ Set.range c.vertexEmbedding) :
    (c.affineSimplexMap w).val j = 0 := by
  rw [affineSimplexMap_apply_val, StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ hj

/-- The vertices of a `1`-cell with vertex set `{a, b}`, where `a < b`, are `a` and then `b`. -/
theorem vertexEmbedding_of_val_val_eq_pair {c : RealizationCell K 1} {a b : ι}
    (h : c.val.val = {a, b}) (hab : a < b) :
    c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b := by
  have h0 := c.vertexEmbedding_mem 0
  have h1 := c.vertexEmbedding_mem 1
  have hlt := c.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  rw [h] at h0 h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · exact absurd hlt (lt_asymm hab)
  · exact absurd hlt (lt_irrefl _)

/-- On a `1`-cell with vertex set `{a, b}`, where `a < b`, the image of `w` under the affine map
has barycentric coordinate `w₀` at `a`, `w₁` at `b` and `0` elsewhere. -/
theorem affineSimplexMap_apply_val_of_val_val_eq_pair {c : RealizationCell K 1} {a b : ι}
    (hc : c.val.val = {a, b}) (hab : a < b) (w : StdSimplex ℝ (Fin 2)) :
    (c.affineSimplexMap w).val =
      Finsupp.single a (w.weights 0) + Finsupp.single b (w.weights 1) := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_of_val_val_eq_pair hc hab
  rw [affineSimplexMap_apply_val, StdSimplex.weights_map, ← h0, ← h1]
  ext j
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Fin.sum_univ_two]

/-- On the `j`-th facet of the standard simplex, the affine map of a cell `c` is the affine map of
its face `c.face j`. -/
@[simp]
theorem affineSimplexMap_map_succAbove (c : RealizationCell K (n + 1)) (j : Fin (n + 2))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    c.affineSimplexMap (w.map j.succAbove) = (c.face j).affineSimplexMap w := by
  apply Subtype.ext
  rw [affineSimplexMap_apply_val, affineSimplexMap_apply_val, vertexEmbedding_face,
    StdSimplex.map_comp]

variable {κ : Type u} [LinearOrder κ] {L : AbstractSimplicialComplex κ} in
/-- A simplicial map strictly increasing on a cell `c` sends the affine map of `c` to the affine
map of the image cell. -/
theorem _root_.PreAbstractSimplicialComplex.SimplicialMap.realizationMap_affineSimplexMap
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : StrictMonoOn f (↑c.val.val : Set ι))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    f.realizationMap (c.affineSimplexMap w) = (c.map f hf.injOn).affineSimplexMap w := by
  apply Subtype.ext
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, affineSimplexMap_apply_val,
    affineSimplexMap_apply_val, StdSimplex.weights_map, StdSimplex.weights_map,
    ← Finsupp.mapDomain_comp, c.vertexEmbedding_map f hf]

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
    dsimp% (TopCat.of (Realization K)).toSSetObjEquiv _ c.affineSingularSimplex =
      c.affineSimplexMap := by
  rw [affineSingularSimplex_def, Equiv.apply_symm_apply]

-- `simp` uses the lemma above.
example (c : RealizationCell K n) :
    (TopCat.of (Realization K)).toSSetObjEquiv _ c.affineSingularSimplex = c.affineSimplexMap := by
  simp

/-- The `j`-th face of the affine singular simplex of a cell `c` is the affine singular simplex of
the face `c.face j` of `c` without its `j`-th vertex. -/
@[simp]
theorem δ_affineSingularSimplex (c : RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of (Realization K))).δ j c.affineSingularSimplex =
      (c.face j).affineSingularSimplex :=
  TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq _ j _ (c.affineSimplexMap_map_succAbove j)

variable {κ : Type u} [LinearOrder κ] {L : AbstractSimplicialComplex κ} in
/-- The realization of a simplicial map `f` strictly increasing on a cell `c` sends the affine
singular simplex of `c` to the affine singular simplex of the image cell. -/
theorem toSSet_map_realizationMap_affineSingularSimplex
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : StrictMonoOn f (↑c.val.val : Set ι)) :
    (TopCat.toSSet.map (TopCat.ofHom f.realizationMap)).app _ c.affineSingularSimplex =
      (c.map f hf.injOn).affineSingularSimplex := by
  rw [affineSingularSimplex_def, affineSingularSimplex_def,
    TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm]
  congr 1
  ext1 w
  rw [ContinuousMap.comp_apply, ConcreteCategory.hom_ofHom]
  exact f.realizationMap_affineSimplexMap c hf w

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
@[simp]
theorem affineSingularChainLinearMap_single {n : ℕ} (c : RealizationCell K n) (a : R) :
    affineSingularChainLinearMap K R n (single c a) =
      ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := ModuleCat.of R R) c.affineSingularSimplex).hom a := by
  rw [affineSingularChainLinearMap, linearCombination_single, ← LinearMap.map_smul,
    smul_eq_mul, mul_one]

variable {K R} in
/-- Moving to an equal degree, by the isomorphism `HomologicalComplex.XIsoOfEq` of the singular
chain complex of a space `Y`, the image under a map `g : |K| ⟶ Y` of the affine singular chain of
an ordered chain gives the image under `g` of the affine singular chain of the ordered chain moved
to that degree by `LinearEquiv.cast`. -/
theorem XIsoOfEq_hom_singularChains_map_affineSingularChainLinearMap {Y : TopCat.{u}}
    (g : TopCat.of (Realization K) ⟶ Y) {m n : ℕ} (h : m = n)
    (y : OrderedSimplicialChain K R m) :
    (((singularChains R).obj Y).XIsoOfEq h).hom.hom
        ((((singularChains R).map g).f m).hom (affineSingularChainLinearMap K R m y)) =
      (((singularChains R).map g).f n).hom (affineSingularChainLinearMap K R n
        (LinearEquiv.cast (R := R) (M := OrderedSimplicialChain K R) h y)) := by
  subst h
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_apply,
    LinearEquiv.cast_refl_apply]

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
@[reassoc (attr := simp)]
theorem eqToHom_comp_affineSingularChainMap_f (n : ℕ) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (affineSingularChainMap K R).f n =
      ModuleCat.ofHom (affineSingularChainLinearMap K R n) := by
  rw [affineSingularChainMap_f, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

-- `simp` uses the `_assoc` form of the lemma above on a longer composite.
example {n : ℕ} {M : ModuleCat.{u} R}
    (g : ((TopCat.toSSet.obj (TopCat.of (Realization K))).chainComplex
      (ModuleCat.of R R)).X n ⟶ M) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (affineSingularChainMap K R).f n ≫ g =
      ModuleCat.ofHom (affineSingularChainLinearMap K R n) ≫ g := by
  simp

variable {K R} in
/-- The affine singular chain map sends `a` times an `n`-cell `c` to the singular chain with
coefficient `a` at the affine singular simplex of `c`. -/
@[simp]
theorem affineSingularChainMap_f_single {n : ℕ} (c : RealizationCell K n) (a : R) :
    dsimp% ((affineSingularChainMap K R).f n).hom
        ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom (single c a)) =
      ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := ModuleCat.of R R) c.affineSingularSimplex).hom a := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_comp_affineSingularChainMap_f,
    ModuleCat.hom_ofHom, affineSingularChainLinearMap_single]

-- `simp` uses the lemma above.
example {n : ℕ} (c : RealizationCell K n) (a : R) :
    ((affineSingularChainMap K R).f n).hom
        ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom (single c a)) =
      ((TopCat.toSSet.obj (TopCat.of (Realization K))).ιChainComplex
        (R := ModuleCat.of R R) c.affineSingularSimplex).hom a := by
  simp

variable {K R} in
/-- **Naturality of the affine singular chains.** Let `f` be a simplicial map that is strictly
increasing on every cell in the support of an ordered chain `y`. Then the map of singular chains
of the realization of `f` sends the affine singular chain of `y` to the affine singular chain of
the image of `y` under the chain map of `f`. -/
theorem singularChains_map_realizationMap_affineSingularChainLinearMap {κ : Type u}
    [LinearOrder κ] {L : _root_.AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex)
    {n : ℕ} (y : OrderedSimplicialChain K R n)
    (hf : ∀ c ∈ y.support, StrictMonoOn f (↑c.val.val : Set ι)) :
    (((singularChains R).map (TopCat.ofHom f.realizationMap)).f n).hom
        (affineSingularChainLinearMap K R n y) =
      affineSingularChainLinearMap L R n (OrderedSimplicialChain.map R f n y) := by
  rw [← y.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
  refine (map_sum (((singularChains R).map (TopCat.ofHom f.realizationMap)).f n).hom _ _).trans
    (Finset.sum_congr rfl fun c hc ↦ ?_)
  rw [OrderedSimplicialChain.map_single_of_strictMonoOn f c (hf c hc),
    affineSingularChainLinearMap_single, affineSingularChainLinearMap_single,
    ← RealizationCell.toSSet_map_realizationMap_affineSingularSimplex f c (hf c hc)]
  exact singularChains_map_f_simplexChain _ _ _

end TauCeti

/-! ### The affine singular simplex in a subspace -/

namespace AbstractSimplicialComplex.RealizationCell

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  {S T : Set (Realization K)}

/-- If a subspace `S` of `|K|` contains the closed simplex of a cell `c`, it contains the closed
simplex of each face `c.face j`. -/
theorem affineSimplexMap_face_mem (c : RealizationCell K (n + 1))
    (hS : ∀ w, c.affineSimplexMap w ∈ S) (j : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    (c.face j).affineSimplexMap w ∈ S :=
  c.affineSimplexMap_map_succAbove j w ▸ hS _

/-- On the `j`-th facet of the standard simplex, the affine map of a cell `c` with codomain
restricted to `S` is that of its face `c.face j`. -/
theorem codRestrict_affineSimplexMap_map_succAbove (c : RealizationCell K (n + 1))
    (hS : ∀ w, c.affineSimplexMap w ∈ S) (j : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    c.affineSimplexMap.codRestrict S hS (w.map j.succAbove) =
      (c.face j).affineSimplexMap.codRestrict S (c.affineSimplexMap_face_mem hS j) w :=
  Subtype.ext <| by
    rw [ContinuousMap.coe_codRestrict_apply, ContinuousMap.coe_codRestrict_apply,
      affineSimplexMap_map_succAbove]

/-- The **affine singular simplex** of a cell `c` in a subspace `S` of `|K|` that contains the
closed simplex of `c`: the affine map of the standard simplex onto the closed simplex of `c`, with
codomain restricted to `S`, as a singular simplex of `S`. -/
def affineSingularSimplexOn (c : RealizationCell K n) (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌ :=
  ((TopCat.of S).toSSetObjEquiv _).symm (c.affineSimplexMap.codRestrict S hS)

/-- The affine singular simplex of `c` in `S` is the singular simplex of the affine map of `c`
with codomain restricted to `S`. -/
theorem affineSingularSimplexOn_def (c : RealizationCell K n)
    (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    c.affineSingularSimplexOn hS =
      ((TopCat.of S).toSSetObjEquiv _).symm (c.affineSimplexMap.codRestrict S hS) :=
  (rfl)

/-- The continuous map that the affine singular simplex of `c` in `S` stands for is the affine map
of `c` with codomain restricted to `S`. -/
@[simp]
theorem toSSetObjEquiv_affineSingularSimplexOn (c : RealizationCell K n)
    (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    dsimp% (TopCat.of S).toSSetObjEquiv _ (c.affineSingularSimplexOn hS) =
      c.affineSimplexMap.codRestrict S hS := by
  rw [affineSingularSimplexOn_def, Equiv.apply_symm_apply]

-- `simp` uses the lemma above.
example (c : RealizationCell K n) (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    (TopCat.of S).toSSetObjEquiv _ (c.affineSingularSimplexOn hS) =
      c.affineSimplexMap.codRestrict S hS := by
  simp

/-- The `j`-th face of the affine singular simplex of a cell `c` in `S` is the affine singular
simplex of the face `c.face j` in `S`. -/
@[simp]
theorem δ_affineSingularSimplexOn (c : RealizationCell K (n + 1))
    (hS : ∀ w, c.affineSimplexMap w ∈ S) (j : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of S)).δ j (c.affineSingularSimplexOn hS) =
      (c.face j).affineSingularSimplexOn (c.affineSimplexMap_face_mem hS j) :=
  TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq _ j _ (c.codRestrict_affineSimplexMap_map_succAbove hS j)

/-- The inclusion of `S` into `|K|` sends the affine singular simplex of a cell `c` in `S` to the
affine singular simplex of `c` in `|K|`. -/
@[simp]
theorem toSSet_map_subtypeVal_affineSingularSimplexOn (c : RealizationCell K n)
    (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))).app _
        (c.affineSingularSimplexOn hS) =
      c.affineSingularSimplex := by
  rw [affineSingularSimplexOn_def, TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm,
    affineSingularSimplex_def, ConcreteCategory.hom_ofHom]
  congr 1
  ext1 w
  rw [ContinuousMap.comp_apply, ContinuousMap.subtypeVal_apply,
    ContinuousMap.coe_codRestrict_apply]

/-- A continuous map `g` from `S` to `T`, two subspaces of `|K|`, that fixes every point sends the
affine singular simplex of a cell `c` in `S` to the affine singular simplex of `c` in `T`. -/
theorem toSSet_map_affineSingularSimplexOn_of_val (g : C(S, T)) (hg : ∀ x, (g x).val = x.val)
    (c : RealizationCell K n) (hS : ∀ w, c.affineSimplexMap w ∈ S)
    (hT : ∀ w, c.affineSimplexMap w ∈ T) :
    (TopCat.toSSet.map (TopCat.ofHom g)).app _ (c.affineSingularSimplexOn hS) =
      c.affineSingularSimplexOn hT := by
  rw [affineSingularSimplexOn_def, affineSingularSimplexOn_def,
    TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm, ConcreteCategory.hom_ofHom]
  congr 1
  ext1 w
  apply Subtype.ext
  rw [ContinuousMap.comp_apply, hg, ContinuousMap.coe_codRestrict_apply,
    ContinuousMap.coe_codRestrict_apply]

/-- For `S ⊆ T`, the inclusion of `S` into `T` sends the affine singular simplex of a cell `c` in
`S` to the affine singular simplex of `c` in `T`. -/
@[simp]
theorem toSSet_map_inclusion_affineSingularSimplexOn (hST : S ⊆ T) (c : RealizationCell K n)
    (hS : ∀ w, c.affineSimplexMap w ∈ S) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hST))).app _
        (c.affineSingularSimplexOn hS) =
      c.affineSingularSimplexOn (fun w ↦ hST (hS w)) :=
  toSSet_map_affineSingularSimplexOn_of_val _ (ContinuousMap.inclusion_apply_coe hST) c hS _

/-- For a subspace `T ⊆ S` of `|K|` that contains the closed simplex of the face `c.face j`, the
`j`-th face of the affine singular simplex of a cell `c` in `S` is the affine singular simplex of
`c.face j` in `T`, followed by the inclusion of `T` into `S`. -/
theorem δ_affineSingularSimplexOn_eq_toSSet_map_inclusion (c : RealizationCell K (n + 1))
    (hS : ∀ w, c.affineSimplexMap w ∈ S) (j : Fin (n + 2)) (hTS : T ⊆ S)
    (hT : ∀ w, (c.face j).affineSimplexMap w ∈ T) :
    (TopCat.toSSet.obj (TopCat.of S)).δ j (c.affineSingularSimplexOn hS) =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hTS))).app _
        ((c.face j).affineSingularSimplexOn hT) := by
  rw [δ_affineSingularSimplexOn, toSSet_map_inclusion_affineSingularSimplexOn]

end AbstractSimplicialComplex.RealizationCell

/-! ### The affine singular simplex in a polyhedron -/

namespace AbstractSimplicialComplex.RealizationCell

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {n : ℕ}
  {M : PreAbstractSimplicialComplex ι}

/-- The barycentric support of a point of the closed simplex of a cell `c` lies in the vertex set
of `c`. -/
theorem support_affineSimplexMap_subset (c : RealizationCell K n)
    (w : StdSimplex ℝ (Fin (n + 1))) : (c.affineSimplexMap w).val.support ⊆ c.val.val := by
  rw [affineSimplexMap_apply_val, StdSimplex.support_weights_map, ← c.image_vertexEmbedding]
  exact Finset.image_subset_image (Finset.subset_univ _)

/-- For a family `M` of finite vertex sets closed under nonempty subsets, the closed simplex of a
cell of `M` lies in the polyhedron of `M`: the support of each of its points is in `M`. -/
theorem affineSimplexMap_mem_realizationPolyhedron (c : RealizationCell K n) (hc : c.val.val ∈ M)
    (w : StdSimplex ℝ (Fin (n + 1))) : c.affineSimplexMap w ∈ realizationPolyhedron K M :=
  mem_realizationPolyhedron.mpr <|
    (M.isRelLowerSet_faces hc).2 (c.support_affineSimplexMap_subset w) (support_nonempty K _)

-- `simp` uses `δ_affineSingularSimplexOn` and `toSSet_map_subtypeVal_affineSingularSimplexOn`
-- in the polyhedron of `M`.
example (c : RealizationCell K (n + 1)) (hc : c.val.val ∈ M) (j : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of (realizationPolyhedron K M))).δ j
        (c.affineSingularSimplexOn (c.affineSimplexMap_mem_realizationPolyhedron hc)) =
      (c.face j).affineSingularSimplexOn
        ((c.face j).affineSimplexMap_mem_realizationPolyhedron (c.val_val_face_mem hc j)) := by
  simp

example (c : RealizationCell K n) (hc : c.val.val ∈ M) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (realizationPolyhedron K M)))).app _
        (c.affineSingularSimplexOn (c.affineSimplexMap_mem_realizationPolyhedron hc)) =
      c.affineSingularSimplex := by
  simp

end AbstractSimplicialComplex.RealizationCell

/-! ### The affine singular chain map of a pair -/

namespace TauCeti

open _root_.AbstractSimplicialComplex OrderedSimplicialChain

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {R : Type u} [Ring R] {M : PreAbstractSimplicialComplex ι} {S : Set (Realization K)}

variable (R M) in
/-- The **affine singular chains in a subspace**: for a subspace `S` of `|K|` that contains the
closed simplex of every `k`-cell of `M`, the linear map from the ordered `k`-chains supported on
`M` to the singular `k`-chains of `S` that sends a cell to its affine singular simplex in `S`. -/
def affineSingularChainLinearMapIn (k : ℕ)
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    supportedOn K R M k →ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of S)).chainComplex (ModuleCat.of R R)).X k :=
  open scoped Classical in
  linearCombination R (fun c : RealizationCell K k ↦ if hc : c.val.val ∈ M then
      ((TopCat.toSSet.obj (TopCat.of S)).ιChainComplex
        (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hS c hc))).hom 1
      else 0) ∘ₗ
    (supportedOn K R M k).subtype

/-- The affine singular chains in `S` send `a` times a cell `c` of `M` to the chain with
coefficient `a` at the affine singular simplex of `c` in `S`. -/
-- Not `@[simp]`: the type of the linear map in its left-hand side contains projections, such as
-- the carriers of `TopCat.of S` and of `ModuleCat.of R R`, that `simp` reduces in the goal but not
-- in the keys of a lemma, so `simp` would never try it. The proofs use it with `rw`.
theorem affineSingularChainLinearMapIn_single {k : ℕ}
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S)
    (c : RealizationCell K k) (hc : c.val.val ∈ M) (a : R) :
    affineSingularChainLinearMapIn R M k hS ⟨single c a, single_mem_supportedOn hc a⟩ =
      ((TopCat.toSSet.obj (TopCat.of S)).ιChainComplex
        (R := ModuleCat.of R R) (c.affineSingularSimplexOn (hS c hc))).hom a := by
  rw [affineSingularChainLinearMapIn, LinearMap.comp_apply, Submodule.subtype_apply,
    linearCombination_single, dite_eq_left_of_eq_true (eq_true hc), ← LinearMap.map_smul,
    smul_eq_mul, mul_one]

/-- The inclusion of `S` into `|K|` carries the affine singular chain in `S` of a chain supported
on `M` to its affine singular chain in `|K|`. -/
theorem chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn {k : ℕ}
    (hS : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
        (ModuleCat.of R R)).f k).hom ∘ₗ affineSingularChainLinearMapIn R M k hS =
      affineSingularChainLinearMap K R k ∘ₗ (supportedOn K R M k).subtype :=
  supportedOn_hom_ext fun c hc a ↦ by
    rw [LinearMap.comp_apply, affineSingularChainLinearMapIn_single hS c hc,
      ← ModuleCat.comp_apply,
      SSet.ι_chainComplexMap_f, RealizationCell.toSSet_map_subtypeVal_affineSingularSimplexOn]
    exact (affineSingularChainLinearMap_single c a).symm

/-- The affine singular chains in `S` commute with the boundaries, when `S` contains the closed
simplices of the cells of `M` in degrees `k + 1` and `k`. -/
theorem d_comp_affineSingularChainLinearMapIn {k : ℕ}
    (hS₁ : ∀ c : RealizationCell K (k + 1), c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S)
    (hS₀ : ∀ c : RealizationCell K k, c.val.val ∈ M → ∀ w, c.affineSimplexMap w ∈ S) :
    (((TopCat.toSSet.obj (TopCat.of S)).chainComplex (ModuleCat.of R R)).d (k + 1) k).hom ∘ₗ
        affineSingularChainLinearMapIn R M (k + 1) hS₁ =
      affineSingularChainLinearMapIn R M k hS₀ ∘ₗ boundaryOn M k := by
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal S)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  have hinj := (ModuleCat.mono_iff_injective ((SSet.chainComplexMap (TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.subtypeVal S))) (ModuleCat.of R R)).f k)).mp inferInstance
  refine LinearMap.ext fun x ↦ hinj ?_
  have h₁ := LinearMap.congr_fun
    (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn (R := R) hS₀)
    (boundaryOn M k x)
  have h₂ := LinearMap.congr_fun
    (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn (R := R) hS₁) x
  have h₃ := LinearMap.congr_fun (d_comp_affineSingularChainLinearMap K R k) x.val
  have h₄ := congrArg
    (fun f ↦ ModuleCat.Hom.hom f (affineSingularChainLinearMapIn R M (k + 1) hS₁ x))
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S)))
        (ModuleCat.of R R)).comm (k + 1) k)
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, coe_boundaryOn_apply,
    ModuleCat.hom_comp] at h₁ h₂ h₃ h₄ ⊢
  rw [← h₄, h₂, h₃, h₁]

variable (K R M)

/-- The **affine singular chain map** of a family `M` of faces closed under nonempty subsets: the
chain map from the ordered simplicial chains of `K` supported on `M` to the singular chains of the
polyhedron of `M` that sends a cell of `M` to its affine singular simplex. -/
def affineSingularChainMapOn : orderedSimplicialChainComplexOn K R M ⟶
    (TopCat.toSSet.obj (TopCat.of (realizationPolyhedron K M))).chainComplex
      (ModuleCat.of R R) where
  f n := ModuleCat.ofHom (affineSingularChainLinearMapIn R M n
    fun c hc ↦ c.affineSimplexMap_mem_realizationPolyhedron hc)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d]
    refine ModuleCat.hom_ext ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    exact d_comp_affineSingularChainLinearMapIn _ _

variable {K R M}

/-- In degree `n` the affine singular chain map of `M` is `affineSingularChainLinearMapIn` for the
polyhedron of `M`. -/
theorem affineSingularChainMapOn_f (n : ℕ) :
    (affineSingularChainMapOn K R M).f n =
      ModuleCat.ofHom (affineSingularChainLinearMapIn R M n
        fun c hc ↦ c.affineSimplexMap_mem_realizationPolyhedron hc) :=
  (rfl)

/-- The affine singular chain map of `M` sends `a` times a cell `c` of `M` to the singular chain
of the polyhedron of `M` with coefficient `a` at the affine singular simplex of `c`. -/
theorem affineSingularChainMapOn_f_single {n : ℕ} (c : RealizationCell K n)
    (hc : c.val.val ∈ M) (a : R) :
    ((affineSingularChainMapOn K R M).f n).hom ⟨single c a, single_mem_supportedOn hc a⟩ =
      ((TopCat.toSSet.obj
        (TopCat.of (realizationPolyhedron K M))).ιChainComplex
        (R := ModuleCat.of R R)
          (c.affineSingularSimplexOn (c.affineSimplexMap_mem_realizationPolyhedron hc))).hom a := by
  rw [affineSingularChainMapOn_f, ModuleCat.hom_ofHom, affineSingularChainLinearMapIn_single _ c hc]

/-- The affine singular chain map of `M`, followed by the inclusion of the polyhedron of `M` into
`|K|`, is the inclusion of the chains supported on `M` into all chains followed by the affine
singular chain map of `K`. -/
theorem affineSingularChainMapOn_comp_chainComplexMap_subtypeVal :
    affineSingularChainMapOn K R M ≫ SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.subtypeVal (realizationPolyhedron K M))))
        (ModuleCat.of R R) =
      orderedSimplicialChainComplexOnι R M ≫ affineSingularChainMap K R := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, affineSingularChainMapOn_f,
    orderedSimplicialChainComplexOnι_f, affineSingularChainMap_f, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact LinearMap.congr_fun (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn _) x

/-- The elementwise form of `affineSingularChainMapOn_comp_chainComplexMap_subtypeVal`: the
inclusion of the polyhedron of `M` into `|K|` carries the affine singular chain in the polyhedron
of a chain supported on `M` to its affine singular chain in `|K|`. -/
theorem singularChains_map_subtypeVal_affineSingularChainMapOn {n : ℕ}
    (x : supportedOn K R M n) :
    (((singularChains R).map (TopCat.ofHom
        (ContinuousMap.subtypeVal (realizationPolyhedron K M)))).f n).hom
        (((affineSingularChainMapOn K R M).f n).hom x) =
      affineSingularChainLinearMap K R n x := by
  rw [affineSingularChainMapOn_f, ModuleCat.hom_ofHom]
  exact LinearMap.congr_fun (chainComplexMap_subtypeVal_comp_affineSingularChainLinearMapIn _) x

variable {L : PreAbstractSimplicialComplex ι}

/-- For `L ≤ M`, the affine singular chain map of `M` restricted to the chains supported on `L` is
that of `L` followed by the inclusion of the polyhedron of `L` into that of `M`. -/
@[reassoc]
theorem orderedSimplicialChainComplexOnInclusion_comp_affineSingularChainMapOn (h : L ≤ M) :
    orderedSimplicialChainComplexOnInclusion R h ≫ affineSingularChainMapOn K R M =
      affineSingularChainMapOn K R L ≫ SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion (realizationPolyhedron_mono (K := K) h)))) (ModuleCat.of R R) := by
  ext n : 1
  refine ModuleCat.hom_ext (supportedOn_hom_ext fun c hc a ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, orderedSimplicialChainComplexOnInclusion_f_apply,
    affineSingularChainMapOn_f_single c hc, ← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f,
    RealizationCell.toSSet_map_inclusion_affineSingularSimplexOn (realizationPolyhedron_mono h) c]
  exact affineSingularChainMapOn_f_single c (mem_of_le_of_mem h hc) a

variable (R) (h : L ≤ M)

/-- The affine singular chain map of `M`, followed by the quotient map to the relative singular
chains of the pair of polyhedra `(|M|, |L|)`, vanishes on the chains supported on `L`. -/
theorem orderedSimplicialChainComplexOnInclusion_comp_affineSingularChainMapOn_comp_π :
    orderedSimplicialChainComplexOnInclusion R h ≫ affineSingularChainMapOn K R M ≫
        (realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R) = 0 := by
  -- The steps are chained by `Eq.trans`: the singular chains of the polyhedron of `M` are the
  -- source of the quotient map of the pair only up to unfolding `TopPair.toSSetPair`, so
  -- `rw` cannot rewrite inside the composite.
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg
    (· ≫ (realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R))
    (orderedSimplicialChainComplexOnInclusion_comp_affineSingularChainMapOn h)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (affineSingularChainMapOn K R L ≫ ·) (SSetPair.chainComplex_condition
    (TopPair.toSSetPair.obj (realizationPolyhedronPair K h)) (ModuleCat.of R R))).trans ?_
  exact Limits.comp_zero

/-- The **relative affine singular chain map** of a pair `L ≤ M`: the chain map from the relative
ordered simplicial chains of `(M, L)` to the relative singular chains of the pair of polyhedra
`(|M|, |L|)` that sends the class of a cell of `M` to the class of its affine singular simplex.
It is the map that the affine singular chain map of `M` induces on the quotients. -/
def relativeAffineSingularChainMap : relativeOrderedSimplicialChainComplex K R M L ⟶
    (realizationPolyhedronPair K h).singularChainComplex (ModuleCat.of R R) :=
  (relativeOrderedSimplicialChainComplexShortComplex_shortExact R h).gIsCokernel.desc
    (Limits.CokernelCofork.ofπ _
      (orderedSimplicialChainComplexOnInclusion_comp_affineSingularChainMapOn_comp_π R h))

variable {R}

/-- The relative affine singular chain map is compatible with the quotient maps from absolute to
relative chains: on the class of a chain supported on `M`, it is the class of the affine singular
chain of that chain in the polyhedron of `M`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap :
    relativeOrderedSimplicialChainComplexπ R M L ≫ relativeAffineSingularChainMap R h =
      affineSingularChainMapOn K R M ≫
        (realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R) :=
  (relativeOrderedSimplicialChainComplexShortComplex_shortExact R h).gIsCokernel.fac _
    Limits.WalkingParallelPair.one

/-- `relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap` followed by a
further morphism `g`. -/
-- Written out, not generated by `@[reassoc]`: an object of the statement is written in two
-- forms that agree only by unfolding, so `Category.assoc` does not match there and the
-- generated form keeps a composite `(_ ≫ _) ≫ g` on the right side.
@[simp]
theorem relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap_assoc
    {Z : ChainComplex (ModuleCat R) ℕ} (g : _ ⟶ Z) :
    relativeOrderedSimplicialChainComplexπ R M L ≫ relativeAffineSingularChainMap R h ≫ g =
      affineSingularChainMapOn K R M ≫
        (realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R) ≫ g :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap h)
      g).trans (Category.assoc _ _ _)

/-- The elementwise form of
`relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap`: the relative affine
singular chain map sends the class of a chain supported on `M` to the class of its affine singular
chain in the polyhedron of `M`. -/
theorem relativeAffineSingularChainMap_f_quotientMk {n : ℕ} (x : supportedOn K R M n) :
    ((relativeAffineSingularChainMap R h).f n).hom (Submodule.Quotient.mk x) =
      (((realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R)).f n).hom
        (((affineSingularChainMapOn K R M).f n).hom x) := by
  have := congrArg (fun φ ↦ (φ.f n).hom x)
    (relativeOrderedSimplicialChainComplexπ_comp_relativeAffineSingularChainMap (K := K) h)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    relativeOrderedSimplicialChainComplexπ_f_apply] at this
  exact this

/-- The relative affine singular chain map sends the class of `a` times a cell `c` of `M` to the
class of the singular chain with coefficient `a` at the affine singular simplex of `c` in the
polyhedron of `M`. -/
theorem relativeAffineSingularChainMap_f_mk {n : ℕ} (c : RealizationCell K n)
    (hc : c.val.val ∈ M) (a : R) :
    ((relativeAffineSingularChainMap R h).f n).hom
        (Submodule.Quotient.mk ⟨single c a, single_mem_supportedOn hc a⟩) =
      (((realizationPolyhedronPair K h).singularChainComplexπ (ModuleCat.of R R)).f n).hom
        (((TopCat.toSSet.obj
          (TopCat.of (realizationPolyhedron K M))).ιChainComplex
          (R := ModuleCat.of R R)
            (c.affineSingularSimplexOn
              (c.affineSimplexMap_mem_realizationPolyhedron hc))).hom a) :=
  (relativeAffineSingularChainMap_f_quotientMk h _).trans
    (congrArg _ (affineSingularChainMapOn_f_single c hc a))

end TauCeti

end
