/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.IsPseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
public import SymplecticGeometry.Topology.PL.Triangulation.Prod

/-!
# Products of cells

The **product** `SymplecticGeometry.PLCell.prod X Y` of cells is `X × Y`, triangulated by the
product of the triangulations (`SymplecticGeometry.OrderedTriangulation.prod`), with strata
indexed by `X.Idx × Y.Idx` under the product order: the stratum of `(x, y)` is the pair of the
strata of `x` and `y`, the subcomplex of `(s, t)` is the staircase product of those of `s` and `t`,
and its dimension is `X.dim s + Y.dim t`. Its pseudomanifold conditions are those of staircase
products (`PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`), and its
stratification is the product of those of the factors
(`SymplecticGeometry.PLCell.isStratification_prod`, by `TauCeti.IsStratification.prodMap`). The
two projections are piecewise linear (`SymplecticGeometry.PLCell.isPLMap_prod_fst`), and send
each stratum into a stratum (`SymplecticGeometry.PLCell.prod_stratum`). The symmetry
`X × Y ≃ Y × X` and the associator `(X × Y) × Z ≃ X × (Y × Z)` are isomorphisms of cells
(`SymplecticGeometry.PLCell.prodComm`, `SymplecticGeometry.PLCell.prodAssoc`), over Mathlib's
`OrderIso.prodComm` and `OrderIso.prodAssoc` on the indices of the strata.

The face of a product of cells at `(s, t)` is isomorphic to the product of the faces at `s` and
at `t` (`SymplecticGeometry.PLCell.faceProdIso`; see Pardon [Pardon2016, §8.7.2]): the closed
stratum of `(s, t)` is the product of the closed strata
(`SymplecticGeometry.PLCell.prod_preimage_Iic`), the union of the closed strata below it is
`∂X_s × Y_t ∪ X_s × ∂Y_t` (`SymplecticGeometry.PLCell.prod_preimage_Iio`), and in barycentric
coordinates the isomorphism is the realization of the simplicial map that splits each vertex of the
face of the staircase product into its two coordinates.

## Main definitions

* `SymplecticGeometry.PLCell.prod`: the product of two cells.
* `SymplecticGeometry.PLCell.prodComm`, `SymplecticGeometry.PLCell.prodAssoc`: the symmetry and
  the associator of products of cells, as isomorphisms of cells.
* `SymplecticGeometry.PLCell.faceProdVertexEmb`: the splitting of the vertices of the face of a
  product of cells into pairs of vertices of the faces of the factors.
* `SymplecticGeometry.PLCell.faceProdIso`: the face of a product of cells at `(s, t)` is
  isomorphic to the product of the faces at `s` and at `t`.

## Main results

* `SymplecticGeometry.PLCell.isPLMap_prod_fst`, `SymplecticGeometry.PLCell.isPLMap_prod_snd`:
  the projections from a product of cells are piecewise linear.
* `SymplecticGeometry.PLCell.prod_e_symm_prodComm_val`,
  `SymplecticGeometry.PLCell.prod_e_symm_prodAssoc_val`: in barycentric coordinates, the symmetry
  and the associator are the realizations of the maps that exchange and reassociate the
  coordinates of the vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

noncomputable section

open CategoryTheory Set

namespace SymplecticGeometry

universe u

namespace PLCell

variable (X : PLCell.{u})

/-! ### Products of cells -/

section Prod

variable (X Y : PLCell.{u})

/-- The boundary subcomplex of the staircase product of the subcomplexes of the strata `s` of `X`
and `t` of `Y` is the union of the staircase products of the subcomplexes of the pairs of strata
below `(s, t)`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_subcomplex_iff (s : X.Idx) (t : Y.Idx)
    (σ : Finset (X.triangulation.ι ×ₗ Y.triangulation.ι)) :
    σ ∈ ((X.subcomplex s).orderedProdLex (Y.subcomplex t)).pseudomanifoldBoundary
        (X.dim s + Y.dim t) ↔
      ∃ u < (s, t), σ ∈ (X.subcomplex u.1).orderedProdLex (Y.subcomplex u.2) := by
  rw [PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff
    (X.isPseudomanifold s).isPure (Y.isPseudomanifold t).isPure,
    X.mem_pseudomanifoldBoundary_iff, Y.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hσ, ⟨u, hu, hσu⟩ | ⟨v, hv, hσv⟩⟩
    · have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ
      exact ⟨(u, t), Prod.mk_lt_mk_iff_left.mpr hu,
        (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr ⟨hσu, h.2⟩⟩
    · have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ
      exact ⟨(s, v), Prod.mk_lt_mk_iff_right.mpr hv,
        (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr ⟨h.1, hσv⟩⟩
  · rintro ⟨⟨u, v⟩, huv, hσ⟩
    have hσ' := PreAbstractSimplicialComplex.orderedProdLex_mono
      (X.subcomplex_mono huv.le.1) (Y.subcomplex_mono huv.le.2) hσ
    have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ').mp hσ
    refine ⟨hσ', ?_⟩
    rcases Prod.lt_iff.mp huv with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact Or.inl ⟨u, hu, h.1⟩
    · exact Or.inr ⟨v, hv, h.2⟩

/-- The **product** of cells `X` and `Y`: the space `X × Y`, triangulated by the product of the
triangulations (`OrderedTriangulation.prod`) and stratified by `X.Idx × Y.Idx` with the product
order, the stratum of `(x, y)` being `(X.stratum x, Y.stratum y)`. The subcomplex of `(s, t)` is
the staircase product of the subcomplexes of `s` in `X` and of `t` in `Y`, of dimension
`X.dim s + Y.dim t`; its pseudomanifold conditions are those of staircase products
(`PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`,
`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`). The body is
exposed so that the underlying space and the index poset are the products by definition, and
`implicit_reducible` so that they unfold to the products when implicit arguments are unified, as
when `simp` rewrites points and strata of the product with Mathlib's lemmas on products. -/
@[expose, implicit_reducible]
protected def prod : PLCell.{u} where
  carrier := X × Y
  triangulation := X.triangulation.prod Y.triangulation
  Idx := X.Idx × Y.Idx
  stratum := Prod.map X.stratum Y.stratum
  subcomplex s := (X.subcomplex s.1).orderedProdLex (Y.subcomplex s.2)
  subcomplex_le s := by
    rw [OrderedTriangulation.prod_K,
      AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.orderedProdLex_mono (X.subcomplex_le s.1)
      (Y.subcomplex_le s.2)
  stratum_le_iff p s := by
    rw [Prod.le_def, Prod.map_fst, Prod.map_snd, X.stratum_le_iff, Y.stratum_le_iff]
    exact (OrderedTriangulation.prod_e_symm_mem_realizationPolyhedron_orderedProdLex_iff _ _ p).symm
  closure_preimage_singleton := fun ⟨s, t⟩ => by
    rw [← singleton_prod_singleton, preimage_prod_map_prod, closure_prod_eq,
      X.closure_preimage_singleton, Y.closure_preimage_singleton, Iic_prod_eq,
      preimage_prod_map_prod]
  dim s := X.dim s.1 + Y.dim s.2
  isPseudomanifold s := (X.isPseudomanifold s.1).orderedProdLex (Y.isPseudomanifold s.2)
  mem_pseudomanifoldBoundary_iff s σ :=
    mem_pseudomanifoldBoundary_orderedProdLex_subcomplex_iff X Y s.1 s.2 σ

variable {X Y}

/-- The triangulation of the product of cells is the product of their triangulations. -/
theorem prod_triangulation :
    (X.prod Y).triangulation = X.triangulation.prod Y.triangulation :=
  (rfl)

/-- The stratum map of the product of cells is the product of the stratum maps of the
factors. -/
theorem prod_stratum_eq :
    (X.prod Y).stratum = (Prod.map X.stratum Y.stratum : X.prod Y → (X.prod Y).Idx) :=
  (rfl)

/-- The stratification of the product of cells is the product of the stratifications of the
factors (`TauCeti.IsStratification.prodMap`). -/
theorem isStratification_prod :
    (X.prod Y).isStratification = X.isStratification.prodMap Y.isStratification :=
  (rfl)

/-- The stratum of a point of the product of cells is the pair of the strata of its
coordinates. -/
theorem prod_stratum (p : X.prod Y) :
    (X.prod Y).stratum p = ((X.stratum p.1, Y.stratum p.2) : X.Idx × Y.Idx) :=
  (rfl)

/-- A point of the product of cells lies in the closed stratum of `s` exactly when its first
coordinate lies in the closed stratum of `s.1` and its second in that of `s.2`. -/
@[simp]
theorem prod_stratum_le_iff {p : X.prod Y} {s : (X.prod Y).Idx} :
    (X.prod Y).stratum p ≤ s ↔
      X.stratum p.1 ≤ (s : X.Idx × Y.Idx).1 ∧ Y.stratum p.2 ≤ (s : X.Idx × Y.Idx).2 :=
  Iff.rfl

/-- The closed stratum of `(s, t)` in the product of cells is the product of the closed strata of
`s` in `X` and of `t` in `Y`. -/
theorem prod_preimage_Iic (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).stratum ⁻¹' Iic ((s, t) : (X.prod Y).Idx) =
      (X.stratum ⁻¹' Iic s) ×ˢ (Y.stratum ⁻¹' Iic t) :=
  ext fun _ ↦ prod_stratum_le_iff

/-- A point of the product of cells lies in a stratum strictly below `(s, t)` exactly when either
its first coordinate lies strictly below `s` and its second coordinate below `t`, or its first
coordinate lies below `s` and its second strictly below `t`: the union of the closed strata
below `(s, t)` is `∂X_s × Y_t ∪ X_s × ∂Y_t`. -/
theorem prod_preimage_Iio (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).stratum ⁻¹' Iio ((s, t) : (X.prod Y).Idx) =
      (X.stratum ⁻¹' Iio s) ×ˢ (Y.stratum ⁻¹' Iic t) ∪
        (X.stratum ⁻¹' Iic s) ×ˢ (Y.stratum ⁻¹' Iio t) :=
  ext fun _ ↦ Prod.lt_iff

/-- The first coordinate of the stratum of a point of the product of cells is the stratum of the
point's first coordinate. -/
@[simp]
theorem fst_prod_stratum (p : X.prod Y) :
    ((X.prod Y).stratum p : X.Idx × Y.Idx).1 = X.stratum p.1 :=
  (rfl)

/-- The second coordinate of the stratum of a point of the product of cells is the stratum of the
point's second coordinate. -/
@[simp]
theorem snd_prod_stratum (p : X.prod Y) :
    ((X.prod Y).stratum p : X.Idx × Y.Idx).2 = Y.stratum p.2 :=
  (rfl)

/-- A point of the product of cells lies in the open stratum of `s` exactly when its first
coordinate lies in the open stratum of `s.1` and its second in that of `s.2`. -/
@[simp]
theorem prod_stratum_eq_iff {p : X.prod Y} {s : (X.prod Y).Idx} :
    (X.prod Y).stratum p = s ↔
      X.stratum p.1 = (s : X.Idx × Y.Idx).1 ∧ Y.stratum p.2 = (s : X.Idx × Y.Idx).2 :=
  Prod.ext_iff

/-- The greatest stratum of the product of cells is the pair of the greatest strata. -/
theorem prod_top : (⊤ : (X.prod Y).Idx) = ((⊤, ⊤) : X.Idx × Y.Idx) :=
  (rfl)

/-- The greatest stratum of the product of cells lies over the greatest stratum of the first
factor. -/
@[simp]
theorem fst_top_prod : ((⊤ : (X.prod Y).Idx) : X.Idx × Y.Idx).1 = ⊤ :=
  (rfl)

/-- The greatest stratum of the product of cells lies over the greatest stratum of the second
factor. -/
@[simp]
theorem snd_top_prod : ((⊤ : (X.prod Y).Idx) : X.Idx × Y.Idx).2 = ⊤ :=
  (rfl)

/-- The subcomplex of the stratum `s` of the product of cells is the staircase product of the
subcomplexes of `s.1` in `X` and of `s.2` in `Y`. -/
theorem prod_subcomplex (s : (X.prod Y).Idx) :
    (X.prod Y).subcomplex s =
      (X.subcomplex (s : X.Idx × Y.Idx).1).orderedProdLex (Y.subcomplex (s : X.Idx × Y.Idx).2) :=
  (rfl)

/-- The stratum `s` of the product of cells has dimension `X.dim s.1 + Y.dim s.2`. -/
@[simp]
theorem prod_dim (s : (X.prod Y).Idx) :
    (X.prod Y).dim s = X.dim (s : X.Idx × Y.Idx).1 + Y.dim (s : X.Idx × Y.Idx).2 :=
  (rfl)

/-- `prod_subcomplex` for a stratum given as a pair `(s, t)`. `simp [prod_subcomplex]` does not
prove this: it reaches two sides that print alike but that it cannot identify. -/
@[simp]
theorem prod_subcomplex_mk (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).subcomplex ((s, t) : (X.prod Y).Idx) =
      (X.subcomplex s).orderedProdLex (Y.subcomplex t) :=
  (rfl)

/-- The first projection from the product of cells is piecewise linear. -/
theorem isPLMap_prod_fst :
    (X.prod Y).triangulation.IsPLMap X.triangulation (Prod.fst : X.prod Y → X) := by
  rw [prod_triangulation]
  exact OrderedTriangulation.isPLMap_fst _ _

/-- The second projection from the product of cells is piecewise linear. -/
theorem isPLMap_prod_snd :
    (X.prod Y).triangulation.IsPLMap Y.triangulation (Prod.snd : X.prod Y → Y) := by
  rw [prod_triangulation]
  exact OrderedTriangulation.isPLMap_snd _ _

end Prod

/-! ### The symmetry and the associator of products of cells -/

section ProdIso

variable (Y Z : PLCell.{u})

/-- The **symmetry** of products of cells: `X × Y ≃ Y × X`, `(x, y) ↦ (y, x)`, as an isomorphism
of cells. It is the symmetry of products of triangulations (`OrderedTriangulation.prodComm`) on
the points, and the swap `OrderIso.prodComm` on the indices of the strata. -/
def prodComm : X.prod Y ⟶ Y.prod X where
  toPLHomeomorph := OrderedTriangulation.prodComm X.triangulation Y.triangulation
  idxIso := (OrderIso.prodComm : X.Idx × Y.Idx ≃o Y.Idx × X.Idx)
  stratum_apply' p := by
    rw [OrderedTriangulation.coe_prodComm, OrderIso.prodComm_apply]
    simp [prod_stratum]

/-- The **associator** of products of cells: `(X × Y) × Z ≃ X × (Y × Z)`, as an isomorphism of
cells. It is the associator of products of triangulations (`OrderedTriangulation.prodAssoc`) on
the points, and `OrderIso.prodAssoc` on the indices of the strata. -/
def prodAssoc : (X.prod Y).prod Z ⟶ X.prod (Y.prod Z) where
  toPLHomeomorph := OrderedTriangulation.prodAssoc X.triangulation Y.triangulation Z.triangulation
  idxIso := OrderIso.prodAssoc X.Idx Y.Idx Z.Idx
  stratum_apply' p := by
    rw [OrderedTriangulation.coe_prodAssoc, OrderIso.prodAssoc_apply]
    simp [prod_stratum]

@[simp]
theorem prodComm_toPLHomeomorph :
    (prodComm X Y).toPLHomeomorph =
      OrderedTriangulation.prodComm X.triangulation Y.triangulation :=
  (rfl)

theorem prodComm_idxIso :
    (prodComm X Y).idxIso = (OrderIso.prodComm : X.Idx × Y.Idx ≃o Y.Idx × X.Idx) :=
  (rfl)

-- `prodComm_idxIso` and `prodAssoc_idxIso` are not `@[simp]`: their right sides are order
-- isomorphisms of `X.Idx × Y.Idx` taken at the type `(X.prod Y).Idx`, and the simp lemmas of
-- `OrderIso.prodComm` and `OrderIso.prodAssoc` do not apply to them there. The `@[simp]` lemmas
-- at the end of this section give the coordinates of the images instead.

@[simp]
theorem coe_prodComm : ⇑(prodComm X Y) = (Prod.swap : X × Y → Y × X) := by
  rw [← Iso.coe_toPLHomeomorph, toPLHomeomorph_hom, prodComm_toPLHomeomorph,
    OrderedTriangulation.coe_prodComm]

/-- The inverse of the symmetry `prodComm X Y` is the symmetry `prodComm Y X`. -/
@[simp]
theorem inv_prodComm : inv (prodComm X Y) = prodComm Y X :=
  IsIso.inv_eq_of_hom_inv_id (ConcreteCategory.hom_ext _ _ fun p => by simp)

@[simp]
theorem prodAssoc_toPLHomeomorph :
    (prodAssoc X Y Z).toPLHomeomorph =
      OrderedTriangulation.prodAssoc X.triangulation Y.triangulation Z.triangulation :=
  (rfl)

theorem prodAssoc_idxIso : (prodAssoc X Y Z).idxIso = OrderIso.prodAssoc X.Idx Y.Idx Z.Idx :=
  (rfl)

@[simp]
theorem coe_prodAssoc : ⇑(prodAssoc X Y Z) = Equiv.prodAssoc X Y Z := by
  rw [← Iso.coe_toPLHomeomorph, toPLHomeomorph_hom, prodAssoc_toPLHomeomorph,
    OrderedTriangulation.coe_prodAssoc]

/-- The inverse of the associator `prodAssoc X Y Z` is the inverse of the associator of
products of types on points. -/
@[simp]
theorem coe_inv_prodAssoc : ⇑(inv (prodAssoc X Y Z)) = (Equiv.prodAssoc X Y Z).symm :=
  funext fun p => by rw [Equiv.eq_symm_apply, ← coe_prodAssoc, IsIso.inv_hom_id_apply]

@[simp]
theorem fst_prodComm_idxIso_apply (s : (X.prod Y).Idx) :
    ((prodComm X Y).idxIso s : Y.Idx × X.Idx).1 = (s : X.Idx × Y.Idx).2 := by
  rw [prodComm_idxIso]
  exact Prod.fst_swap

@[simp]
theorem snd_prodComm_idxIso_apply (s : (X.prod Y).Idx) :
    ((prodComm X Y).idxIso s : Y.Idx × X.Idx).2 = (s : X.Idx × Y.Idx).1 := by
  rw [prodComm_idxIso]
  exact Prod.snd_swap

section ProdCommVertex

variable {X Y}

/-- The order isomorphism of the indices of `prodComm X Y` maps the stratum `(s, t)` of
`X.prod Y` to the stratum `(t, s)` of `Y.prod X`. -/
@[simp]
theorem prodComm_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) :
    (prodComm X Y).idxIso ((s, t) : (X.prod Y).Idx) = ((t, s) : (Y.prod X).Idx) :=
  Prod.ext (fst_prodComm_idxIso_apply (X := X) Y _) (snd_prodComm_idxIso_apply (X := X) Y _)

/-- The symmetry `prodComm X Y` is the realization of the exchange of the coordinates of the
vertices: the barycentric coordinates of the image of a point are those of the point, pushed
forward along `Prod.Lex.swapEquiv`. -/
theorem prod_e_symm_prodComm_val (x : X.prod Y) :
    ((Y.prod X).triangulation.e.symm (prodComm X Y x)).val =
      Finsupp.mapDomain (Prod.Lex.swapEquiv X.triangulation.ι Y.triangulation.ι)
        ((X.prod Y).triangulation.e.symm x).val := by
  rw [← Iso.coe_toPLHomeomorph, toPLHomeomorph_hom, prodComm_toPLHomeomorph]
  -- `prodComm_e_apply` is stated for `X.triangulation.prod Y.triangulation`, which is
  -- `(X.prod Y).triangulation` (`PLCell.prod_triangulation`) but not syntactically, so it is
  -- applied as a term.
  exact (OrderedTriangulation.e_symm_val_of_realizationMap _
      (OrderedTriangulation.prodComm_e_apply X.triangulation Y.triangulation) x).trans
    (congrArg (Finsupp.mapDomain · _)
      (funext fun p ↦ AbstractSimplicialComplex.orderedProdLexComm_apply _ _ p))

/-- The exchange of the coordinates of the vertices is strictly increasing on each face of the
triangulation of `X.prod Y`. -/
theorem strictMonoOn_swapEquiv {σ : Finset (X.prod Y).triangulation.ι}
    (hσ : σ ∈ (X.prod Y).triangulation.K.toPreAbstractSimplicialComplex) :
    StrictMonoOn (Prod.Lex.swapEquiv X.triangulation.ι Y.triangulation.ι)
      (↑σ : Set (X.prod Y).triangulation.ι) :=
  fun p hp q hq hpq ↦ by
    have h := AbstractSimplicialComplex.strictMonoOn_orderedProdLexComm hσ hp hq hpq
    rw [AbstractSimplicialComplex.orderedProdLexComm_apply,
      AbstractSimplicialComplex.orderedProdLexComm_apply] at h
    -- `h` is stated for the order of `Y.triangulation.ι ×ₗ X.triangulation.ι`, which is that of
    -- `(Y.prod X).triangulation.ι` (`PLCell.prod_triangulation`) but not syntactically.
    exact h

end ProdCommVertex

@[simp]
theorem fst_prodAssoc_idxIso_apply (s : ((X.prod Y).prod Z).Idx) :
    ((prodAssoc X Y Z).idxIso s : X.Idx × (Y.prod Z).Idx).1 =
      ((s : (X.prod Y).Idx × Z.Idx).1 : X.Idx × Y.Idx).1 := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.fst (OrderIso.prodAssoc_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem snd_prodAssoc_idxIso_apply (s : ((X.prod Y).prod Z).Idx) :
    ((prodAssoc X Y Z).idxIso s : X.Idx × (Y.prod Z).Idx).2 =
      ((((s : (X.prod Y).Idx × Z.Idx).1 : X.Idx × Y.Idx).2, (s : (X.prod Y).Idx × Z.Idx).2) :
        Y.Idx × Z.Idx) := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.snd (OrderIso.prodAssoc_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem fst_prodAssoc_idxIso_symm_apply (s : (X.prod (Y.prod Z)).Idx) :
    ((prodAssoc X Y Z).idxIso.symm s : (X.prod Y).Idx × Z.Idx).1 =
      (((s : X.Idx × (Y.prod Z).Idx).1, ((s : X.Idx × (Y.prod Z).Idx).2 : Y.Idx × Z.Idx).1) :
        X.Idx × Y.Idx) := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.fst (OrderIso.prodAssoc_symm_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem snd_prodAssoc_idxIso_symm_apply (s : (X.prod (Y.prod Z)).Idx) :
    ((prodAssoc X Y Z).idxIso.symm s : (X.prod Y).Idx × Z.Idx).2 =
      ((s : X.Idx × (Y.prod Z).Idx).2 : Y.Idx × Z.Idx).2 := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.snd (OrderIso.prodAssoc_symm_apply X.Idx Y.Idx Z.Idx s)

variable {X Y Z} in
/-- The order isomorphism of the indices of `prodAssoc X Y Z` maps the stratum `((s, t), r)` of
`(X.prod Y).prod Z` to the stratum `(s, (t, r))` of `X.prod (Y.prod Z)`. -/
@[simp]
theorem prodAssoc_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (prodAssoc X Y Z).idxIso ((((s, t) : (X.prod Y).Idx), r) : ((X.prod Y).prod Z).Idx) =
      ((s, ((t, r) : (Y.prod Z).Idx)) : (X.prod (Y.prod Z)).Idx) :=
  Prod.ext (fst_prodAssoc_idxIso_apply (X := X) Y Z _)
    (snd_prodAssoc_idxIso_apply (X := X) Y Z _)

variable {X Y Z} in
/-- The order isomorphism of the indices of the inverse of `prodAssoc X Y Z` maps the stratum
`(s, (t, r))` of `X.prod (Y.prod Z)` to the stratum `((s, t), r)` of `(X.prod Y).prod Z`. It is
not `@[simp]`, since `simp` rewrites its left side by `inv_idxIso`. -/
theorem inv_prodAssoc_idxIso_apply_mk (s : X.Idx) (t : Y.Idx) (r : Z.Idx) :
    (inv (prodAssoc X Y Z)).idxIso ((s, ((t, r) : (Y.prod Z).Idx)) : (X.prod (Y.prod Z)).Idx) =
      ((((s, t) : (X.prod Y).Idx), r) : ((X.prod Y).prod Z).Idx) := by
  rw [inv_idxIso, OrderIso.symm_apply_eq, prodAssoc_idxIso_apply_mk]

/-- The associator `prodAssoc X Y Z` is the realization of the order isomorphism
`Prod.Lex.prodLexAssoc` of the vertices: the barycentric coordinates of the image of a point are
those of the point, pushed forward along it. -/
theorem prod_e_symm_prodAssoc_val (x : (X.prod Y).prod Z) :
    ((X.prod (Y.prod Z)).triangulation.e.symm (prodAssoc X Y Z x)).val =
      Finsupp.mapDomain
        (Prod.Lex.prodLexAssoc X.triangulation.ι Y.triangulation.ι Z.triangulation.ι)
        (((X.prod Y).prod Z).triangulation.e.symm x).val := by
  rw [← Iso.coe_toPLHomeomorph, toPLHomeomorph_hom, prodAssoc_toPLHomeomorph]
  -- `prodAssoc_e_apply` is stated for the products of the triangulations, which are the
  -- triangulations of the product cells (`PLCell.prod_triangulation`) but not syntactically, so it
  -- is applied as a term.
  exact (OrderedTriangulation.e_symm_val_of_realizationMap _
      (OrderedTriangulation.prodAssoc_e_apply X.triangulation Y.triangulation Z.triangulation)
      x).trans
    (congrArg (Finsupp.mapDomain · _) (AbstractSimplicialComplex.coe_orderedProdLexAssoc _ _ _))

end ProdIso

/-! ### Faces of products of cells -/

section FaceProd

variable (Y : PLCell.{u})

open PreAbstractSimplicialComplex in
/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)` into pairs of vertices of
the faces of `X` at `s` and of `Y` at `t`; `faceProdIso` is its realization. -/
def faceProdVertexEmb (s : X.Idx) (t : Y.Idx) :
    ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι ↪
      ((X.face s).prod (Y.face t)).triangulation.ι where
  toFun v :=
    have hv := singleton_mem_orderedProdLex_iff.mp (mem_vertices.mp v.property)
    toLex (⟨(ofLex v.val).1, mem_vertices.mpr hv.1⟩, ⟨(ofLex v.val).2, mem_vertices.mpr hv.2⟩)
  -- The coordinates of a vertex, read in `X` and in `Y`, determine it.
  inj' _ _ h := Subtype.val_injective (ofLex.injective (Prod.ext
    (congrArg (fun p => (ofLex p).1.val) h) (congrArg (fun p => (ofLex p).2.val) h)))

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)` sends a vertex to a pair
whose first coordinate, as a vertex of `X`, is the first coordinate of the vertex. -/
@[simp]
theorem faceProdVertexEmb_apply_fst_coe (s : X.Idx) (t : Y.Idx)
    (v : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (ofLex (faceProdVertexEmb X Y s t v)).1.val = (ofLex v.val).1 :=
  (rfl)

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)` sends a vertex to a pair
whose second coordinate, as a vertex of `Y`, is the second coordinate of the vertex. -/
@[simp]
theorem faceProdVertexEmb_apply_snd_coe (s : X.Idx) (t : Y.Idx)
    (v : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (ofLex (faceProdVertexEmb X Y s t v)).2.val = (ofLex v.val).2 :=
  (rfl)

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)`, followed by the
coordinatewise inclusions of the vertices of the faces of `X` at `s` and of `Y` at `t`, is the
inclusion of the vertices of the face of `X.prod Y`. -/
theorem faceProdVertexEmb_trans_faceVertexEmb (s : X.Idx) (t : Y.Idx) :
    (faceProdVertexEmb X Y s t).trans
        (((X.faceVertexEmb s).prodMap (Y.faceVertexEmb t)).congr toLex toLex) =
      (X.prod Y).faceVertexEmb ((s, t) : (X.prod Y).Idx) :=
  Function.Embedding.ext fun _ ↦ by
    -- Once `faceVertexEmb` is unfolded, both sides take a vertex to itself.
    simp only [faceVertexEmb_def]
    rfl

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)` is strictly increasing:
both orders are lexicographic, and the vertices of the faces carry the orders of the vertices of
`X` and of `Y`. -/
theorem strictMono_faceProdVertexEmb (s : X.Idx) (t : Y.Idx) :
    StrictMono (faceProdVertexEmb X Y s t) := by
  intro v w h
  have h' : v.val < w.val := h
  exact Prod.Lex.lt_iff.mpr
    (Prod.Lex.lt_iff.mp h' |>.imp id fun h'' ↦ ⟨Subtype.ext h''.1, h''.2⟩)

/-- The pairs of vertices of `X` and of `Y` that a set `σ` of vertices of the face of `X.prod Y`
at `(s, t)` gives, read through the faces of `X` at `s` and of `Y` at `t`, are its vertices read
directly in `X.prod Y`. -/
private theorem image_prodMap_faceProdVertexEmb (s : X.Idx) (t : Y.Idx)
    (σ : Finset ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    ((σ.image (faceProdVertexEmb X Y s t)).image ofLex).image
        (Prod.map (X.faceVertexEmb s) (Y.faceVertexEmb t)) =
      (σ.map ((X.prod Y).faceVertexEmb _)).image ofLex :=
  -- The vertex types of the faces are products only up to unfolding, which `rw` does not see
  -- through, so the images are composed in term mode.
  Finset.image_image.trans (Finset.image_image.trans ((Finset.image_congr fun v _ ↦
    congrArg ofLex (DFunLike.congr_fun (faceProdVertexEmb_trans_faceVertexEmb X Y s t) v)).trans
      (Finset.image_image.symm.trans (congrArg _ (Finset.map_eq_image _ _).symm))))

/-- The first coordinates of the vertices of a set `σ` of vertices of the face of `X.prod Y` at
`(s, t)`, read in `X` through the face of `X` at `s`, are those read directly in `X`. -/
private theorem map_image_fst_faceProdVertexEmb (s : X.Idx) (t : Y.Idx)
    (σ : Finset ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (((σ.image (faceProdVertexEmb X Y s t)).image ofLex).image Prod.fst).map (X.faceVertexEmb s) =
      ((σ.map ((X.prod Y).faceVertexEmb _)).image ofLex).image Prod.fst :=
  (Finset.map_eq_image _ _).trans (Finset.image_image.trans
    ((congrArg (Finset.image · _) (Prod.map_fst' _ (Y.faceVertexEmb t)).symm).trans
      (Finset.image_image.symm.trans (congrArg _ (image_prodMap_faceProdVertexEmb X Y s t σ)))))

/-- The second coordinates of the vertices of a set `σ` of vertices of the face of `X.prod Y` at
`(s, t)`, read in `Y` through the face of `Y` at `t`, are those read directly in `Y`. -/
private theorem map_image_snd_faceProdVertexEmb (s : X.Idx) (t : Y.Idx)
    (σ : Finset ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (((σ.image (faceProdVertexEmb X Y s t)).image ofLex).image Prod.snd).map (Y.faceVertexEmb t) =
      ((σ.map ((X.prod Y).faceVertexEmb _)).image ofLex).image Prod.snd :=
  (Finset.map_eq_image _ _).trans (Finset.image_image.trans
    ((congrArg (Finset.image · _) (Prod.map_snd' (X.faceVertexEmb s) _).symm).trans
      (Finset.image_image.symm.trans (congrArg _ (image_prodMap_faceProdVertexEmb X Y s t σ)))))

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)`, as a simplicial map to
the staircase product of the complexes of the faces of `X` at `s` and of `Y` at `t`. -/
private def faceProdSimplicialMap (s : X.Idx) (t : Y.Idx) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.K.toPreAbstractSimplicialComplex
      ((X.face s).prod (Y.face t)).triangulation.K.toPreAbstractSimplicialComplex where
  toFun := faceProdVertexEmb X Y s t
  map_face' σ hσ := by
    have hσ' := PreAbstractSimplicialComplex.mem_orderedProd_iff.mp
      (PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mp
        ((mem_face_subcomplex_iff (X := X.prod Y) ⊤ σ).mp (by rwa [subcomplex_top])))
    have key : σ.image (faceProdVertexEmb X Y s t) ∈
        (X.face s).triangulation.K.toPreAbstractSimplicialComplex.orderedProdLex
          (Y.face t).triangulation.K.toPreAbstractSimplicialComplex := by
      refine PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mpr
        (PreAbstractSimplicialComplex.mem_orderedProd_iff.mpr ⟨?_, ?_, ?_⟩)
      · rw [← subcomplex_top]
        refine (mem_face_subcomplex_iff ⊤ _).mpr ?_
        exact cast (congrArg (· ∈ X.subcomplex s) (map_image_fst_faceProdVertexEmb X Y s t σ).symm)
          hσ'.1
      · rw [← subcomplex_top]
        refine (mem_face_subcomplex_iff ⊤ _).mpr ?_
        exact cast (congrArg (· ∈ Y.subcomplex t) (map_image_snd_faceProdVertexEmb X Y s t σ).symm)
          hσ'.2.1
      · -- Splitting a vertex reflects the order, so the chain condition carries over.
        intro p hp q hq _
        have hg : ∀ p ∈ ((σ.image (faceProdVertexEmb X Y s t)).image ofLex),
            (p.1.val, p.2.val) ∈ (σ.map ((X.prod Y).faceVertexEmb _)).image ofLex := by
          intro p hp
          have h := Finset.mem_image_of_mem (Prod.map (X.faceVertexEmb s) (Y.faceVertexEmb t)) hp
          rw [image_prodMap_faceProdVertexEmb] at h
          -- Once `faceVertexEmb` is unfolded, `h` is the claim.
          simp only [faceVertexEmb_def] at h ⊢
          exact h
        exact hσ'.2.2.total (hg p hp) (hg q hq)
    rw [← AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex] at key
    exact key

/-- The map of points of `PLCell.faceProdIso` is the realization of `faceProdSimplicialMap`. -/
private theorem faceProdSimplicialMap_realizationMap (s : X.Idx) (t : Y.Idx)
    (y : AbstractSimplicialComplex.Realization
      ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.K) :
    Homeomorph.Set.prod _ _ (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e y) =
      ((X.face s).prod (Y.face t)).triangulation.e
        ((faceProdSimplicialMap X Y s t).realizationMap y) := by
  refine Prod.ext (Subtype.ext (X.triangulation.e.symm.injective (Subtype.ext ?_)))
    (Subtype.ext (Y.triangulation.e.symm.injective (Subtype.ext ?_)))
  on_goal 1 =>
    refine (OrderedTriangulation.prod_e_symm_fst_val X.triangulation Y.triangulation
      (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e y).val).trans ?_
    refine (congrArg _ (symm_face_e_val (X := X.prod Y) y)).trans (Eq.trans ?_ (face_e_symm_val _))
    refine Eq.trans ?_ (congrArg _ (OrderedTriangulation.symm_prod_e_fst_val
      (X.face s).triangulation (Y.face t).triangulation _).symm)
  on_goal 2 =>
    refine (OrderedTriangulation.prod_e_symm_snd_val X.triangulation Y.triangulation
      (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e y).val).trans ?_
    refine (congrArg _ (symm_face_e_val (X := X.prod Y) y)).trans (Eq.trans ?_ (face_e_symm_val _))
    refine Eq.trans ?_ (congrArg _ (OrderedTriangulation.symm_prod_e_snd_val
      (X.face s).triangulation (Y.face t).triangulation _).symm)
  all_goals
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    simp only [faceVertexEmb_def]
    -- Both composites of vertex maps send a vertex to its coordinate in `X` or in `Y`.
    rfl

/-- The face of the product of cells `X` and `Y` at `(s, t)` is isomorphic to the product of the
face of `X` at `s` and the face of `Y` at `t`: the closed stratum of `(s, t)` is the product of the
closed strata, the map of points sends `⟨(x, y), h⟩` to `(⟨x, _⟩, ⟨y, _⟩)`, and the map of indices
identifies `Set.Iic (s, t)` with `Set.Iic s × Set.Iic t`. -/
def faceProdIso (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).face ((s, t) : (X.prod Y).Idx) ⟶ (X.face s).prod (Y.face t) where
  toPLHomeomorph :=
    { toHomeomorph := Homeomorph.Set.prod (X.stratum ⁻¹' Iic s) (Y.stratum ⁻¹' Iic t)
      isPLMap := OrderedTriangulation.isPLMap_of_realizationMap (faceProdSimplicialMap X Y s t)
        (faceProdSimplicialMap_realizationMap X Y s t) }
  idxIso :=
    { Equiv.Set.prod (Iic s) (Iic t) with map_rel_iff' := Iff.rfl }
  stratum_apply' _ := (rfl)

variable {X Y}

/-- The barycentric coordinates of the image of a point under `faceProdIso X Y s t` are those of
the point, pushed forward along the splitting of vertices `PLCell.faceProdVertexEmb`. -/
theorem prod_e_symm_faceProdIso_val {s : X.Idx} {t : Y.Idx}
    (x : (X.prod Y).face ((s, t) : (X.prod Y).Idx)) :
    (((X.face s).prod (Y.face t)).triangulation.e.symm (faceProdIso X Y s t x)).val =
      Finsupp.mapDomain (faceProdVertexEmb X Y s t)
        (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e.symm x).val :=
  -- `faceProdIso` and `faceProdSimplicialMap` are unfolded to their maps by the elaborator.
  OrderedTriangulation.e_symm_val_of_realizationMap (faceProdSimplicialMap X Y s t)
    (faceProdSimplicialMap_realizationMap X Y s t) x

/-- The isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the faces maps a
point to a pair whose first coordinate is the first coordinate of the point. -/
@[simp]
theorem faceProdIso_apply_fst_coe {s : X.Idx} {t : Y.Idx}
    (p : (X.prod Y).face ((s, t) : (X.prod Y).Idx)) :
    (faceProdIso X Y s t p).1.val = p.val.1 :=
  (rfl)

/-- The isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the faces maps a
point to a pair whose second coordinate is the second coordinate of the point. -/
@[simp]
theorem faceProdIso_apply_snd_coe {s : X.Idx} {t : Y.Idx}
    (p : (X.prod Y).face ((s, t) : (X.prod Y).Idx)) :
    (faceProdIso X Y s t p).2.val = p.val.2 :=
  (rfl)

/-- The inverse of the isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the
faces maps a pair of points to the pair of the points. -/
@[simp]
theorem inv_faceProdIso_apply_coe {s : X.Idx} {t : Y.Idx} (q : (X.face s).prod (Y.face t)) :
    (inv (faceProdIso X Y s t) q).val = (q.1.val, q.2.val) :=
  Prod.ext ((faceProdIso_apply_fst_coe _).symm.trans
      (congrArg (fun r : (X.face s).prod (Y.face t) => r.1.val)
        (IsIso.inv_hom_id_apply (faceProdIso X Y s t) q)))
    ((faceProdIso_apply_snd_coe _).symm.trans
      (congrArg (fun r : (X.face s).prod (Y.face t) => r.2.val)
        (IsIso.inv_hom_id_apply (faceProdIso X Y s t) q)))

/-- The order isomorphism of the indices of `faceProdIso X Y s t` maps an index to a pair whose
first coordinate is the first coordinate of the index. -/
@[simp]
theorem faceProdIso_idxIso_apply_fst_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).Idx) :
    ((faceProdIso X Y s t).idxIso u).1.val = (u.val : X.Idx × Y.Idx).1 :=
  (rfl)

/-- The order isomorphism of the indices of `faceProdIso X Y s t` maps an index to a pair whose
second coordinate is the second coordinate of the index. -/
@[simp]
theorem faceProdIso_idxIso_apply_snd_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).Idx) :
    ((faceProdIso X Y s t).idxIso u).2.val = (u.val : X.Idx × Y.Idx).2 :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `faceProdIso X Y s t` maps a pair of
indices to the pair of the indices. -/
@[simp]
theorem faceProdIso_idxIso_symm_apply_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.face s).prod (Y.face t)).Idx) :
    ((faceProdIso X Y s t).idxIso.symm u).val =
      (((u : (X.face s).Idx × (Y.face t).Idx).1.val,
        (u : (X.face s).Idx × (Y.face t).Idx).2.val) : X.Idx × Y.Idx) :=
  (rfl)

/-- The order isomorphism of the indices of `faceProdIso X Y s t` maps the stratum
`(a.val, b.val)` of the face of `X.prod Y` at `(s, t)` to the pair `(a, b)`. -/
theorem faceProdIso_idxIso_apply_mk {s : X.Idx} {t : Y.Idx} (a : (X.face s).Idx)
    (b : (Y.face t).Idx) :
    (faceProdIso X Y s t).idxIso
        ⟨((a.val, b.val) : X.Idx × Y.Idx), Prod.mk_le_mk.mpr ⟨a.property, b.property⟩⟩ =
      ((a, b) : (X.face s).Idx × (Y.face t).Idx) :=
  Prod.ext (Subtype.ext (faceProdIso_idxIso_apply_fst_coe _))
    (Subtype.ext (faceProdIso_idxIso_apply_snd_coe _))

end FaceProd

end PLCell

end SymplecticGeometry

end
