/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv

/-!
# Relabelling a cell

A cell can be moved onto other types of vertices and of strata. Given a cell `X`, an order
isomorphism `e` from the vertices of its triangulation onto a finite linear order `ι'`, and an
order isomorphism `f` from its index poset onto a poset `J` with a greatest element, the
**relabelled cell** `SymplecticGeometry.PLCell.relabel X e f` is the realization of the image of
the triangulating complex of `X` under `e`, triangulated by itself, with strata indexed by `J`:
the subcomplex of `t : J` is the image under `e` of the subcomplex of `f.symm t`, of the same
dimension. The isomorphism of cells `SymplecticGeometry.PLCell.relabelIso X e f` from `X` to the
relabelled cell pushes barycentric coordinates forward along `e`, and maps strata along `f`.

The relabelled complex is `AbstractSimplicialComplex.mapEquiv`
(`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/MapEquiv.lean`), and the homeomorphism
of realizations is `AbstractSimplicialComplex.realizationMapEquiv`
(`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Realization/MapEquiv.lean`).

## Main definitions

* `SymplecticGeometry.PLCell.relabel`: the relabelled cell.
* `SymplecticGeometry.PLCell.relabelIso`: the isomorphism of cells from a cell to its relabelling,
  whose map of strata is the given order isomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

open CategoryTheory

variable (X : PLCell.{u}) {ι' J : Type u} [LinearOrder ι'] [Finite ι'] [PartialOrder J]
  [OrderTop J] (e : X.triangulation.ι ≃o ι') (f : X.Idx ≃o J)

/-- The **relabelling** of a cell `X` along an order isomorphism `e` of its vertices onto `ι'` and
an order isomorphism `f` of its strata onto `J`: the realization of the image of the triangulating
complex of `X` under `e`, triangulated by itself, whose stratum of a point is the image under `f`
of the stratum of the corresponding point of `X`. The subcomplex of `t : J` is the image under `e`
of the subcomplex of `f.symm t`, and its dimension is that of `f.symm t`. The body is exposed so
that the underlying space, the vertex type and the index poset are those given here by
definition. The finiteness of `ι'`, which follows from `e`, is an instance argument so that the
triangulation `OrderedTriangulation.ofRealization` of the realization can be stated. It is
`implicit_reducible`, as `OrderedTriangulation.ofRealization` is, so that `J` and the index type
`(X.relabel e f).Idx` are unified when implicit arguments are, and the simp lemmas below apply to
terms such as `(X.relabel e f).dim (f s)`. -/
@[expose, implicit_reducible]
def relabel : PLCell.{u} where
  carrier := AbstractSimplicialComplex.Realization (X.triangulation.K.mapEquiv e.toEquiv)
  triangulation := OrderedTriangulation.ofRealization (X.triangulation.K.mapEquiv e.toEquiv)
  Idx := J
  finite := Finite.of_equiv _ f.toEquiv
  stratum y := f (X.stratum (X.triangulation.e
    ((X.triangulation.K.realizationMapEquiv e.toEquiv).symm y)))
  subcomplex t := (X.subcomplex (f.symm t)).map e
  subcomplex_le t := le_of_le_of_eq (PreAbstractSimplicialComplex.map_mono _ (X.subcomplex_le _))
    (AbstractSimplicialComplex.toPreAbstractSimplicialComplex_mapEquiv _ _).symm
  stratum_le_iff y t := by
    obtain ⟨x, rfl⟩ := (X.triangulation.K.realizationMapEquiv e.toEquiv).surjective y
    rw [← f.le_symm_apply, Homeomorph.symm_apply_apply, X.stratum_le_iff_support_mem,
      Homeomorph.symm_apply_apply]
    -- The triangulation homeomorphism of the realization is the identity by definition
    -- (`OrderedTriangulation.ofRealization_e`), which `rw` does not match here.
    change _ ↔ X.triangulation.K.realizationMapEquiv e.toEquiv x ∈ _
    rw [AbstractSimplicialComplex.mem_realizationPolyhedron,
      AbstractSimplicialComplex.realizationMapEquiv_apply_val,
      Finsupp.mapDomain_support_of_injective e.toEquiv.injective]
    exact (PreAbstractSimplicialComplex.image_mem_map_iff (K := X.subcomplex (f.symm t))
      e.injective).symm
  closure_preimage_singleton t := by
    let g := (X.triangulation.K.realizationMapEquiv e.toEquiv).symm.trans X.triangulation.e
    have hf : f ⁻¹' {t} = {f.symm t} := by
      ext s
      exact f.eq_symm_apply.symm
    -- The stratum of the relabelled cell is by definition `f ∘ X.stratum ∘ g`, and the
    -- closed stratum is the preimage of `Iic t`; the goal is stated in that form so that
    -- `Homeomorph.preimage_closure` applies.
    change closure (g ⁻¹' (X.stratum ⁻¹' (f ⁻¹' {t}))) = g ⁻¹' (X.stratum ⁻¹' (f ⁻¹' Iic t))
    rw [← g.preimage_closure, hf, X.closure_preimage_singleton, f.preimage_Iic]
  dim t := X.dim (f.symm t)
  isPseudomanifold t :=
    (PreAbstractSimplicialComplex.isPseudomanifold_map_iff e.injective).mpr
      (X.isPseudomanifold _)
  mem_pseudomanifoldBoundary_iff t σ := by
    rw [PreAbstractSimplicialComplex.pseudomanifoldBoundary_map e.injective,
      PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨s, hs, hτs⟩ := (X.mem_pseudomanifoldBoundary_iff _ τ).mp hτ
      exact ⟨f s, f.lt_symm_apply.mp hs, PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨τ, by rwa [f.symm_apply_apply], rfl⟩⟩
    · rintro ⟨s, hs, hσ⟩
      obtain ⟨τ, hτ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hσ
      exact ⟨τ, (X.mem_pseudomanifoldBoundary_iff _ τ).mpr
        ⟨f.symm s, f.symm.strictMono hs, hτ⟩, rfl⟩

/-- The relabelled cell is the realization of the image of the triangulating complex of `X`
under `e`, triangulated by itself. -/
@[simp]
theorem relabel_triangulation :
    (X.relabel e f).triangulation =
      OrderedTriangulation.ofRealization (X.triangulation.K.mapEquiv e.toEquiv) :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The strata of the relabelled cell are indexed by `J`. -/
@[simp]
theorem relabel_Idx : (X.relabel e f).Idx = J :=
  rfl

/-- The subcomplex of the stratum `t` of the relabelled cell is the image under `e` of the
subcomplex of `f.symm t` in `X`. -/
@[simp]
theorem relabel_subcomplex (t : (X.relabel e f).Idx) :
    (X.relabel e f).subcomplex t = (X.subcomplex (f.symm t)).map e :=
  (rfl)

/-- The stratum `t` of the relabelled cell has the dimension of `f.symm t` in `X`. -/
@[simp]
theorem relabel_dim (t : (X.relabel e f).Idx) : (X.relabel e f).dim t = X.dim (f.symm t) :=
  (rfl)

/-- The stratum of a point `y` of the relabelled cell is the image under `f` of the stratum of
the point of `X` whose barycentric coordinates are those of `y` pulled back along `e`. -/
@[simp]
theorem relabel_stratum (y : X.relabel e f) :
    (X.relabel e f).stratum y = f (X.stratum (X.triangulation.e
      ((X.triangulation.K.realizationMapEquiv e.toEquiv).symm y))) :=
  (rfl)

/-- The isomorphism of cells from `X` to its relabelling along `e` and `f`: a point of `X` goes to
the point of the realization of the image complex whose barycentric coordinates are those of the
point pushed forward along `e`, and the stratum of index `s` goes to that of index `f s`. -/
def relabelIso : X ⟶ X.relabel e f where
  toPLHomeomorph :=
    { toHomeomorph :=
        X.triangulation.e.symm.trans (X.triangulation.K.realizationMapEquiv e.toEquiv)
      isPLMap := OrderedTriangulation.isPLMap_of_mapDomain e fun y => by
        -- The triangulation of the relabelled cell is the identity of the realization
        -- (`OrderedTriangulation.ofRealization_e`), so the left side is a coordinate vector
        -- of the realization of the image complex.
        exact (congrArg (fun x => (X.triangulation.K.realizationMapEquiv e.toEquiv x).val)
          (X.triangulation.e.symm_apply_apply y)).trans
          (AbstractSimplicialComplex.realizationMapEquiv_apply_val _ _ y) }
  idxIso := f
  -- The point of `X` read back from the image of `x` is `x`.
  stratum_apply' x := congrArg (fun z => f (X.stratum z)) <|
    (congrArg X.triangulation.e
      ((X.triangulation.K.realizationMapEquiv e.toEquiv).symm_apply_apply _)).trans
      (X.triangulation.e.apply_symm_apply x)

/-- The isomorphism from `X` to its relabelling is the inverse of the triangulation of `X`,
followed by the homeomorphism `realizationMapEquiv` of realizations. -/
theorem relabelIso_apply (x : X) :
    X.relabelIso e f x =
      X.triangulation.K.realizationMapEquiv e.toEquiv (X.triangulation.e.symm x) :=
  (rfl)

/-- The isomorphism from `X` to its relabelling pushes barycentric coordinates forward
along `e`. -/
@[simp]
theorem relabelIso_apply_val (x : X) :
    (X.relabelIso e f x).val = Finsupp.mapDomain e (X.triangulation.e.symm x).val :=
  (congrArg Subtype.val (X.relabelIso_apply e f x)).trans
    (AbstractSimplicialComplex.realizationMapEquiv_apply_val _ _ _)

/-- The inverse of the isomorphism from `X` to its relabelling maps a point `y` to the point of
`X` whose barycentric coordinates are those of `y` pulled back along `e`. -/
theorem inv_relabelIso_apply (y : X.relabel e f) :
    inv (X.relabelIso e f) y =
      X.triangulation.e ((X.triangulation.K.realizationMapEquiv e.toEquiv).symm y) := by
  obtain ⟨x, rfl⟩ : ∃ x, X.relabelIso e f x = y := ⟨_, IsIso.inv_hom_id_apply _ y⟩
  rw [IsIso.hom_inv_id_apply, relabelIso_apply, Homeomorph.symm_apply_apply,
    Homeomorph.apply_symm_apply]

/-- Reading back through `realizationMapEquiv` the image of a point `x` of `X` under the
isomorphism to its relabelling gives the point of the realization that `x` corresponds to. -/
@[simp]
theorem realizationMapEquiv_symm_relabelIso_apply (x : X) :
    (X.triangulation.K.realizationMapEquiv e.toEquiv).symm (X.relabelIso e f x) =
      X.triangulation.e.symm x := by
  rw [relabelIso_apply, Homeomorph.symm_apply_apply]

/-- The barycentric coordinates of the image of a point `y` of the relabelling of `X` under the
inverse of `relabelIso` are those of `y` pulled back along `e`. -/
@[simp]
theorem e_symm_inv_relabelIso_apply_val (y : X.relabel e f) :
    (X.triangulation.e.symm (inv (X.relabelIso e f) y)).val =
      Finsupp.comapDomain e y.val e.injective.injOn := by
  rw [inv_relabelIso_apply, Homeomorph.symm_apply_apply]
  exact AbstractSimplicialComplex.realizationMapEquiv_symm_apply_val _ _ y

/-- The isomorphism from `X` to its relabelling maps the stratum of index `s` to that of index
`f s`. -/
@[simp]
theorem relabelIso_idxIso : Iso.idxIso (X.relabelIso e f) = f :=
  (rfl)

end PLCell

end SymplecticGeometry

end
