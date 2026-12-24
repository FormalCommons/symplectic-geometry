/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.FaceAtOne
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso

/-!
# The cylinder on a standard simplex

For a face `σ` of the triangulation of the standard `n`-simplex `PLCell.simplex n`, this file
identifies the face of the cylinder `(PLCell.simplex n).cylinder` at `CylinderIdx.atOne σ` with
the standard simplex `PLCell.simplex (σ.card - 1)`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso`). It is
`SymplecticGeometry.PLCell.cylinderFaceAtOneIso σ`, onto the standard simplex on the vertices of
`σ`, followed by `SymplecticGeometry.PLCell.stdSimplexCongr` along the inverse of the increasing
enumeration of `σ` (`Finset.orderIsoOfFin`), in the same way as
`SymplecticGeometry.PLCell.simplexFaceIso` identifies the faces of the standard simplex. So the
point `(x, 1)` goes to the point whose weights are the barycentric coordinates of `x` on the
vertices of `σ`, listed in increasing order.

For the greatest face, the set of all vertices, the dimension `σ.card - 1` is `n`, and the
identification is the identity on barycentric coordinates
(`SymplecticGeometry.PLCell.weights_cylinderFaceAtOneSimplexIso_top_comp_eqToHom_apply`): the end
at `1` of the cylinder on `PLCell.simplex n` is `PLCell.simplex n`.

These identifications are compatible with faces
(`SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso_face_comp_simplexFaceIso`), in the form
of the axiom `SymplecticGeometry.MFSet.faceIso_faceIso` of an MF-set: for a stratum
`t = τ × {1}` of the face at `σ × {1}`, the face at `t` of the identification for `σ`, followed
by `simplexFaceIso` at the image of `t`, is `SymplecticGeometry.PLCell.faceFaceIso` followed by
the identification for `τ`, up to the isomorphisms `CategoryTheory.eqToHom` along `t.val = τ × {1}`
and along the equality of dimensions. As for `simplexFaceIso_face_comp_simplexFaceIso`, this
follows from the formula for the weights and the uniqueness of increasing enumerations
(`Finset.orderEmbOfFin_unique`). In Pardon's proof that the singular chains of an MF-set do not
depend on choices, the cylinder on a simplex has a simplex at each end [Pardon2016, §8.7, proof of
Lemma 8.7.7]; this file gives the end at `1`.

The faces of the cylinder at the strata `interval V` are cylinders on the faces of the standard
simplex. To compare them with cylinders on smaller standard simplices, the file also gives the
cylinder of the identification `SymplecticGeometry.PLCell.simplexFaceIso n V`,
`SymplecticGeometry.PLCell.cylinderSimplexFaceIso n V`: it is
`SymplecticGeometry.PLCell.Iso.cylinder` of `simplexFaceIso n V`, which the order isomorphism of
vertices `SymplecticGeometry.PLCell.simplexFaceVertexIso V` realizes, so it sends `(x, t)` to
`(simplexFaceIso n V x, t)`, the strata `interval s` and `atZero s` to those at the image of
`s`, and `atOne σ` to `atOne` of the image of `σ` under `simplexFaceVertexIso V`, that is, of
the positions in `V` of the vertices of `σ`
(`SymplecticGeometry.PLCell.map_simplexEnum_faceOrderIso_simplexFaceIso`).

## Main definitions

* `SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso`: the face of the cylinder on the
  standard `n`-simplex at `σ × {1}` is the standard simplex of dimension `σ.card - 1`.
* `SymplecticGeometry.PLCell.cylinderSimplexFaceIso`: the cylinder of the identification of the
  face of the standard `n`-simplex at `V` with the standard simplex of dimension `V.card - 1`.

## Main results

* `SymplecticGeometry.PLCell.weights_cylinderFaceAtOneSimplexIso_apply`: the map of points.
* `SymplecticGeometry.PLCell.mem_coe_cylinderFaceAtOneSimplexIso_idxIso_apply_iff`,
  `SymplecticGeometry.PLCell.card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply`: the map of
  indices.
* `SymplecticGeometry.PLCell.weights_cylinderFaceAtOneSimplexIso_top_comp_eqToHom_apply`: at the
  greatest face, the identification is the identity on barycentric coordinates.
* `SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso_face_comp_simplexFaceIso`: the
  compatibility with faces.
* `SymplecticGeometry.PLCell.cylinderSimplexFaceIso_apply`,
  `SymplecticGeometry.PLCell.cylinderSimplexFaceIso_idxIso_atOne`,
  `SymplecticGeometry.PLCell.map_simplexEnum_faceOrderIso_simplexFaceIso`: the maps of points
  and of indices of `cylinderSimplexFaceIso n V`.
* `SymplecticGeometry.PLCell.fst_eqToHom_cylinder_simplex_apply`,
  `SymplecticGeometry.PLCell.snd_eqToHom_cylinder_simplex_apply`: the isomorphism `eqToHom`
  between the cylinders on standard simplices of equal dimensions, on points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.SetLike

namespace SymplecticGeometry

namespace PLCell

open CylinderIdx

variable {n : ℕ}

/-- The number of vertices of a face of the triangulation of the standard simplex, as the number
of vertices of a standard simplex. -/
theorem card_face_simplex_eq (σ : Face (simplex.{u} n).triangulation.K) :
    σ.val.card = σ.val.card - 1 + 1 :=
  (Nat.sub_one_add_one (Finset.card_ne_zero.mpr
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp σ.property))).symm

/-- **The face of the cylinder on the standard `n`-simplex at `σ × {1}` is the standard simplex of
dimension `σ.card - 1`.** It is `cylinderFaceAtOneIso σ`, onto the standard simplex on the
vertices of `σ`, followed by the isomorphism of standard simplices along the inverse of the
increasing enumeration of `σ`: the point `(x, 1)` goes to the point whose weights are the
barycentric coordinates of `x` on `σ`, listed in increasing order. -/
def cylinderFaceAtOneSimplexIso (σ : Face (simplex.{u} n).triangulation.K) :
    (simplex.{u} n).cylinder.face (atOne σ : (simplex.{u} n).CylinderIdx) ⟶
      simplex.{u} (σ.val.card - 1) :=
  cylinderFaceAtOneIso σ ≫ stdSimplexCongr
    (ULift.orderIso.trans (σ.val.orderIsoOfFin (card_face_simplex_eq σ))).symm.toEquiv

/-- The isomorphism from the face of the cylinder on the standard simplex at `σ × {1}` to a
standard simplex is `cylinderFaceAtOneIso σ`, followed by the isomorphism of standard simplices
along the inverse of the increasing enumeration of `σ`, Mathlib's `Finset.orderIsoOfFin` read
through `ULift`. -/
theorem cylinderFaceAtOneSimplexIso_def (σ : Face (simplex.{u} n).triangulation.K) :
    cylinderFaceAtOneSimplexIso σ = cylinderFaceAtOneIso σ ≫ stdSimplexCongr
      (ULift.orderIso.trans (σ.val.orderIsoOfFin (card_face_simplex_eq σ))).symm.toEquiv :=
  (rfl)

/-- The isomorphism from the face of the cylinder on the standard simplex at `σ × {1}` to a
standard simplex sends a point `(x, 1)` to the point whose weight at the `i`-th vertex is the
barycentric coordinate of `x` at the `i`-th vertex of `σ`, in increasing order. -/
@[simp]
theorem weights_cylinderFaceAtOneSimplexIso_apply (σ : Face (simplex.{u} n).triangulation.K)
    (x : (simplex.{u} n).cylinder.face (atOne σ : (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (σ.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderFaceAtOneSimplexIso σ x) i =
      ((simplex.{u} n).triangulation.e.symm x.val.1).val
        (σ.val.orderEmbOfFin (card_face_simplex_eq σ) i.down) := by
  rw [cylinderFaceAtOneSimplexIso_def, comp_apply, weights_stdSimplexCongr_apply,
    OrderIso.toEquiv_symm, Equiv.symm_symm, OrderIso.coe_toEquiv,
    weights_cylinderFaceAtOneIso_apply, OrderIso.trans_apply, Finset.coe_orderIsoOfFin_apply,
    ULift.orderIso_apply]

variable {σ : Face (simplex.{u} n).triangulation.K}

/-- The isomorphism from the face of the cylinder on the standard simplex at `σ × {1}` to a
standard simplex sends a stratum `t = τ × {1}` of the face, for a face `τ ⊆ σ`, to the set of
vertices whose image under the increasing enumeration of `σ` lies in `τ`. -/
theorem mem_coe_cylinderFaceAtOneSimplexIso_idxIso_apply_iff
    {t : ((simplex.{u} n).cylinder.face (atOne σ : (simplex.{u} n).CylinderIdx)).Idx}
    {τ : Face (simplex.{u} n).triangulation.K} (ht : t.val = atOne τ)
    {i : ULift.{u} (Fin (σ.val.card - 1 + 1))} :
    i ∈ ((cylinderFaceAtOneSimplexIso σ).idxIso t).val ↔
      σ.val.orderEmbOfFin (card_face_simplex_eq σ) i.down ∈ τ.val := by
  rw [cylinderFaceAtOneSimplexIso_def, comp_idxIso, OrderIso.trans_apply,
    coe_coe_stdSimplexCongr_idxIso_apply, Finset.mem_map_equiv, OrderIso.toEquiv_symm,
    Equiv.symm_symm, OrderIso.coe_toEquiv, mem_coe_cylinderFaceAtOneIso_idxIso_apply_iff ht,
    OrderIso.trans_apply, Finset.coe_orderIsoOfFin_apply, ULift.orderIso_apply]

/-- The map of indices of `cylinderFaceAtOneSimplexIso σ` sends a stratum `τ × {1}` of the face at
`σ × {1}` to a set with as many vertices as `τ`. -/
theorem card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply
    {t : ((simplex.{u} n).cylinder.face (atOne σ : (simplex.{u} n).CylinderIdx)).Idx}
    {τ : Face (simplex.{u} n).triangulation.K} (ht : t.val = atOne τ) :
    ((cylinderFaceAtOneSimplexIso σ).idxIso t).val.card = τ.val.card := by
  -- The stratum `t` is the image of its index under the inverse of the map of indices of
  -- `cylinderFaceAtOneIso σ`, which spans the face `τ`.
  have h := ht.symm.trans (congrArg Subtype.val
    ((cylinderFaceAtOneIso σ).idxIso.symm_apply_apply t).symm)
  rw [coe_cylinderFaceAtOneIso_idxIso_symm_apply, atOne.injEq] at h
  rw [cylinderFaceAtOneSimplexIso_def, comp_idxIso, OrderIso.trans_apply,
    coe_coe_stdSimplexCongr_idxIso_apply, Finset.card_map, congrArg Subtype.val h,
    Finset.card_map]

/-- At the greatest face of the triangulation of the standard `n`-simplex, the set of all
vertices, the isomorphism from the face of the cylinder at its end `1` to a standard simplex,
followed by the isomorphism `eqToHom` between standard simplices of dimensions
`univ.card - 1` and `n`, sends a point `(x, 1)` to the point whose weights are the barycentric
coordinates of `x`: it identifies the end `1` of the cylinder with the standard `n`-simplex. -/
theorem weights_cylinderFaceAtOneSimplexIso_top_comp_eqToHom_apply
    (x : (simplex.{u} n).cylinder.face
      (atOne ((stdSimplexIdxOrderIso (ULift.{u} (Fin (n + 1)))).symm ⊤) :
        (simplex.{u} n).CylinderIdx))
    (i : ULift.{u} (Fin (n + 1))) :
    Convexity.StdSimplex.weights ((cylinderFaceAtOneSimplexIso _ ≫
        eqToHom (congrArg simplex card_coe_stdSimplexIdxOrderIso_symm_top_sub_one)) x) i =
      ((simplex.{u} n).triangulation.e.symm x.val.1).val i := by
  rw [comp_apply, weights_eqToHom_simplex_apply card_coe_stdSimplexIdxOrderIso_symm_top_sub_one,
    weights_cylinderFaceAtOneSimplexIso_apply]
  -- The increasing enumeration of all vertices is the identity, up to the cast.
  have hc : ((stdSimplexIdxOrderIso _).symm (⊤ : (simplex.{u} n).Idx)).val.card - 1 + 1 =
      n + 1 := by
    rw [card_coe_stdSimplexIdxOrderIso_symm_top_sub_one]
  have hmem (a : ULift.{u} (Fin (n + 1))) :
      a ∈ ((stdSimplexIdxOrderIso _).symm (⊤ : (simplex.{u} n).Idx)).val := by
    rw [coe_stdSimplexIdxOrderIso_symm_apply, coe_top_simplex]
    exact Finset.mem_univ a
  have h := Finset.orderEmbOfFin_unique (card_face_simplex_eq _)
    (f := fun j => (⟨Fin.cast hc j⟩ : ULift.{u} (Fin (n + 1)))) (fun _ => hmem _)
    fun _ _ hij => Fin.cast_strictMono hc hij
  rw [← h]
  exact congrArg _ (ULift.ext (Fin.ext rfl))

/-- The identifications of the faces of the cylinder on the standard simplex at its end `1` with
standard simplices are compatible with faces: for a stratum `t = τ × {1}` of the face at
`σ × {1}`, the face at `t` of `cylinderFaceAtOneSimplexIso σ`, followed by `simplexFaceIso` at the
image of `t` (and the isomorphism `eqToHom` between standard simplices of equal dimensions), is
the isomorphism `faceFaceIso` of a face of a face with a face, followed by the isomorphism
`eqToHom` between the faces of the cylinder at `t` and at `τ × {1}` and by
`cylinderFaceAtOneSimplexIso τ`. -/
theorem cylinderFaceAtOneSimplexIso_face_comp_simplexFaceIso
    (t : ((simplex.{u} n).cylinder.face (atOne σ : (simplex.{u} n).CylinderIdx)).Idx)
    {τ : Face (simplex.{u} n).triangulation.K} (ht : t.val = atOne τ) :
    (cylinderFaceAtOneSimplexIso σ).face t ≫
        simplexFaceIso _ ((cylinderFaceAtOneSimplexIso σ).idxIso t) ≫
        eqToHom (congrArg simplex
          (congrArg (· - 1) (card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply ht))) =
      (simplex.{u} n).cylinder.faceFaceIso (atOne σ : (simplex.{u} n).CylinderIdx) t ≫
        eqToHom (congrArg (simplex.{u} n).cylinder.face ht) ≫ cylinderFaceAtOneSimplexIso τ := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_eqToHom_simplex_apply
      (congrArg (· - 1) (card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply ht)),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, weights_cylinderFaceAtOneSimplexIso_apply,
    comp_apply, comp_apply, weights_cylinderFaceAtOneSimplexIso_apply, eqToHom_face_apply_coe ht,
    faceFaceIso_apply_coe]
  -- The enumeration of the image of `t`, read through the enumeration of `σ`, is increasing with
  -- values in `τ`, so it is the enumeration of `τ`, up to the cast.
  set W := (cylinderFaceAtOneSimplexIso σ).idxIso t
  have hc : τ.val.card - 1 + 1 = W.val.card - 1 + 1 := by
    rw [card_coe_cylinderFaceAtOneSimplexIso_idxIso_apply ht]
  have h := Finset.orderEmbOfFin_unique (card_face_simplex_eq τ)
    (f := fun j => σ.val.orderEmbOfFin (card_face_simplex_eq σ)
      (simplexEnum W ⟨Fin.cast hc j⟩).down)
    (fun j => (mem_coe_cylinderFaceAtOneSimplexIso_idxIso_apply_iff ht).mp
      (simplexEnum_mem W ⟨Fin.cast hc j⟩))
    fun _ _ hab => (σ.val.orderEmbOfFin _).strictMono (ULift.down_lt.mpr
      ((simplexEnum W).strictMono (ULift.up_lt.mpr (Fin.cast_strictMono hc hab))))
  rw [← h]

/-! ### Cylinders on standard simplices of equal dimensions -/

/-- The isomorphism `eqToHom` between the cylinders on standard simplices of equal dimensions
keeps the second coordinate. -/
theorem snd_eqToHom_cylinder_simplex_apply {m k : ℕ} (h : m = k) (p : (simplex.{u} m).cylinder) :
    (eqToHom (congrArg (fun j => (simplex.{u} j).cylinder) h) p).2 = p.2 := by
  subst h
  rw [eqToHom_refl, id_apply]

/-- The isomorphism `eqToHom` between the cylinders on standard simplices of equal dimensions
acts on the first coordinate as `eqToHom` between the standard simplices. -/
theorem fst_eqToHom_cylinder_simplex_apply {m k : ℕ} (h : m = k) (p : (simplex.{u} m).cylinder) :
    (eqToHom (congrArg (fun j => (simplex.{u} j).cylinder) h) p).1 =
      eqToHom (congrArg simplex.{u} h) p.1 := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, id_apply, id_apply]

/-- The isomorphism `eqToHom` between the cylinders on standard simplices of equal dimensions
keeps the weights of the first coordinate, read through the cast of vertices. -/
theorem weights_fst_eqToHom_cylinder_simplex_apply {m k : ℕ} (h : m = k)
    (p : (simplex.{u} m).cylinder) (i : ULift.{u} (Fin (k + 1))) :
    Convexity.StdSimplex.weights (eqToHom (congrArg (fun j => (simplex.{u} j).cylinder) h) p).1 i =
      Convexity.StdSimplex.weights (p.1 : Convexity.StdSimplex ℝ (ULift.{u} (Fin (m + 1))))
        ⟨Fin.cast (congrArg (· + 1) h.symm) i.down⟩ := by
  rw [fst_eqToHom_cylinder_simplex_apply h, weights_eqToHom_simplex_apply h]

/-! ### The cylinder of the identification of a face of the standard simplex -/

/-- **The cylinder of the identification of a face of the standard simplex**: the isomorphism
`(x, t) ↦ (simplexFaceIso n V x, t)` from the cylinder of the face of the standard `n`-simplex
at `V` to the cylinder of the standard simplex of dimension `V.card - 1`. It is the cylinder
`Iso.cylinder` of `simplexFaceIso n V`, realized by the order isomorphism of vertices
`simplexFaceVertexIso V`. -/
def cylinderSimplexFaceIso (n : ℕ) (V : (simplex.{u} n).Idx) :
    ((simplex.{u} n).face V).cylinder ⟶ (simplex.{u} (V.val.card - 1)).cylinder :=
  Iso.cylinder (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
    (simplex_e_symm_simplexFaceIso_val V)

/-- `cylinderSimplexFaceIso n V` is the cylinder of `simplexFaceIso n V`, realized by
`simplexFaceVertexIso V`. -/
theorem cylinderSimplexFaceIso_def (n : ℕ) (V : (simplex.{u} n).Idx) :
    cylinderSimplexFaceIso n V =
      Iso.cylinder (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
        (simplex_e_symm_simplexFaceIso_val V) :=
  (rfl)

variable (V : (simplex.{u} n).Idx)

/-- The cylinder of `simplexFaceIso n V` sends `(x, t)` to `(simplexFaceIso n V x, t)`. -/
theorem cylinderSimplexFaceIso_apply (p : ((simplex.{u} n).face V).cylinder) :
    cylinderSimplexFaceIso n V p = (simplexFaceIso n V p.1, p.2) := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_apply]

@[simp]
theorem fst_cylinderSimplexFaceIso_apply (p : ((simplex.{u} n).face V).cylinder) :
    (cylinderSimplexFaceIso n V p).1 = simplexFaceIso n V p.1 := by
  rw [cylinderSimplexFaceIso_def, Iso.fst_cylinder_apply]

@[simp]
theorem snd_cylinderSimplexFaceIso_apply (p : ((simplex.{u} n).face V).cylinder) :
    (cylinderSimplexFaceIso n V p).2 = p.2 := by
  rw [cylinderSimplexFaceIso_def, Iso.snd_cylinder_apply]

@[simp]
theorem fst_inv_cylinderSimplexFaceIso_apply (p : (simplex.{u} (V.val.card - 1)).cylinder) :
    (inv (cylinderSimplexFaceIso n V) p).1 = inv (simplexFaceIso n V) p.1 := by
  rw [cylinderSimplexFaceIso_def, Iso.fst_inv_cylinder_apply]

@[simp]
theorem snd_inv_cylinderSimplexFaceIso_apply (p : (simplex.{u} (V.val.card - 1)).cylinder) :
    (inv (cylinderSimplexFaceIso n V) p).2 = p.2 := by
  rw [cylinderSimplexFaceIso_def, Iso.snd_inv_cylinder_apply]

@[simp]
theorem cylinderSimplexFaceIso_idxIso_interval (s : ((simplex.{u} n).face V).Idx) :
    (cylinderSimplexFaceIso n V).idxIso (interval s) =
      interval ((simplexFaceIso n V).idxIso s) := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_interval]

@[simp]
theorem cylinderSimplexFaceIso_idxIso_atZero (s : ((simplex.{u} n).face V).Idx) :
    (cylinderSimplexFaceIso n V).idxIso (atZero s) = atZero ((simplexFaceIso n V).idxIso s) := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_atZero]

/-- The map of indices of the cylinder of `simplexFaceIso n V` sends the stratum `σ × {1}` to
`σ' × {1}`, where `σ'` is the image of `σ` under `simplexFaceVertexIso V`. The face `σ'` is
written with its set of vertices, so that `simp` computes them; it is
`Iso.faceOrderIso (simplexFaceIso n V) _ _ σ`. -/
@[simp]
theorem cylinderSimplexFaceIso_idxIso_atOne
    (σ : Face ((simplex.{u} n).face V).triangulation.K) :
    (cylinderSimplexFaceIso n V).idxIso (atOne σ) =
      atOne ⟨σ.val.map (simplexFaceVertexIso V).toEquiv.toEmbedding,
        Iso.faceOrderIso_apply_val (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
          (simplex_e_symm_simplexFaceIso_val V) σ ▸ (Iso.faceOrderIso _ _ _ σ).property⟩ := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_atOne]
  exact congrArg atOne (Subtype.ext (Iso.faceOrderIso_apply_val _ _ _ σ))

/-- The image of a face `σ` of the triangulation of the face of the standard simplex at `V`
under `simplexFaceVertexIso V`, read through the increasing enumeration of `V`, is the image of
`σ` among the vertices of the standard `n`-simplex: the face `σ'` of
`cylinderSimplexFaceIso_idxIso_atOne` consists of the positions in `V` of the vertices of `σ`. -/
theorem map_simplexEnum_faceOrderIso_simplexFaceIso
    (σ : Face ((simplex.{u} n).face V).triangulation.K) :
    (Iso.faceOrderIso (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
        (simplex_e_symm_simplexFaceIso_val V) σ).val.map (simplexEnum V).toEmbedding =
      σ.val.map ((simplex.{u} n).faceVertexEmb V) := by
  rw [Iso.faceOrderIso_apply_val, Finset.map_map,
    toEmbedding_simplexFaceVertexIso_trans_simplexEnum]

@[simp]
theorem cylinderSimplexFaceIso_idxIso_symm_interval (s : (simplex.{u} (V.val.card - 1)).Idx) :
    (cylinderSimplexFaceIso n V).idxIso.symm (interval s) =
      interval ((simplexFaceIso n V).idxIso.symm s) := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_symm_interval]

@[simp]
theorem cylinderSimplexFaceIso_idxIso_symm_atZero (s : (simplex.{u} (V.val.card - 1)).Idx) :
    (cylinderSimplexFaceIso n V).idxIso.symm (atZero s) =
      atZero ((simplexFaceIso n V).idxIso.symm s) := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_symm_atZero]

/-- The inverse of the map of indices of the cylinder of `simplexFaceIso n V` sends the stratum
`τ × {1}` to `τ' × {1}`, where `τ'` is the image of `τ` under the inverse of
`simplexFaceVertexIso V`. The face `τ'` is written with its set of vertices, so that `simp`
computes them; it is `(Iso.faceOrderIso (simplexFaceIso n V) _ _).symm τ`. -/
@[simp]
theorem cylinderSimplexFaceIso_idxIso_symm_atOne
    (τ : Face (simplex.{u} (V.val.card - 1)).triangulation.K) :
    (cylinderSimplexFaceIso n V).idxIso.symm (atOne τ) =
      atOne ⟨τ.val.map (simplexFaceVertexIso V).toEquiv.symm.toEmbedding,
        Iso.faceOrderIso_symm_apply_val (simplexFaceIso n V) (simplexFaceVertexIso V).toEquiv
          (simplex_e_symm_simplexFaceIso_val V) τ ▸
          ((Iso.faceOrderIso _ _ _).symm τ).property⟩ := by
  rw [cylinderSimplexFaceIso_def, Iso.cylinder_idxIso_symm_atOne]
  exact congrArg atOne (Subtype.ext (Iso.faceOrderIso_symm_apply_val _ _ _ τ))

/-! `simp` computes the coordinates of the image of a point under `cylinderSimplexFaceIso n V`
and under its inverse, the weights of the first one, and the vertices of the image of a stratum
`σ × {1}` and of its preimage. -/

example (p : ((simplex.{u} n).face V).cylinder) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    Convexity.StdSimplex.weights (cylinderSimplexFaceIso n V p).1 i =
      Convexity.StdSimplex.weights p.1.val (simplexEnum V i) := by
  simp

example (p : ((simplex.{u} n).face V).cylinder) : (cylinderSimplexFaceIso n V p).2 = p.2 := by
  simp

example (p : (simplex.{u} (V.val.card - 1)).cylinder) :
    (inv (cylinderSimplexFaceIso n V) p).2 = p.2 := by
  simp

example (p : (simplex.{u} (V.val.card - 1)).cylinder) :
    (inv (cylinderSimplexFaceIso n V) p).1.val = Convexity.StdSimplex.map (simplexEnum V) p.1 := by
  simp

example (σ : Face ((simplex.{u} n).face V).triangulation.K)
    (τ : Face (simplex.{u} (V.val.card - 1)).triangulation.K) :
    (cylinderSimplexFaceIso n V).idxIso (atOne σ) = atOne τ ↔
      τ.val = σ.val.map (simplexFaceVertexIso V).toEquiv.toEmbedding := by
  simp [Subtype.ext_iff, eq_comm]

example (τ : Face (simplex.{u} (V.val.card - 1)).triangulation.K)
    (σ : Face ((simplex.{u} n).face V).triangulation.K) :
    (cylinderSimplexFaceIso n V).idxIso.symm (atOne τ) = atOne σ ↔
      σ.val = τ.val.map (simplexFaceVertexIso V).toEquiv.symm.toEmbedding := by
  simp [Subtype.ext_iff, eq_comm]

end PLCell

end SymplecticGeometry

end
