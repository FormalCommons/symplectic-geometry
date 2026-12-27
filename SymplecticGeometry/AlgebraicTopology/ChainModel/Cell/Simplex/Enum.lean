/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic

/-!
# The increasing identification of a standard simplex with `PLCell.simplex n`

Let `κ` be a nonempty finite linearly ordered type with `n + 1` elements. Its increasing
enumeration `SymplecticGeometry.PLCell.stdSimplexEnum h : ULift (Fin (n + 1)) ≃o κ`, Mathlib's
`Fintype.orderIsoFinOfCardEq` read through `ULift`, identifies the standard simplex
`PLCell.stdSimplex κ` with the standard `n`-simplex `PLCell.simplex n`
(`SymplecticGeometry.PLCell.stdSimplexIsoSimplex h`): a point goes to the point with the same
weights, listed in the increasing order of `κ`.

These identifications are compatible with faces: the face at `V` of `stdSimplexIsoSimplex h`,
followed by `PLCell.simplexFaceIso` at the image of `V` (and the isomorphism `eqToHom` between
standard simplices of equal dimensions), is `PLCell.stdSimplexFaceIso V` followed by the
increasing identification for `V`
(`SymplecticGeometry.PLCell.stdSimplexIsoSimplex_face_comp_simplexFaceIso`). They are also
compatible with strictly increasing bijections `e : κ ≃ κ'`: `stdSimplexCongr e` followed by the
identification for `κ'` is the identification for `κ`
(`SymplecticGeometry.PLCell.stdSimplexCongr_comp_stdSimplexIsoSimplex`). Both follow from the
formula for the weights and the uniqueness of increasing enumerations
(`SymplecticGeometry.PLCell.stdSimplexEnum_unique`), as for
`SymplecticGeometry.PLCell.simplexFaceIso_face_comp_simplexFaceIso`, whose proof the first
follows.

The face of the cylinder on a cell at `σ × {1}` is the standard simplex on `σ`
(`SymplecticGeometry.PLCell.cylinderFaceAtOneIso`); the identifications here read it as a
standard simplex of dimension `σ.card - 1`, as the standard simplices with their faces form an
MF-set [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplexEnum h`: the increasing enumeration of `κ`.
* `SymplecticGeometry.PLCell.stdSimplexIsoSimplex h`: the standard simplex on `κ` is the
  standard `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.weights_stdSimplexIsoSimplex_apply`: the weights of the image of a
  point are its weights, listed in the order of `κ`.
* `SymplecticGeometry.PLCell.stdSimplexIsoSimplex_face_comp_simplexFaceIso`: compatibility with
  faces.
* `SymplecticGeometry.PLCell.stdSimplexCongr_comp_stdSimplexIsoSimplex`: compatibility with
  strictly increasing bijections of vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace PLCell

universe u

variable {κ : Type u} [LinearOrder κ] [Fintype κ] {n : ℕ}

/-- The **increasing enumeration** of a finite linearly ordered type `κ` with `n + 1` elements by
the vertices of the standard `n`-simplex: Mathlib's `Fintype.orderIsoFinOfCardEq`, read through
`ULift`. -/
def stdSimplexEnum (h : Fintype.card κ = n + 1) : ULift.{u} (Fin (n + 1)) ≃o κ :=
  ULift.orderIso.trans (Fintype.orderIsoFinOfCardEq κ h)

/-- The increasing enumeration of `κ` is `Fintype.orderIsoFinOfCardEq`, read through `ULift`. -/
theorem stdSimplexEnum_apply (h : Fintype.card κ = n + 1) (i : ULift.{u} (Fin (n + 1))) :
    stdSimplexEnum h i = Fintype.orderIsoFinOfCardEq κ h i.down :=
  (rfl)

/-- A strictly increasing map from the vertices of the standard `n`-simplex to a linearly
ordered type with `n + 1` elements is its increasing enumeration. -/
theorem stdSimplexEnum_unique (h : Fintype.card κ = n + 1) {f : ULift.{u} (Fin (n + 1)) → κ}
    (hf : StrictMono f) : f = stdSimplexEnum h := by
  have hc : (Finset.univ : Finset κ).card = n + 1 := by rw [Finset.card_univ, h]
  have h₁ := Finset.orderEmbOfFin_unique hc (f := fun i => f ⟨i⟩) (fun _ => Finset.mem_univ _)
    fun _ _ hij => hf hij
  have h₂ := Finset.orderEmbOfFin_unique hc (f := fun i => stdSimplexEnum h ⟨i⟩)
    (fun _ => Finset.mem_univ _) fun _ _ hij => (stdSimplexEnum h).strictMono hij
  funext i
  exact (congrFun h₁ i.down).trans (congrFun h₂ i.down).symm

variable [Nonempty κ]

/-- **The standard simplex on a finite linearly ordered type `κ` with `n + 1` elements is the
standard `n`-simplex.** A point goes to the point with the same weights, listed in the
increasing order of `κ`: this is the isomorphism of standard simplices along the inverse of the
increasing enumeration `stdSimplexEnum h` of `κ`. -/
def stdSimplexIsoSimplex (h : Fintype.card κ = n + 1) : stdSimplex κ ⟶ simplex.{u} n :=
  stdSimplexCongr (stdSimplexEnum h).symm.toEquiv

theorem stdSimplexIsoSimplex_def (h : Fintype.card κ = n + 1) :
    stdSimplexIsoSimplex h = stdSimplexCongr (stdSimplexEnum h).symm.toEquiv :=
  (rfl)

/-- The increasing identification of the standard simplex on `κ` with the standard `n`-simplex
keeps the weights of a point, listed in the order of `κ`. -/
@[simp]
theorem weights_stdSimplexIsoSimplex_apply (h : Fintype.card κ = n + 1) (x : stdSimplex κ)
    (i : ULift.{u} (Fin (n + 1))) :
    Convexity.StdSimplex.weights (stdSimplexIsoSimplex h x) i =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ κ) (stdSimplexEnum h i) := by
  rw [stdSimplexIsoSimplex_def, weights_stdSimplexCongr_apply, OrderIso.toEquiv_symm,
    Equiv.symm_symm, OrderIso.coe_toEquiv]

/-- The increasing identification of the standard simplex on `κ` with the standard `n`-simplex
sends a nonempty set of vertices to its image under the inverse of the increasing enumeration. -/
@[simp]
theorem coe_stdSimplexIsoSimplex_idxIso_apply (h : Fintype.card κ = n + 1)
    (V : (stdSimplex κ).Idx) :
    ((stdSimplexIsoSimplex h).idxIso V).val =
      V.val.map (stdSimplexEnum h).symm.toEquiv.toEmbedding :=
  coe_coe_stdSimplexCongr_idxIso_apply _ V

/-- The map of indices of the increasing identification keeps the number of vertices. -/
theorem card_coe_stdSimplexIsoSimplex_idxIso_apply (h : Fintype.card κ = n + 1)
    (V : (stdSimplex κ).Idx) : ((stdSimplexIsoSimplex h).idxIso V).val.card = V.val.card := by
  rw [coe_stdSimplexIsoSimplex_idxIso_apply, Finset.card_map]

/-- A stratum of the standard simplex on `κ`, seen as a linearly ordered type, has
`V.card - 1 + 1` elements. -/
theorem card_coe_sort_stdSimplex_idx (V : (stdSimplex κ).Idx) :
    Fintype.card V.val = V.val.card - 1 + 1 := by
  rw [Fintype.card_coe, Nat.sub_one_add_one V.property.card_ne_zero]

/-- The increasing enumeration of the image `U` of a stratum `V` of the standard simplex on `κ`
under the increasing identification, followed by the increasing enumeration of `κ`, is the
increasing enumeration of `V`, read through the cast of vertices along `U.card = V.card`. -/
theorem stdSimplexEnum_simplexEnum_of_stdSimplexIsoSimplex_idxIso_eq
    (h : Fintype.card κ = n + 1) (V : (stdSimplex κ).Idx) {U : (simplex.{u} n).Idx}
    (hU : (stdSimplexIsoSimplex h).idxIso V = U) (i : ULift.{u} (Fin (V.val.card - 1 + 1))) :
    stdSimplexEnum h (simplexEnum U
        ⟨Fin.cast (by rw [← hU, card_coe_stdSimplexIsoSimplex_idxIso_apply]) i.down⟩) =
      (stdSimplexEnum (card_coe_sort_stdSimplex_idx V) i : κ) := by
  have hc : V.val.card = V.val.card - 1 + 1 :=
    (Fintype.card_coe V.val).symm.trans (card_coe_sort_stdSimplex_idx V)
  -- Both sides are strictly increasing in `i` with values in `V`, so both are the increasing
  -- enumeration of `V`.
  have hmem : ∀ u : ULift.{u} (Fin (n + 1)), u ∈ U.val → stdSimplexEnum h u ∈ V.val := by
    intro u hu
    rw [← hU, coe_stdSimplexIsoSimplex_idxIso_apply] at hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    simpa using hj
  have hcU : V.val.card - 1 + 1 = U.val.card - 1 + 1 := by
    rw [← hU, card_coe_stdSimplexIsoSimplex_idxIso_apply]
  have h₁ := Finset.orderEmbOfFin_unique hc
    (f := fun j => stdSimplexEnum h (simplexEnum U ⟨Fin.cast hcU j⟩))
    (fun _ => hmem _ (simplexEnum_mem U _))
    fun _ _ hij => (stdSimplexEnum h).strictMono ((simplexEnum U).strictMono
      (ULift.up_lt.mpr (Fin.cast_strictMono hcU hij)))
  have h₂ := Finset.orderEmbOfFin_unique hc
    (f := fun j => (stdSimplexEnum (card_coe_sort_stdSimplex_idx V) ⟨j⟩ : κ))
    (fun _ => Subtype.property _)
    fun _ _ hij => (stdSimplexEnum (card_coe_sort_stdSimplex_idx V)).strictMono
      (ULift.up_lt.mpr hij)
  exact (congrFun h₁ i.down).trans (congrFun h₂ i.down).symm

/-- The increasing identifications are compatible with faces: the face at `V` of the increasing
identification of the standard simplex on `κ` with the standard `n`-simplex, followed by
`simplexFaceIso` at the image of `V` (and the isomorphism `eqToHom` between standard simplices of
equal dimensions), is `stdSimplexFaceIso V` followed by the increasing identification of the
standard simplex on `V` with the standard simplex of dimension `V.card - 1`. -/
theorem stdSimplexIsoSimplex_face_comp_simplexFaceIso (h : Fintype.card κ = n + 1)
    (V : (stdSimplex κ).Idx) :
    (stdSimplexIsoSimplex h).face V ≫ simplexFaceIso n ((stdSimplexIsoSimplex h).idxIso V) ≫
      eqToHom (congrArg simplex
        (congrArg (· - 1) (card_coe_stdSimplexIsoSimplex_idxIso_apply h V))) =
      stdSimplexFaceIso V ≫ stdSimplexIsoSimplex (card_coe_sort_stdSimplex_idx V) := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [comp_apply, comp_apply, weights_eqToHom_simplex_apply
      (congrArg (· - 1) (card_coe_stdSimplexIsoSimplex_idxIso_apply h V)),
    weights_simplexFaceIso_apply, Iso.face_apply_coe, weights_stdSimplexIsoSimplex_apply,
    comp_apply, weights_stdSimplexIsoSimplex_apply, weights_stdSimplexFaceIso_apply,
    stdSimplexEnum_simplexEnum_of_stdSimplexIsoSimplex_idxIso_eq h V rfl]

/-- The increasing identifications are compatible with strictly increasing bijections of
vertices: for `e : κ ≃ κ'` strictly increasing, the isomorphism of standard simplices along `e`,
followed by the increasing identification for `κ'`, is the increasing identification for
`κ`. -/
theorem stdSimplexCongr_comp_stdSimplexIsoSimplex {κ' : Type u} [LinearOrder κ'] [Fintype κ']
    [Nonempty κ'] (e : κ ≃ κ') (he : StrictMono e) (h : Fintype.card κ = n + 1)
    (h' : Fintype.card κ' = n + 1) :
    stdSimplexCongr e ≫ stdSimplexIsoSimplex h' = stdSimplexIsoSimplex h := by
  rw [stdSimplexIsoSimplex_def, stdSimplexIsoSimplex_def, stdSimplexCongr_trans]
  congr 1
  -- Both equivalences send `e (stdSimplexEnum h i)` to `i`, since `e ∘ stdSimplexEnum h` is the
  -- increasing enumeration of `κ'`.
  have he' : ⇑e ∘ stdSimplexEnum h = stdSimplexEnum h' :=
    stdSimplexEnum_unique h' (he.comp (stdSimplexEnum h).strictMono)
  refine Equiv.ext fun j => ?_
  obtain ⟨i, rfl⟩ := (stdSimplexEnum h).surjective j
  simp only [Equiv.trans_apply, OrderIso.toEquiv_symm]
  rw [← Function.comp_apply (f := e), he']
  simp

end PLCell

end SymplecticGeometry

end
