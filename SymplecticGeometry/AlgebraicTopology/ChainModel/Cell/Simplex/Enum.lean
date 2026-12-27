/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
import SymplecticGeometry.Data.Finset.Sort

/-!
# The increasing identification of a standard simplex with `PLCell.simplex n`

Let `κ` be a nonempty finite linearly ordered type with `n + 1` elements. Its increasing
enumeration `SymplecticGeometry.PLCell.stdSimplexEnum h : ULift (Fin (n + 1)) ≃o κ`, Mathlib's
`Fintype.orderIsoFinOfCardEq` read through `ULift`, identifies the standard simplex
`PLCell.stdSimplex κ` with the standard `n`-simplex `PLCell.simplex n`
(`SymplecticGeometry.PLCell.stdSimplexIsoSimplex h`): a point goes to the point with the same
weights, listed in the increasing order of `κ`.

For a finite set `s` of a linearly ordered type, the increasing enumeration of `s`, seen as a
type, is Mathlib's `Finset.orderEmbOfFin`
(`SymplecticGeometry.PLCell.coe_stdSimplexEnum_apply`). The identifications are compatible with
strictly increasing bijections `e : κ ≃ κ'`: `stdSimplexCongr e` followed by the identification
for `κ'` is the identification for `κ`
(`SymplecticGeometry.PLCell.stdSimplexCongr_comp_stdSimplexIsoSimplex`), by the uniqueness of
increasing enumerations (`SymplecticGeometry.PLCell.stdSimplexEnum_unique`).

The identifications of the faces of `PLCell.simplex n` with standard simplices,
`SymplecticGeometry.PLCell.simplexFaceIso`, and of the faces of the cylinder on a cell at
`σ × {1}`, `SymplecticGeometry.PLCell.cylinderFaceAtOneSimplexIso`, are built on
`stdSimplexIsoSimplex`, as the standard simplices with their faces form an MF-set
[Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.stdSimplexEnum h`: the increasing enumeration of `κ`.
* `SymplecticGeometry.PLCell.stdSimplexIsoSimplex h`: the standard simplex on `κ` is the
  standard `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.weights_stdSimplexIsoSimplex_apply`: the weights of the image of a
  point are its weights, listed in the order of `κ`.
* `SymplecticGeometry.PLCell.coe_stdSimplexEnum_apply`: the increasing enumeration of a finite
  set is `Finset.orderEmbOfFin`.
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
  -- `f` is a bijection, hence an order isomorphism, and order isomorphisms between well-ordered
  -- types are unique.
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf.injective, by rw [Fintype.card_ulift, Fintype.card_fin, h]⟩).surjective
  exact congrArg DFunLike.coe (Subsingleton.elim (hf.orderIsoOfSurjective f hs) (stdSimplexEnum h))

/-- The increasing enumeration of a finite set `s` of `n + 1` elements of a linearly ordered type,
seen as a type, is Mathlib's `Finset.orderEmbOfFin`. -/
theorem coe_stdSimplexEnum_apply {α : Type u} [LinearOrder α] {s : Finset α}
    (h : Fintype.card s = n + 1) (i : ULift.{u} (Fin (n + 1))) :
    (stdSimplexEnum h i : α) = s.orderEmbOfFin ((Fintype.card_coe s).symm.trans h) i.down := by
  rw [stdSimplexEnum_apply, Finset.coe_orderIsoFinOfCardEq_apply]

variable [Nonempty κ]

/-- **The standard simplex on a finite linearly ordered type `κ` with `n + 1` elements is the
standard `n`-simplex.** A point goes to the point with the same weights, listed in the
increasing order of `κ`: this is the isomorphism of standard simplices along the inverse of the
increasing enumeration `stdSimplexEnum h` of `κ`. -/
def stdSimplexIsoSimplex (h : Fintype.card κ = n + 1) : stdSimplex κ ⟶ simplex.{u} n :=
  stdSimplexCongr (stdSimplexEnum h).symm.toEquiv

/-- The increasing identification is the isomorphism of standard simplices along the inverse of
the increasing enumeration of `κ`. -/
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

/-- The increasing identifications of the standard simplex on `κ` with standard simplices of
equal dimensions `k = m` differ by the isomorphism `eqToHom` between those standard simplices. -/
theorem stdSimplexIsoSimplex_comp_eqToHom {k m : ℕ} (hk : Fintype.card κ = k + 1) (e : k = m)
    (hm : Fintype.card κ = m + 1) :
    stdSimplexIsoSimplex hk ≫ eqToHom (congrArg simplex e) = stdSimplexIsoSimplex hm := by
  subst e
  simp

/-- The inverses of the increasing identifications of the standard simplex on `κ` with standard
simplices of equal dimensions `k = m` agree on a point of the standard `k`-simplex and on its
image under the isomorphism `eqToHom` to the standard `m`-simplex. -/
theorem inv_stdSimplexIsoSimplex_apply_eqToHom {k m : ℕ} (hk : Fintype.card κ = k + 1)
    (e : k = m) (hm : Fintype.card κ = m + 1) (x : simplex.{u} k) :
    inv (stdSimplexIsoSimplex hk) x =
      inv (stdSimplexIsoSimplex hm) (ConcreteCategory.hom (eqToHom (congrArg simplex e)) x) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.id_apply]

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

/-- The inverse of the increasing identification of the standard simplex on `κ` with the standard
`n`-simplex pushes the weights of a point forward along the increasing enumeration of `κ`. -/
@[simp]
theorem coe_inv_stdSimplexIsoSimplex_apply (h : Fintype.card κ = n + 1) (y : simplex.{u} n) :
    (inv (stdSimplexIsoSimplex h) y : Convexity.StdSimplex ℝ κ) =
      Convexity.StdSimplex.map (stdSimplexEnum h) y := by
  rw [stdSimplexIsoSimplex_def, inv_stdSimplexCongr, coe_stdSimplexCongr, OrderIso.toEquiv_symm,
    Equiv.symm_symm, OrderIso.coe_toEquiv]

/-- The inverse of the map of indices of the increasing identification sends a nonempty set of
vertices of the standard `n`-simplex to its image under the increasing enumeration of `κ`. -/
@[simp]
theorem coe_stdSimplexIsoSimplex_idxIso_symm_apply (h : Fintype.card κ = n + 1)
    (U : (simplex.{u} n).Idx) :
    ((stdSimplexIsoSimplex h).idxIso.symm U).val =
      U.val.map (stdSimplexEnum h).toEquiv.toEmbedding := by
  rw [← inv_idxIso, stdSimplexIsoSimplex_def, inv_stdSimplexCongr,
    coe_coe_stdSimplexCongr_idxIso_apply, OrderIso.toEquiv_symm, Equiv.symm_symm]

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
