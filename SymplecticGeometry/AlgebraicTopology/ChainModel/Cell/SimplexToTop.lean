/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex
import TauCeti.AlgebraicTopology.TopologicalSimplex

/-!
# The standard simplex of the chain model as Mathlib's topological simplex

The standard `n`-simplex `SymplecticGeometry.PLCell.simplex n` of the chain model has the points
of `Convexity.StdSimplex ℝ (ULift (Fin (n + 1)))`, while Mathlib's topological simplex
`SimplexCategory.toTop.obj ⦋n⦌`, the source of singular simplices, is the `ULift` of
`Convexity.StdSimplex ℝ (Fin (n + 1))`. Pushing the weights forward along `ULift.down`
(Tau Ceti's `Equiv.stdSimplexHomeomorph` along `Equiv.ulift`) and lifting the result to the
`ULift` gives a homeomorphism between the two
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop`), which keeps the barycentric coordinates.
Tau Ceti's `TauCeti.SSet.stdSimplex.sdRealizationHomeomorph` ends with the same reindexing along
`Equiv.ulift`.

For `i : Fin (n + 2)`, the codimension-one face of `PLCell.simplex (n + 1)` opposite to the
vertex `i` is the stratum `SymplecticGeometry.PLCell.simplexFacet i`, of vertex set
`Finset.univ.erase ⟨i⟩` and of dimension `n`. The increasing enumeration of its vertices is
`Fin.succAbove i` (`SymplecticGeometry.PLCell.simplexEnum_simplexFacet`), so the inclusion of the
face, read on `PLCell.simplex n` through the inverse of `PLCell.simplexFaceIso`, is Mathlib's
face map `SimplexCategory.toTop.map (SimplexCategory.δ i)` under the homeomorphisms above
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop_inv_simplexFaceIso_simplexFacet`). This is
what makes the codimension-one faces of a simplex of the simplicial MF-set the faces of the
corresponding singular simplex [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.simplexHomeomorphToTop n`: the homeomorphism from the standard
  `n`-simplex of the chain model to Mathlib's topological `n`-simplex.
* `SymplecticGeometry.PLCell.simplexFacet i`: the codimension-one face of the standard
  `(n + 1)`-simplex opposite to the vertex `i`.

## Main results

* `SymplecticGeometry.PLCell.weights_down_simplexHomeomorphToTop_apply`,
  `SymplecticGeometry.PLCell.weights_simplexHomeomorphToTop_symm_apply`: the homeomorphism keeps
  the barycentric coordinates.
* `SymplecticGeometry.PLCell.simplex_dim_simplexFacet`: the face opposite to a vertex has
  dimension `n`.
* `SymplecticGeometry.PLCell.simplexHomeomorphToTop_inv_simplexFaceIso_simplexFacet`: the
  inclusion of the face opposite to `i` is Mathlib's face map `toTop.map (δ i)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Simplicial

namespace SymplecticGeometry

namespace PLCell

universe u

/-! ### The homeomorphism with Mathlib's topological simplex -/

/-- The **standard `n`-simplex of the chain model is Mathlib's topological `n`-simplex**: the
weights of a point, indexed by `ULift (Fin (n + 1))`, are pushed forward along `ULift.down`
(`Equiv.stdSimplexHomeomorph` along `Equiv.ulift`), and the resulting point of
`Convexity.StdSimplex ℝ (Fin (n + 1))` is lifted to `SimplexCategory.toTop.obj ⦋n⦌`. -/
def simplexHomeomorphToTop (n : ℕ) :
    simplex.{u} n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ where
  toFun x := ULift.up (Equiv.ulift.stdSimplexHomeomorph x)
  invFun y := Equiv.ulift.symm.stdSimplexHomeomorph y.down
  left_inv x := by simp only [← Equiv.stdSimplexHomeomorph_symm, Homeomorph.symm_apply_apply]
  right_inv y := by
    simp only [← Equiv.stdSimplexHomeomorph_symm, Homeomorph.apply_symm_apply]
    -- Structure eta for `ULift`; `ULift.up_down` does not apply, as the type of `y` is
    -- `ULift` only after unfolding `SimplexCategory.toTop`.
    rfl
  continuous_toFun := continuous_uliftUp.comp (Homeomorph.continuous _)
  continuous_invFun := (Homeomorph.continuous _).comp continuous_uliftDown

/-- The homeomorphism with Mathlib's topological simplex pushes the weights forward along
`ULift.down`. -/
theorem down_simplexHomeomorphToTop_apply {n : ℕ} (x : simplex.{u} n) :
    (simplexHomeomorphToTop n x).down =
      Convexity.StdSimplex.map ULift.down
        (x : Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) :=
  congrFun (Equiv.coe_stdSimplexHomeomorph (R := ℝ) _) _

/-- The inverse of the homeomorphism with Mathlib's topological simplex pushes the weights
forward along `ULift.up`. -/
theorem coe_simplexHomeomorphToTop_symm_apply {n : ℕ}
    (y : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    ((simplexHomeomorphToTop n).symm y : Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) =
      Convexity.StdSimplex.map ULift.up y.down :=
  congrFun (Equiv.coe_stdSimplexHomeomorph (R := ℝ) _) _

/-- The homeomorphism with Mathlib's topological simplex keeps the barycentric coordinates. -/
@[simp]
theorem weights_down_simplexHomeomorphToTop_apply {n : ℕ} (x : simplex.{u} n) (i : Fin (n + 1)) :
    Convexity.StdSimplex.weights (simplexHomeomorphToTop n x).down i =
      Convexity.StdSimplex.weights (x : Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1))))
        ⟨i⟩ := by
  rw [down_simplexHomeomorphToTop_apply]
  exact Convexity.StdSimplex.weights_map_apply_of_injective ULift.down_injective _ ⟨i⟩

/-- The inverse of the homeomorphism with Mathlib's topological simplex keeps the barycentric
coordinates. -/
@[simp]
theorem weights_simplexHomeomorphToTop_symm_apply {n : ℕ}
    (y : SimplexCategory.toTop.{u}.obj ⦋n⦌) (i : ULift.{u} (Fin (n + 1))) :
    Convexity.StdSimplex.weights
        ((simplexHomeomorphToTop n).symm y : Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) i =
      Convexity.StdSimplex.weights y.down i.down := by
  rw [coe_simplexHomeomorphToTop_symm_apply]
  exact Convexity.StdSimplex.weights_map_apply_of_injective ULift.up_injective _ i.down

/-! ### The faces of codimension one -/

variable {n : ℕ}

/-- The **face of the standard `(n + 1)`-simplex opposite to the vertex `i`**: the stratum whose
set of vertices is that of all vertices but `i`. -/
def simplexFacet (i : Fin (n + 2)) : (simplex.{u} (n + 1)).Idx :=
  ⟨Finset.univ.erase ⟨i⟩, Finset.univ_nontrivial.erase_nonempty⟩

/-- The face opposite to `i` has the vertices other than `i`. -/
@[simp]
theorem coe_simplexFacet (i : Fin (n + 2)) :
    (simplexFacet.{u} i).val = Finset.univ.erase ⟨i⟩ :=
  (rfl)

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex has `n + 1` vertices. -/
theorem card_simplexFacet (i : Fin (n + 2)) : (simplexFacet.{u} i).val.card = n + 1 := by
  rw [coe_simplexFacet, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_ulift, Fintype.card_fin, Nat.add_sub_cancel_right (n + 1) 1]

/-- The number of vertices of the face opposite to a vertex of the standard `(n + 1)`-simplex,
less one, is `n`: this is the dimension of the standard simplex that `simplexFaceIso`
identifies the face with. -/
theorem card_simplexFacet_sub_one (i : Fin (n + 2)) : (simplexFacet.{u} i).val.card - 1 = n := by
  rw [card_simplexFacet, Nat.add_sub_cancel]

/-- The face opposite to a vertex of the standard `(n + 1)`-simplex has dimension `n`. -/
theorem simplex_dim_simplexFacet (i : Fin (n + 2)) :
    (simplex.{u} (n + 1)).dim (simplexFacet i) = n := by
  rw [simplex_dim, card_simplexFacet_sub_one]

/-- The increasing enumeration of the vertices of the face opposite to `i` is `Fin.succAbove i`,
up to the cast along the number of its vertices. -/
theorem simplexEnum_simplexFacet (i : Fin (n + 2))
    (j : ULift.{u} (Fin ((simplexFacet.{u} i).val.card - 1 + 1))) :
    simplexEnum (simplexFacet i) j =
      ⟨i.succAbove (Fin.cast (congrArg (· + 1) (card_simplexFacet_sub_one i)) j.down)⟩ := by
  have hc := congrArg (· + 1) (card_simplexFacet_sub_one.{u} i)
  have hmem (v : ULift.{u} (Fin (n + 2))) (hv : v.down ≠ i) : v ∈ (simplexFacet.{u} i).val := by
    rw [coe_simplexFacet]
    exact Finset.mem_erase.mpr ⟨fun h => hv (congrArg ULift.down h), Finset.mem_univ _⟩
  exact congrFun (simplexEnum_unique (simplexFacet i)
    (f := fun j => ⟨i.succAbove (Fin.cast hc j.down)⟩) (fun j => hmem _ (Fin.succAbove_ne i _))
    fun _ _ hjk => (Fin.strictMono_succAbove i) (Fin.cast_strictMono hc hjk)).symm j

/-- The isomorphism `eqToHom` between standard simplices of equal dimensions, followed by a
push-forward of the weights along `f`, is the push-forward along `f` read through the cast of
vertices. -/
theorem map_eqToHom_simplex_apply {α : Type*} {m k : ℕ} (h : m = k) (x : simplex.{u} m)
    (f : ULift.{u} (Fin (k + 1)) → α) :
    Convexity.StdSimplex.map (R := ℝ) f (eqToHom (congrArg simplex.{u} h) x) =
      Convexity.StdSimplex.map (fun j => f ⟨Fin.cast (congrArg (· + 1) h) j.down⟩)
        (x : Convexity.StdSimplex ℝ (ULift.{u} (Fin (m + 1)))) := by
  subst h
  rw [eqToHom_refl, id_apply]
  -- The cast along `rfl` is the identity, and `ULift` has structure eta.
  rfl

/-- **The codimension-one faces of the standard simplex are Mathlib's face maps.** For
`i : Fin (n + 2)`, the standard `n`-simplex, identified with the face of the standard
`(n + 1)`-simplex opposite to `i` by the inverse of `simplexFaceIso` and included into the
`(n + 1)`-simplex, corresponds under the homeomorphisms `simplexHomeomorphToTop` with Mathlib's
topological simplices to `SimplexCategory.toTop.map (SimplexCategory.δ i)`. -/
theorem simplexHomeomorphToTop_inv_simplexFaceIso_simplexFacet (i : Fin (n + 2))
    (x : simplex.{u} n) :
    simplexHomeomorphToTop (n + 1)
        (inv (simplexFaceIso (n + 1) (simplexFacet i))
          (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) x)).val =
      SimplexCategory.toTop.map (SimplexCategory.δ i) (simplexHomeomorphToTop n x) := by
  refine ULift.ext ?_
  rw [SimplexCategory.toTop_map_down, down_simplexHomeomorphToTop_apply,
    down_simplexHomeomorphToTop_apply, coe_inv_simplexFaceIso_apply,
    map_eqToHom_simplex_apply (card_simplexFacet_sub_one i).symm,
    Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  refine congrArg (Convexity.StdSimplex.map · _) (funext fun j => ?_)
  rw [simplexEnum_simplexFacet, Fin.cast_cast, Fin.cast_eq_self]
  exact (SimplexCategory.δ_apply i j.down).symm

end PLCell

end SymplecticGeometry

end
