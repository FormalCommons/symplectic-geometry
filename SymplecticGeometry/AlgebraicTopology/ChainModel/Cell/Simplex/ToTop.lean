/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic
import TauCeti.AlgebraicTopology.TopologicalSimplex

/-!
# The standard simplex of the chain model as Mathlib's topological simplex

The standard `n`-simplex `SymplecticGeometry.PLCell.simplex n` of the chain model has the points
of `Convexity.StdSimplex ℝ (ULift (Fin (n + 1)))`, while Mathlib's topological simplex
`SimplexCategory.toTop.obj ⦋n⦌`, the source of singular simplices, is the `ULift` of
`Convexity.StdSimplex ℝ (Fin (n + 1))`. Pushing the weights forward along `ULift.down`
(Tau Ceti's `Equiv.stdSimplexHomeomorph` along `Equiv.ulift`) and lifting the result to the
`ULift` (Mathlib's `Homeomorph.ulift`) gives a homeomorphism between the two
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop`), which keeps the barycentric coordinates.
Tau Ceti's `TauCeti.SSet.stdSimplex.sdRealizationHomeomorph` ends with the same reindexing along
`Equiv.ulift`.

For `i : Fin (n + 2)`, the increasing enumeration of the vertices of the face
`SymplecticGeometry.PLCell.simplexFacet i` of `PLCell.simplex (n + 1)` opposite to the vertex `i`
is `Fin.succAbove i` (`SymplecticGeometry.PLCell.simplexEnum_simplexFacet`), so the inclusion
`SymplecticGeometry.PLCell.simplexFacetIncl i` of the face, read on `PLCell.simplex n` through the
inverse of `PLCell.simplexFaceIso`, is Mathlib's face map
`SimplexCategory.toTop.map (SimplexCategory.δ i)` under the homeomorphisms above
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop_simplexFacetIncl_apply`). This is
what makes the codimension-one faces of a simplex of the simplicial MF-set the faces of the
corresponding singular simplex [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.PLCell.simplexHomeomorphToTop n`: the homeomorphism from the standard
  `n`-simplex of the chain model to Mathlib's topological `n`-simplex.
* `SymplecticGeometry.PLCell.simplexHomeomorphStdSimplex n`: the homeomorphism from the standard
  `n`-simplex of the chain model to `Convexity.StdSimplex ℝ (Fin (n + 1))`.
* `SymplecticGeometry.PLCell.simplexFacetIncl i`: the inclusion of the face of the standard
  `(n + 1)`-simplex opposite to the vertex `i`, read on the standard `n`-simplex.

## Main results

* `SymplecticGeometry.PLCell.weights_down_simplexHomeomorphToTop_apply`,
  `SymplecticGeometry.PLCell.weights_simplexHomeomorphToTop_symm_apply`: the homeomorphism keeps
  the barycentric coordinates.
* `SymplecticGeometry.PLCell.simplexHomeomorphToTop_simplexFacetIncl_apply`: the inclusion
  `simplexFacetIncl i` of the face opposite to `i` is Mathlib's face map `toTop.map (δ i)`.
* `SymplecticGeometry.PLCell.down_simplexHomeomorphToTop_inv_simplexFaceIso_simplexFacet`: the
  same on the points of `Convexity.StdSimplex`, as the push-forward along `Fin.succAbove i`.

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
`Convexity.StdSimplex ℝ (Fin (n + 1))` is lifted to `SimplexCategory.toTop.obj ⦋n⦌` (the inverse of
`Homeomorph.ulift`). -/
def simplexHomeomorphToTop (n : ℕ) :
    simplex.{u} n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  Equiv.ulift.stdSimplexHomeomorph.trans Homeomorph.ulift.symm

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
      Convexity.StdSimplex.map ULift.up y.down := by
  rw [Homeomorph.symm_apply_eq]
  refine ULift.ext ?_
  rw [down_simplexHomeomorphToTop_apply, Convexity.StdSimplex.map_map]
  exact (Convexity.StdSimplex.map_id _).symm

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

/-! ### The homeomorphism with `Convexity.StdSimplex` -/

/-- The **standard `n`-simplex of the chain model as `Convexity.StdSimplex ℝ (Fin (n + 1))`**,
the source of the continuous maps of `TopCat.toSSetObjEquiv`: the weights of a point, indexed by
`ULift (Fin (n + 1))`, are pushed forward along `ULift.down` (`Equiv.stdSimplexHomeomorph` along
`Equiv.ulift`). It is `simplexHomeomorphToTop n` followed by `Homeomorph.ulift`
(`simplexHomeomorphStdSimplex_apply`). -/
def simplexHomeomorphStdSimplex (n : ℕ) :
    simplex.{u} n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) :=
  Equiv.ulift.stdSimplexHomeomorph

/-- The homeomorphism with `Convexity.StdSimplex` sends a point to the point of
`Convexity.StdSimplex` of its image under the homeomorphism with Mathlib's topological
simplex. -/
@[simp]
theorem simplexHomeomorphStdSimplex_apply {n : ℕ} (x : simplex.{u} n) :
    simplexHomeomorphStdSimplex n x = (simplexHomeomorphToTop n x).down :=
  (rfl)

/-- The inverse of the homeomorphism with `Convexity.StdSimplex` pushes the weights forward along
`ULift.up`. -/
theorem simplexHomeomorphStdSimplex_symm_apply {n : ℕ}
    (y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    ((simplexHomeomorphStdSimplex.{u} n).symm y :
        Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) =
      Convexity.StdSimplex.map ULift.up y := by
  rw [simplexHomeomorphStdSimplex, Equiv.stdSimplexHomeomorph_symm,
    Equiv.coe_stdSimplexHomeomorph, Equiv.ulift_symm_apply]

/-- The inverse of the homeomorphism with `Convexity.StdSimplex` keeps the barycentric
coordinates. -/
@[simp]
theorem weights_simplexHomeomorphStdSimplex_symm_apply {n : ℕ}
    (y : Convexity.StdSimplex ℝ (Fin (n + 1))) (i : ULift.{u} (Fin (n + 1))) :
    Convexity.StdSimplex.weights
        ((simplexHomeomorphStdSimplex.{u} n).symm y :
          Convexity.StdSimplex ℝ (ULift.{u} (Fin (n + 1)))) i =
      y.weights i.down := by
  rw [simplexHomeomorphStdSimplex_symm_apply]
  exact Convexity.StdSimplex.weights_map_apply_of_injective ULift.up_injective _ i.down

/-- The homeomorphism with Mathlib's topological simplex, applied to the inverse of the
homeomorphism with `Convexity.StdSimplex` at `y`, is the lift of `y`. -/
@[simp]
theorem down_simplexHomeomorphToTop_simplexHomeomorphStdSimplex_symm_apply {n : ℕ}
    (y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (simplexHomeomorphToTop n ((simplexHomeomorphStdSimplex.{u} n).symm y)).down = y :=
  (simplexHomeomorphStdSimplex.{u} n).apply_symm_apply y

/-- The inverse of the homeomorphism with `Convexity.StdSimplex`, applied to the point of
`Convexity.StdSimplex` of the image of `x` under the homeomorphism with Mathlib's topological
simplex, gives back `x`. -/
@[simp]
theorem simplexHomeomorphStdSimplex_symm_apply_down_simplexHomeomorphToTop_apply {n : ℕ}
    (x : simplex.{u} n) :
    (simplexHomeomorphStdSimplex n).symm (simplexHomeomorphToTop n x).down = x :=
  (simplexHomeomorphStdSimplex n).symm_apply_apply x

/-! ### The faces of codimension one -/

variable {n : ℕ}

/-- The **inclusion of the face opposite to a vertex** `i : Fin (n + 2)` of the standard
`(n + 1)`-simplex, read on the standard `n`-simplex: the cast along
`card_simplexFacet_sub_one i` to the standard simplex of dimension `(simplexFacet i).card - 1`,
the inverse of the identification `simplexFaceIso (n + 1) (simplexFacet i)` of the face with that
simplex, and the inclusion of the face. Under the homeomorphisms `simplexHomeomorphToTop` it is
Mathlib's face map `SimplexCategory.toTop.map (SimplexCategory.δ i)`
(`SymplecticGeometry.PLCell.simplexHomeomorphToTop_simplexFacetIncl_apply`). -/
def simplexFacetIncl (i : Fin (n + 2)) : C(simplex.{u} n, simplex.{u} (n + 1)) :=
  ((simplex.{u} (n + 1)).faceVal (simplexFacet i)).comp
    ((ContinuousMap.ofClass (ConcreteCategory.hom
      (inv (simplexFaceIso (n + 1) (simplexFacet i))))).comp
        (ContinuousMap.ofClass (ConcreteCategory.hom
          (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm)))))

/-- The inclusion of the face opposite to `i` maps `x` to the point of the face that
`simplexFaceIso (n + 1) (simplexFacet i)` sends to `x`, cast along
`card_simplexFacet_sub_one i`. -/
theorem simplexFacetIncl_apply (i : Fin (n + 2)) (x : simplex.{u} n) :
    simplexFacetIncl i x = (inv (simplexFaceIso (n + 1) (simplexFacet i))
      (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i).symm) x)).val :=
  (rfl)

/-- **The inclusion of the face opposite to `i` is Mathlib's face map.** For `i : Fin (n + 2)`,
the inclusion `simplexFacetIncl i` of the face of the standard `(n + 1)`-simplex opposite to `i`
corresponds under the homeomorphisms `simplexHomeomorphToTop` with Mathlib's topological simplices
to `SimplexCategory.toTop.map (SimplexCategory.δ i)`. -/
theorem simplexHomeomorphToTop_simplexFacetIncl_apply (i : Fin (n + 2)) (x : simplex.{u} n) :
    simplexHomeomorphToTop (n + 1) (simplexFacetIncl i x) =
      SimplexCategory.toTop.map (SimplexCategory.δ i) (simplexHomeomorphToTop n x) := by
  refine ULift.ext ?_
  rw [simplexFacetIncl_apply, SimplexCategory.toTop_map_down, down_simplexHomeomorphToTop_apply,
    down_simplexHomeomorphToTop_apply, coe_inv_simplexFaceIso_apply,
    map_eqToHom_simplex_apply (card_simplexFacet_sub_one i).symm,
    Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  refine congrArg (Convexity.StdSimplex.map · _) (funext fun j => ?_)
  rw [simplexEnum_simplexFacet, Fin.cast_cast, Fin.cast_eq_self]
  exact (SimplexCategory.δ_apply i j.down).symm

/-- The codimension-one faces of the standard simplex, on the points of Mathlib's
`Convexity.StdSimplex`: for `i : Fin (n + 2)`, the inclusion of the face opposite to `i`, read on
`PLCell.simplex n` through the inverse of `simplexFaceIso`, is the push-forward of the weights along
`Fin.succAbove i` under the homeomorphisms `simplexHomeomorphToTop`, as in the singular
simplicial set `TopCat.toSSet` (`TopCat.toSSetObjEquiv_δ_apply`). -/
theorem down_simplexHomeomorphToTop_inv_simplexFaceIso_simplexFacet (i : Fin (n + 2))
    (x : simplex.{u} ((simplexFacet.{u} i).val.card - 1)) :
    (simplexHomeomorphToTop (n + 1) (inv (simplexFaceIso (n + 1) (simplexFacet i)) x).val).down =
      Convexity.StdSimplex.map i.succAbove (simplexHomeomorphToTop n
        (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i)) x)).down := by
  have h := congrArg ULift.down (simplexHomeomorphToTop_simplexFacetIncl_apply i
    (eqToHom (congrArg simplex.{u} (card_simplexFacet_sub_one i)) x))
  -- The two casts along the number of vertices of the face cancel.
  have hx : ConcreteCategory.hom (eqToHom (congrArg simplex.{u}
      (card_simplexFacet_sub_one i).symm))
        (ConcreteCategory.hom (eqToHom (congrArg simplex.{u}
          (card_simplexFacet_sub_one i))) x) = x := by
    rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]
  rw [simplexFacetIncl_apply, hx, SimplexCategory.toTop_map_down] at h
  exact h.trans (congrArg (Convexity.StdSimplex.map · _) (funext (SimplexCategory.δ_apply i)))

end PLCell

end SymplecticGeometry

end
