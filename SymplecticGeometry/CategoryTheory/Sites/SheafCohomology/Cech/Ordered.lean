/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

/-!
# Vanishing of the ordered Čech complex in one degree

Let `W : κ → C` be a family in a thin category, indexed by a linearly ordered type, and let `P` be
a presheaf on `C`. If `P` is zero on every product `W (a 0) × ⋯ × W (a n)` along a strictly
increasing tuple `a`, then the degree `n` term of Tau Ceti's ordered Čech complex `Čₒ(W, P)` is
zero, since it is the product of these values. Through Tau Ceti's homotopy equivalence
`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv` between `Čₒ(W, P)` and the full Čech
complex `Č(W, P)`, the degree `n` cohomology of `Č(W, P)` is then zero as well.

This is how a cover of finite order, well-ordered, has Čech cohomology concentrated in the degrees
below its order.

## Main results

* `TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X_of_forall`: the degree `n`
  term of the ordered Čech complex is zero if the presheaf vanishes on the products along all
  strictly increasing tuples of length `n + 1`. It goes with Tau Ceti's
  `TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X`, for families with at most
  `n` members.
* `TauCeti.CategoryTheory.isZero_homology_cechComplexFunctor_obj_of_forall_strictMono`: under the
  same hypothesis, the Čech complex has zero cohomology in degree `n`.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.23, for the ordered Čech complex.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A]
  {κ : Type w} [LinearOrder κ] (W : κ → C)

/-- The degree `n` term of the ordered Čech complex `Čₒ(W, P)` is zero if `P` vanishes on every
product `W (a 0) × ⋯ × W (a n)` along a strictly increasing tuple `a`. -/
theorem isZero_strictMonoCechComplexFunctor_obj_X_of_forall (P : Cᵒᵖ ⥤ A) {n : ℕ}
    (h : ∀ a : Fin (n + 1) → κ, StrictMono a → IsZero (P.obj (op (∏ᶜ fun j ↦ W (a j))))) :
    IsZero (((strictMonoCechComplexFunctor W).obj P).X n) := by
  rw [IsZero.iff_id_eq_zero]
  exact strictMonoCechComplexFunctor_obj_X_hom_ext W P fun a ↦ (h a.val a.property).eq_of_tgt _ _

variable [Quiver.IsThin C] [CategoryWithHomology A]

/-- The Čech complex `Č(W, P)` of a family `W` in a thin category, indexed by a linearly ordered
type, has zero cohomology in degree `n` if `P` vanishes on every product
`W (a 0) × ⋯ × W (a n)` along a strictly increasing tuple `a`. -/
theorem isZero_homology_cechComplexFunctor_obj_of_forall_strictMono (P : Cᵒᵖ ⥤ A) {n : ℕ}
    (h : ∀ a : Fin (n + 1) → κ, StrictMono a → IsZero (P.obj (op (∏ᶜ fun j ↦ W (a j))))) :
    IsZero (((cechComplexFunctor W).obj P).homology n) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ (S := ((strictMonoCechComplexFunctor W).obj P).sc n)
    (isZero_strictMonoCechComplexFunctor_obj_X_of_forall W P h)).of_iso
      ((strictMonoCechComplexHomotopyEquiv W P).toHomologyIso n)

end TauCeti.CategoryTheory
