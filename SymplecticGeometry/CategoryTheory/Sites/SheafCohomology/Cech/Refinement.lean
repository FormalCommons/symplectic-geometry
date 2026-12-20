/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit

/-!
# Vanishing of Čech cohomology when every family has a refinement killing its cohomology

Let `E : J → FormalCoproduct C` be a system of families, as in Tau Ceti's
`TauCeti.CategoryTheory.cechCohomology`, and `P` a presheaf with values in a preadditive category
`A`. The Čech cohomology of `P` for the system is the colimit of the cohomologies of the Čech
complexes of the families. If each family `E j` has a finer member `E k` of the system, with a
refinement `φ : E k ⟶ E j` whose induced map on degree `n` cohomology is zero, then every
structure map of that colimit is zero, so the colimit is zero.

Tau Ceti's `TauCeti.CategoryTheory.isZero_cechCohomology_obj_of_forall_exists_homologyMap_eq_zero`
proves a version in which the induced map need only kill each class, seen through a faithful
functor to abelian groups. The version here asks the map itself to be zero, and needs no such
functor, so it applies to any preadditive coefficients.

## Main results

* `isZero_cechCohomology_obj_of_forall_exists_homologyMap_cechComplexMap_eq_zero`, in the
  namespace `TauCeti.CategoryTheory`:
  the Čech cohomology vanishes if every family of the system has a finer member through which the
  map on cohomology is zero.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) (n : ℕ)
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A] [CategoryWithHomology A]
  [HasColimitsOfShape J A]

/-- **Vanishing by refinement.** The degree `n` Čech cohomology of `P` for the system `E` is zero
if every family `E j` has a finer member `E k`, `j ≤ k`, and a refinement `φ : E k ⟶ E j` that
induces the zero map on the degree `n` cohomology of the Čech complexes. -/
theorem isZero_cechCohomology_obj_of_forall_exists_homologyMap_cechComplexMap_eq_zero
    (P : Cᵒᵖ ⥤ A)
    (h : ∀ j : J, ∃ (k : J) (_ : j ≤ k) (φ : E k ⟶ E j),
      HomologicalComplex.homologyMap (cechComplexMap P φ) n = 0) :
    IsZero ((cechCohomology A E hE n).obj P) := by
  rw [IsZero.iff_id_eq_zero]
  refine cechCohomology_obj_hom_ext fun j ↦ ?_
  obtain ⟨k, hjk, φ, hφ⟩ := h j
  rw [Category.comp_id, comp_zero,
    ← homologyMap_cechComplexMap_comp_cechCohomologyι_app E hE n hjk φ P]
  -- the source of `(cechCohomologyι E hE n k).app P` is the homology of the Čech complex only
  -- after unfolding `cechCohomologyDiagram`, so `rw [hφ, zero_comp]` meets a motive that is not
  -- type-correct; `congrArg` composes `hφ` at the type of the homology itself
  exact (congrArg (· ≫ _) hφ).trans zero_comp

end TauCeti.CategoryTheory
