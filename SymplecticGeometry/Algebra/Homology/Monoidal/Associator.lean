/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal

/-!
# The associator of homological complexes on summands

For homological complexes `K₁`, `K₂`, `K₃` whose tensor products and associator
(`HomologicalComplex.associator`) exist, this file computes the associator on the summand
`K₁_p ⊗ K₂_q ⊗ K₃_r` of `(K₁ ⊗ K₂) ⊗ K₃` in degree `j`: it is the associator
`(K₁_p ⊗ K₂_q) ⊗ K₃_r ≅ K₁_p ⊗ (K₂_q ⊗ K₃_r)` of `C`, followed by the inclusion of that summand
into `K₁ ⊗ (K₂ ⊗ K₃)`.

## Main results

* `HomologicalComplex.ιTensorObj_ιTensorObj_associator_hom_f`: the associator on summands.

The statement and its proof are those of Tau Ceti's `HomologicalComplex.ι_ι_associator_hom`,
which assumes that the tensor products of all graded objects exist and preserve the
coproducts. Here only the instances that the associator of `K₁`, `K₂`, `K₃` needs are assumed.
The proof goes through Mathlib's `HomologicalComplex.ι_mapBifunctorAssociatorX_hom`.
-/

public section

open CategoryTheory MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  (K₁ K₂ K₃ : HomologicalComplex C c)
  [HasTensor K₁ K₂] [HasTensor K₂ K₃] [HasTensor (tensorObj K₁ K₂) K₃]
  [HasTensor K₁ (tensorObj K₂ K₃)] [HasGoodTensor₁₂ K₁ K₂ K₃] [HasGoodTensor₂₃ K₁ K₂ K₃]

/-- On the summand `K₁_p ⊗ K₂_q ⊗ K₃_r` of `(K₁ ⊗ K₂) ⊗ K₃` in degree `j`, the associator of
homological complexes is the associator `(K₁_p ⊗ K₂_q) ⊗ K₃_r ≅ K₁_p ⊗ (K₂_q ⊗ K₃_r)` followed
by the inclusion of that summand into `K₁ ⊗ (K₂ ⊗ K₃)`. The intermediate degrees `pq` and `qr`
are any degrees equal to `p + q` and `q + r`. -/
@[reassoc]
lemma ιTensorObj_ιTensorObj_associator_hom_f (p q r pq qr j : I) (hpq : p + q = pq)
    (hqr : q + r = qr) (h : pq + r = j) (h' : p + qr = j) :
    ιTensorObj K₁ K₂ p q pq hpq ▷ K₃.X r ≫ ιTensorObj (tensorObj K₁ K₂) K₃ pq r j h ≫
        (associator K₁ K₂ K₃).hom.f j =
      (α_ _ _ _).hom ≫ K₁.X p ◁ ιTensorObj K₂ K₃ q r qr hqr ≫
        ιTensorObj K₁ (tensorObj K₂ K₃) p qr j h' := by
  have h₁₂ := mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C) K₁ K₂ K₃ c c
    p q r pq j hpq h
  have h₂₃ := mapBifunctor₂₃.ι_eq (curriedTensor C) (curriedTensor C) K₁ K₂ K₃ c c c
    p q r qr j hqr h'
  simp only [curriedTensor_map_app, curriedTensor_obj_map] at h₁₂ h₂₃
  -- Mathlib builds `HomologicalComplex.associator` from `mapBifunctorAssociatorX` and states
  -- its values on summands only for the latter.
  simp only [associator, mapBifunctorAssociator, Hom.isoOfComponents_hom_f]
  rw [← reassoc_of% h₁₂, ← h₂₃, ι_mapBifunctorAssociatorX_hom,
    curriedAssociatorNatIso_hom_app_app_app]

end HomologicalComplex

end
