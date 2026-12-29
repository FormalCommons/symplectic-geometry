/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
import TauCeti.Algebra.Homology.Monoidal.Summand

/-!
# The associator of homological complexes on summands

For homological complexes `K₁`, `K₂`, `K₃` whose tensor products and associator
(`HomologicalComplex.associator`) exist, this file computes the associator on the summand
`K₁_p ⊗ K₂_q ⊗ K₃_r` of `(K₁ ⊗ K₂) ⊗ K₃` in degree `j`: it is the associator
`(K₁_p ⊗ K₂_q) ⊗ K₃_r ≅ K₁_p ⊗ (K₂_q ⊗ K₃_r)` of `C`, followed by the inclusion of that summand
into `K₁ ⊗ (K₂ ⊗ K₃)`.

## Main results

* `HomologicalComplex.ιTensorObj_ιTensorObj_associator_hom_f`: the associator on summands.
* `HomologicalComplex.tensor_tensor_X_hom_ext_of_ιTensorObj`: morphisms out of the object of
  degree `j` of `(X ⊗ Y) ⊗ Z` are equal once they agree on every summand
  `(X.X p ⊗ Y.X q) ⊗ Z.X r`. Tau Ceti's `HomologicalComplex.tensor_tensor_X_hom_ext` is the
  elementwise form of this lemma for complexes of modules.
* `HomologicalComplex.tensor_tensor_hom_ext`: morphisms out of `(X ⊗ Y) ⊗ Z` in Mathlib's
  monoidal category of complexes are equal once they agree on every summand
  `(X.X p ⊗ Y.X q) ⊗ Z.X r`.
* `HomologicalComplex.eq_associator_hom_comp`: an equation `f = (α_ X Y Z).hom ≫ g` of
  morphisms out of `(X ⊗ Y) ⊗ Z` holds once it holds on every summand, where the associator of
  complexes is the associator of the three objects of `C` (Tau Ceti's
  `HomologicalComplex.ι_ι_associator_hom`). This reduces an associativity statement for
  morphisms out of a triple tensor product of complexes to an identity on homogeneous summands.

The first result, with its proof, is that of Tau Ceti's `HomologicalComplex.ι_ι_associator_hom`,
which assumes that the tensor products of all graded objects exist and preserve the
coproducts. Here only the instances that the associator of `K₁`, `K₂`, `K₃` needs are assumed.
The proof goes through Mathlib's `HomologicalComplex.ι_mapBifunctorAssociatorX_hom`.

The last three results are stated for Mathlib's monoidal category of complexes, under the instances
of Tau Ceti's `TauCeti/Algebra/Homology/Monoidal/Summand.lean`, from which they take the
summand inclusions `HomologicalComplex.mapBifunctor₁₂.ι_eq_whiskerRight`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

section HasTensor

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

end HasTensor

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

-- Mathlib's monoidal structure assumes that tensoring preserves the empty colimit; here this
-- follows from the zero object and the additivity of the tensor product, as in Tau Ceti's
-- `TauCeti/Algebra/Homology/Monoidal/Summand.lean`.
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ X₁ X₂ : GradedObject I C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- Two morphisms out of the object of degree `j` of `(X ⊗ Y) ⊗ Z` are equal once they agree
on every summand `(X.X p ⊗ Y.X q) ⊗ Z.X r` with `p + q + r = j`, included through
`HomologicalComplex.ιTensorObj` twice. -/
theorem tensor_tensor_X_hom_ext_of_ιTensorObj {X Y Z : HomologicalComplex C c} {j : I} {A : C}
    {f g : ((X ⊗ Y) ⊗ Z).X j ⟶ A}
    (h : ∀ p q r (h : p + q + r = j),
      (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ f =
        (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ g) :
    f = g := by
  refine mapBifunctor₁₂.hom_ext fun p q r hj => ?_
  have hj' : p + q + r = j := hj
  rw [mapBifunctor₁₂.ι_eq_whiskerRight X Y Z p q r (p + q) j rfl hj', Category.assoc,
    Category.assoc]
  exact h p q r hj'

/-- Two morphisms of homological complexes out of `(X ⊗ Y) ⊗ Z` are equal once they agree on
every summand `(X.X p ⊗ Y.X q) ⊗ Z.X r`, included through `HomologicalComplex.ιTensorObj` twice. -/
theorem tensor_tensor_hom_ext {X Y Z A : HomologicalComplex C c} {f g : (X ⊗ Y) ⊗ Z ⟶ A}
    (h : ∀ p q r j (h : p + q + r = j),
      (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ f.f j =
        (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ g.f j) :
    f = g := by
  ext j : 1
  exact tensor_tensor_X_hom_ext_of_ιTensorObj (h · · · j)

/-- A morphism `f` out of `(X ⊗ Y) ⊗ Z` is the associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` followed
by a morphism `g` out of `X ⊗ (Y ⊗ Z)` once, in all degrees `p`, `q` and `r`, `f` on the summand
`(X.X p ⊗ Y.X q) ⊗ Z.X r` is the associator of the three objects followed by `g` on the summand
`X.X p ⊗ (Y.X q ⊗ Z.X r)`. This reduces an associativity statement for morphisms out of a triple
tensor product of complexes to an identity on homogeneous summands. -/
theorem eq_associator_hom_comp {X Y Z A : HomologicalComplex C c} {f : (X ⊗ Y) ⊗ Z ⟶ A}
    {g : X ⊗ (Y ⊗ Z) ⟶ A}
    (h : ∀ p q r j (h : p + q + r = j),
      (ιTensorObj X Y p q (p + q) rfl ▷ Z.X r) ≫ ιTensorObj (X ⊗ Y) Z (p + q) r j h ≫ f.f j =
        (α_ (X.X p) (Y.X q) (Z.X r)).hom ≫ (X.X p ◁ ιTensorObj Y Z q r (q + r) rfl) ≫
          ιTensorObj X (Y ⊗ Z) p (q + r) j ((add_assoc p q r).symm.trans h) ≫ g.f j) :
    f = (α_ X Y Z).hom ≫ g :=
  tensor_tensor_hom_ext fun p q r j hj => by
    rw [h p q r j hj, comp_f, ι_ι_associator_hom_assoc X Y Z p q r (p + q) (q + r) j rfl rfl hj
      ((add_assoc p q r).symm.trans hj)]

end Monoidal

end HomologicalComplex

end
