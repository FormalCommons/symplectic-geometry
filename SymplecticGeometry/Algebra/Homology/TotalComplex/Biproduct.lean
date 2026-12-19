/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Total complexes of double complexes with biproduct columns

Morphisms out of a degree of the total complex of a double complex are determined by their
restrictions to its pieces `K.ιTotal c₁₂ i j n h` (Mathlib's
`HomologicalComplex₂.total.hom_ext`). When each column `K.X i` is, up to an isomorphism, a finite
biproduct `⨁ F i` of complexes, each such piece is in turn the biproduct of the degrees
`(F i s).X j`. This file states the resulting extensionality principle:

* `HomologicalComplex.biproduct_hom_ext_f`: morphisms out of the degree `j` of a finite
  biproduct of complexes agree when they agree on each `(biproduct.ι F s).f j`;
* `HomologicalComplex₂.total.hom_ext_of_iso_biproduct`: morphisms out of `(K.total c₁₂).X n`
  agree when they agree on each `(biproduct.ι (F i) s).f j ≫ (e i).inv.f j ≫ K.ιTotal c₁₂ i j n h`,
  where `e i : K.X i ≅ ⨁ F i`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}

/-- Morphisms out of the degree `j` of a finite biproduct of complexes agree when they agree on
the degree `j` of each summand. -/
theorem biproduct_hom_ext_f {σ : Type*} [Finite σ] {F : σ → HomologicalComplex C c}
    [HasBiproduct F] {j : ι} {A : C} {f g : (⨁ F).X j ⟶ A}
    (h : ∀ s, (biproduct.ι F s).f j ≫ f = (biproduct.ι F s).f j ≫ g) : f = g := by
  have := Fintype.ofFinite σ
  have hid : 𝟙 ((⨁ F).X j) = ∑ s, (biproduct.π F s).f j ≫ (biproduct.ι F s).f j := by
    have := congrArg (fun φ ↦ (eval C c j).map φ) (biproduct.total (f := F)).symm
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_sum] at this
    simpa only [eval_map, eval_obj, comp_f] using this
  rw [← Category.id_comp f, ← Category.id_comp g, hid]
  simp only [Preadditive.sum_comp, Category.assoc, h]

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂)
  (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] [K.HasTotal c₁₂] [DecidableEq I₁₂]

/-- If each column `K.X i` of a double complex is identified by `e i` with a finite biproduct
`⨁ F i` of complexes, then morphisms out of the degree `n` of the total complex agree when they
agree on the degree `j` of each summand `F i s`, for all `i` and `j` with
`c₁.π c₂ c₁₂ (i, j) = n`. -/
theorem total.hom_ext_of_iso_biproduct {σ : I₁ → Type*} [∀ i, Finite (σ i)]
    {F : ∀ i, σ i → HomologicalComplex C c₂} [∀ i, HasBiproduct (F i)] (e : ∀ i, K.X i ≅ ⨁ F i)
    {n : I₁₂} {A : C} {f g : (K.total c₁₂).X n ⟶ A}
    (h : ∀ (i : I₁) (j : I₂) (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) (s : σ i),
      (biproduct.ι (F i) s).f j ≫ (e i).inv.f j ≫ K.ιTotal c₁₂ i j n hij ≫ f =
        (biproduct.ι (F i) s).f j ≫ (e i).inv.f j ≫ K.ιTotal c₁₂ i j n hij ≫ g) :
    f = g := by
  refine total.hom_ext _ fun i j hij ↦ ?_
  rw [← cancel_epi ((e i).inv.f j)]
  exact HomologicalComplex.biproduct_hom_ext_f fun s ↦ h i j hij s

end HomologicalComplex₂

end
