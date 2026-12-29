/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.TotalComplex
import TauCeti.CategoryTheory.Preadditive.IdentityDecomposition

/-!
# Total complexes of double complexes with biproduct columns

For a double complex `K`, a morphism out of `(K.total c₁₂).X n` is determined by its
restrictions to the pieces `K.ιTotal c₁₂ i j n h` (Mathlib's
`HomologicalComplex₂.total.hom_ext`). When each column `K.X i` is, up to an isomorphism, a finite
biproduct `⨁ F i` of complexes, each such piece is in turn the biproduct of the degrees
`(F i s).X j`. This file states the resulting extensionality principle,
`HomologicalComplex₂.total.hom_ext_of_iso_biproduct`: morphisms out of `(K.total c₁₂).X n` agree
when they agree on each `(biproduct.ι (F i) s).f j ≫ (e i).inv.f j ≫ K.ιTotal c₁₂ i j n h`, where
`e i : K.X i ≅ ⨁ F i`. The proof combines `HomologicalComplex₂.total.hom_ext` with
Tau Ceti's `CategoryTheory.Functor.hom_ext_of_sum_comp_eq_id`, applied to the evaluation functor in
degree `j` and to the decomposition `biproduct.total` of the identity of `⨁ F i`.

The matching constructor is `HomologicalComplex₂.totalDescOfIsoBiproduct`: morphisms
`(F i s).X j ⟶ A`, one for each summand in each degree `j` with `c₁.π c₂ c₁₂ (i, j) = n`, give a
morphism `(K.total c₁₂).X n ⟶ A` (Mathlib's `HomologicalComplex₂.totalDesc`, composed in each column
with the components of the biproduct), whose restriction to each summand is the given one
(`HomologicalComplex₂.ι_totalDescOfIsoBiproduct`).
-/

public section

open CategoryTheory Limits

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
  have := Fintype.ofFinite (σ i)
  refine (HomologicalComplex.eval C c₂ j).hom_ext_of_sum_comp_eq_id biproduct.total fun s ↦ ?_
  rw [HomologicalComplex.eval_map]
  exact h i j hij s

/-- If each column `K.X i` of a double complex is identified by `e i` with a finite biproduct
`⨁ F i` of complexes, a morphism out of the degree `n` of the total complex is given by morphisms
`φ i j hij s : (F i s).X j ⟶ A` out of the degree `j` of each summand `F i s`, for all `i` and `j`
with `c₁.π c₂ c₁₂ (i, j) = n`. Its restriction to each summand is `φ`
(`HomologicalComplex₂.ι_totalDescOfIsoBiproduct`). -/
noncomputable def totalDescOfIsoBiproduct {σ : I₁ → Type*} [∀ i, Finite (σ i)]
    {F : ∀ i, σ i → HomologicalComplex C c₂} [∀ i, HasBiproduct (F i)] (e : ∀ i, K.X i ≅ ⨁ F i)
    {n : I₁₂} {A : C}
    (φ : ∀ (i : I₁) (j : I₂) (_ : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) (s : σ i),
      (F i s).X j ⟶ A) :
    (K.total c₁₂).X n ⟶ A :=
  K.totalDesc fun i j hij ↦
    have := Fintype.ofFinite (σ i)
    (e i).hom.f j ≫ ∑ s, (biproduct.π (F i) s).f j ≫ φ i j hij s

/-- The morphism `HomologicalComplex₂.totalDescOfIsoBiproduct` out of the total complex restricts
to `φ i j hij s` on the degree `j` of the summand `F i s` of the column `K.X i`. -/
@[reassoc (attr := simp)]
theorem ι_totalDescOfIsoBiproduct {σ : I₁ → Type*} [∀ i, Finite (σ i)]
    {F : ∀ i, σ i → HomologicalComplex C c₂} [∀ i, HasBiproduct (F i)] (e : ∀ i, K.X i ≅ ⨁ F i)
    {n : I₁₂} {A : C}
    (φ : ∀ (i : I₁) (j : I₂) (_ : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) (s : σ i),
      (F i s).X j ⟶ A)
    (i : I₁) (j : I₂) (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = n) (s : σ i) :
    (biproduct.ι (F i) s).f j ≫ (e i).inv.f j ≫ K.ιTotal c₁₂ i j n hij ≫
        K.totalDescOfIsoBiproduct c₁₂ e φ = φ i j hij s := by
  rw [totalDescOfIsoBiproduct, ι_totalDesc]
  dsimp only
  rw [← HomologicalComplex.comp_f_assoc (e i).inv, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      rw [← HomologicalComplex.comp_f_assoc, biproduct.ι_π_ne _ hts.symm, HomologicalComplex.zero_f,
        zero_comp]) (by simp), ← HomologicalComplex.comp_f_assoc, biproduct.ι_π_self,
    HomologicalComplex.id_f, Category.id_comp]

end HomologicalComplex₂

end
