/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
import TauCeti.Algebra.Homology.Bifunctor.Basic
import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# Descending a morphism along the tensor product of two cokernels

Let `S : 0 ⟶ L₁ ⟶ L₂ ⟶ L₃ ⟶ 0` and `S' : 0 ⟶ L₁' ⟶ L₂' ⟶ L₃' ⟶ 0` be short exact sequences of
homological complexes in an abelian monoidal category whose first maps split in each degree. A
morphism of complexes `φ : L₂ ⊗ L₂' ⟶ K` that vanishes on `L₁ ⊗ L₂'` and on `L₂ ⊗ L₁'` (that is,
after `S.f ⊗ 𝟙` and after `𝟙 ⊗ S'.f`) factors uniquely through `S.g ⊗ S'.g : L₂ ⊗ L₂' ⟶ L₃ ⊗ L₃'`
(`CategoryTheory.ShortComplex.ShortExact.descTensor`).

The proof descends `φ` in two steps, each by `CategoryTheory.ShortComplex.Exact.desc`: first along
`S.g ⊗ 𝟙 L₂'`, which is the cokernel of `S.f ⊗ 𝟙 L₂'` since tensoring `S` on the right with a
complex keeps it short exact (Tau Ceti's `HomologicalComplex.shortExact_tensorRightShortComplex`),
and then along `𝟙 L₃ ⊗ S'.g`, the cokernel of `𝟙 L₃ ⊗ S'.f` by
`HomologicalComplex.shortExact_tensorLeftShortComplex`. For the same reason `S.g ⊗ S'.g` is an
epimorphism, so the descended morphism is unique.

The construction uses Mathlib's `HomologicalComplex.tensorObj` and `HomologicalComplex.tensorHom`,
which only ask that the tensor products exist (`HomologicalComplex.HasTensor`), as in Tau Ceti's
`HomologicalComplex.tensorLeftShortComplex`; `HomologicalComplex.tensorHom` is the abbreviation
`HomologicalComplex.mapBifunctorMap`, so the defining equation and the epimorphism are
`CategoryTheory.ShortComplex.ShortExact.mapBifunctorMap_g_g_descTensor` and
`CategoryTheory.ShortComplex.ShortExact.epi_mapBifunctorMap_g`. When the complexes form Mathlib's
monoidal category `HomologicalComplex.monoidalCategory`, these are its `⊗` and `⊗ₘ`, and `S.f ⊗ 𝟙`,
`𝟙 ⊗ S'.f` are the whiskerings `S.f ▷ L₂'`, `L₂ ◁ S'.f`; there the equation and the epimorphism
for `S.g ⊗ₘ S'.g` are `CategoryTheory.ShortComplex.ShortExact.tensorHom_g_g_descTensor` and
`CategoryTheory.ShortComplex.ShortExact.epi_tensorHom_g`, which `simp` and instance arguments
match against `⊗ₘ`. Tau Ceti's `HomologicalComplex.tensorHom_comp_tensorHom` is stated for `⊗ₘ`;
for the unbundled tensor product, `HomologicalComplex.tensorHom_id_comp_id_tensorHom` and
`HomologicalComplex.id_tensorHom_comp_tensorHom_id` factor `f ⊗ g` through the two ways of
tensoring one map at a time.

This is the morphism counterpart of `Homotopy.descCokernel₂`. The two-step descent adapts the
construction of Tau Ceti's `TopCat.shufflePair`
(`TauCeti/AlgebraicTopology/Singular/Kunneth/Pair.lean`) to any two short exact sequences.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

/-- The tensor product of a morphism of complexes with an identity, followed by that of an
identity with a second morphism, is the tensor product of the two morphisms. -/
lemma tensorHom_id_comp_id_tensorHom {K₁ L₁ K₂ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [HasTensor K₁ K₂] [HasTensor L₁ K₂] [HasTensor L₁ L₂] :
    tensorHom f₁ (𝟙 K₂) ≫ tensorHom (𝟙 L₁) f₂ = tensorHom f₁ f₂ :=
  (mapBifunctorMap_comp _ _ _ _ _ _).symm.trans
    (congrArg₂ (HomologicalComplex.tensorHom · ·) (Category.comp_id f₁) (Category.id_comp f₂))

/-- The tensor product of an identity with a morphism of complexes, followed by that of a second
morphism with an identity, is the tensor product of the two morphisms. -/
lemma id_tensorHom_comp_tensorHom_id {K₁ L₁ K₂ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) [HasTensor K₁ K₂] [HasTensor K₁ L₂] [HasTensor L₁ L₂] :
    tensorHom (𝟙 K₁) f₂ ≫ tensorHom f₁ (𝟙 L₂) = tensorHom f₁ f₂ :=
  (mapBifunctorMap_comp _ _ _ _ _ _).symm.trans
    (congrArg₂ (HomologicalComplex.tensorHom · ·) (Category.id_comp f₁) (Category.comp_id f₂))

end HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  {S S' : ShortComplex (HomologicalComplex C c)}
  [HasTensor S.X₁ S'.X₂] [HasTensor S.X₂ S'.X₂] [HasTensor S.X₃ S'.X₂]
  [HasTensor S.X₃ S'.X₁] [HasTensor S.X₃ S'.X₃]
/-- The tensor product of the second maps of two short exact sequences of complexes, whose first
maps split in each degree, is an epimorphism. This is the form for the unbundled tensor product
`HomologicalComplex.tensorHom`, the abbreviation `HomologicalComplex.mapBifunctorMap`;
`CategoryTheory.ShortComplex.ShortExact.epi_tensorHom_g` is its form for `⊗ₘ`. -/
lemma epi_mapBifunctorMap_g (hS : S.ShortExact) (hS' : S'.ShortExact)
    [∀ p, IsSplitMono (S.f.f p)] [∀ q, IsSplitMono (S'.f.f q)] : Epi (tensorHom S.g S'.g) := by
  have h₁ := (shortExact_tensorRightShortComplex S'.X₂ S hS).epi_g
  have h₂ := (shortExact_tensorLeftShortComplex S.X₃ hS').epi_g
  rw [← tensorHom_id_comp_id_tensorHom]
  exact epi_comp' h₁ h₂

variable (hS : S.ShortExact) (hS' : S'.ShortExact) [∀ p, IsSplitMono (S.f.f p)]
  [∀ q, IsSplitMono (S'.f.f q)] [HasTensor S.X₁ S'.X₁] [HasTensor S.X₂ S'.X₁]
  {K : HomologicalComplex C c} (φ : tensorObj S.X₂ S'.X₂ ⟶ K)
  (h₁ : tensorHom S.f (𝟙 S'.X₂) ≫ φ = 0) (h₂ : tensorHom (𝟙 S.X₂) S'.f ≫ φ = 0)

/-- The first step of `descTensor`: `φ` descended along `S.g ⊗ 𝟙`. -/
private def descTensorFst : tensorObj S.X₃ S'.X₂ ⟶ K :=
  have h := shortExact_tensorRightShortComplex S'.X₂ S hS
  have := h.epi_g
  h.exact.desc φ h₁

omit [∀ q, IsSplitMono (S'.f.f q)] [HasTensor S.X₃ S'.X₁] [HasTensor S.X₃ S'.X₃]
  [HasTensor S.X₁ S'.X₁] [HasTensor S.X₂ S'.X₁] in
private lemma tensorHom_g_id_descTensorFst :
    tensorHom S.g (𝟙 S'.X₂) ≫ descTensorFst hS φ h₁ = φ :=
  have h := shortExact_tensorRightShortComplex S'.X₂ S hS
  have := h.epi_g
  h.exact.g_desc φ h₁

omit [∀ q, IsSplitMono (S'.f.f q)] [HasTensor S.X₃ S'.X₃] in
include h₂ in
private lemma tensorHom_id_f_descTensorFst :
    tensorHom (𝟙 S.X₃) S'.f ≫ descTensorFst hS φ h₁ = 0 := by
  have := (shortExact_tensorRightShortComplex S'.X₁ S hS).epi_g
  refine (cancel_epi (tensorHom S.g (𝟙 S'.X₁))).1 ?_
  rw [← Category.assoc, tensorHom_id_comp_id_tensorHom, ← id_tensorHom_comp_tensorHom_id,
    Category.assoc, tensorHom_g_id_descTensorFst, h₂, comp_zero]

/-- A morphism `φ : L₂ ⊗ L₂' ⟶ K` that vanishes on `L₁ ⊗ L₂'` and on `L₂ ⊗ L₁'` descends along
`S.g ⊗ S'.g` to a morphism `L₃ ⊗ L₃' ⟶ K`, for short exact sequences of complexes
`S : L₁ ⟶ L₂ ⟶ L₃` and `S' : L₁' ⟶ L₂' ⟶ L₃'` whose first maps split in each degree. -/
def descTensor : tensorObj S.X₃ S'.X₃ ⟶ K :=
  have h := shortExact_tensorLeftShortComplex S.X₃ hS'
  have := h.epi_g
  h.exact.desc _ (tensorHom_id_f_descTensorFst hS φ h₁ h₂)

/-- `ShortComplex.ShortExact.descTensor` is the descent of `φ`: its composite with `S.g ⊗ S'.g`
is `φ`. This is the form for the unbundled tensor product `HomologicalComplex.tensorHom`;
`CategoryTheory.ShortComplex.ShortExact.tensorHom_g_g_descTensor` is its form for `⊗ₘ`. -/
@[reassoc (attr := simp)]
lemma mapBifunctorMap_g_g_descTensor :
    tensorHom S.g S'.g ≫ descTensor hS hS' φ h₁ h₂ = φ := by
  have h := shortExact_tensorLeftShortComplex S.X₃ hS'
  have := h.epi_g
  rw [← tensorHom_id_comp_id_tensorHom, Category.assoc, descTensor, h.exact.g_desc,
    tensorHom_g_id_descTensorFst]

end CategoryTheory.ShortComplex.ShortExact

/-! ### In the monoidal category of complexes -/

namespace CategoryTheory.ShortComplex.ShortExact

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]
  [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {S S' : ShortComplex (HomologicalComplex C c)}

/-- The tensor product `S.g ⊗ₘ S'.g` of the second maps of two short exact sequences of
complexes, whose first maps split in each degree, is an epimorphism. -/
lemma epi_tensorHom_g (hS : S.ShortExact) (hS' : S'.ShortExact) [∀ p, IsSplitMono (S.f.f p)]
    [∀ q, IsSplitMono (S'.f.f q)] : Epi (S.g ⊗ₘ S'.g) := by
  rw [tensorHom_eq_mapBifunctorMap]
  exact epi_mapBifunctorMap_g hS hS'

variable (hS : S.ShortExact) (hS' : S'.ShortExact) [∀ p, IsSplitMono (S.f.f p)]
  [∀ q, IsSplitMono (S'.f.f q)] {K : HomologicalComplex C c} (φ : S.X₂ ⊗ S'.X₂ ⟶ K)
  (h₁ : S.f ▷ S'.X₂ ≫ φ = 0) (h₂ : S.X₂ ◁ S'.f ≫ φ = 0)

/-- `ShortComplex.ShortExact.descTensor` is the descent of `φ` along `S.g ⊗ₘ S'.g`, for the
tensor product of the monoidal category of complexes. -/
@[reassoc (attr := simp)]
lemma tensorHom_g_g_descTensor : (S.g ⊗ₘ S'.g) ≫ descTensor hS hS' φ h₁ h₂ = φ := by
  rw [tensorHom_eq_mapBifunctorMap]
  exact mapBifunctorMap_g_g_descTensor hS hS' φ h₁ h₂

end CategoryTheory.ShortComplex.ShortExact

end
