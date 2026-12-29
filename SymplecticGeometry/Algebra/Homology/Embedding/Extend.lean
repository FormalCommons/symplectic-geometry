/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import TauCeti.Algebra.Homology.Embedding.Add
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Extension of chain maps along an embedding of complex shapes

Extending a chain map along an embedding of complex shapes `e` keeps it a monomorphism in each
degree (`HomologicalComplex.mono_extendMap_f`): in a degree `e.f i` the extended map is the map in
degree `i`, up to isomorphisms, and in the other degrees its source is zero. The proof is the
degreewise step of Tau Ceti's `HomologicalComplex.mono_extendMap_of_mono_f`, which concludes that
the extended map is a monomorphism of complexes.

Extension by zero also preserves the limits of every shape that the category has
(`ComplexShape.Embedding.extendFunctor`): in a degree `e.f i` it is evaluation in degree `i`,
and in the other degrees it is zero. The proof is that of Tau Ceti's instance for colimits, in
`TauCeti.Algebra.Homology.Embedding.MapExtend`.

For a functor `F` of two variables to complexes, the functor `Functor.uncurry.obj F` followed by
the extension along `e` sends a map `𝟙 M ×ₘ g` to the extension of `(F.obj M).map g`
(`ComplexShape.Embedding.uncurry_comp_extendFunctor_map_id_prod`).

The components of Mathlib's `ComplexShape.Embedding.extendFunctorCompEvalIso` and of its inverse
are the isomorphisms `HomologicalComplex.extendXIso` and their inverses
(`ComplexShape.Embedding.extendFunctorCompEvalIso_hom_app`,
`ComplexShape.Embedding.extendFunctorCompEvalIso_inv_app`).

## Restricting an extended complex

Let `e : c.Embedding c'`, `e' : c'.Embedding c''` and `e'' : c.Embedding c''` be embeddings of
complex shapes with `e'.f ∘ e.f = e''.f`. For a complex `K` of shape `c'`, extending `K` along `e'`
and then restricting along `e''` gives the restriction of `K` along `e`: both have the term
`K.X (e.f i)` in degree `i` and the differentials of `K`
(`HomologicalComplex.extendRestrictionIso`). The isomorphism is natural in `K`
(`HomologicalComplex.restrictionMap_extendMap_comp_extendRestrictionIso_hom`,
`HomologicalComplex.restrictionMap_comp_extendRestrictionIso_inv`).

For instance, a chain complex `K` indexed by `ℕ`, read in the cochain degrees `b + p - •`
(extended along `ComplexShape.embeddingUpIntLE (b + p)`) and then restricted along
`ComplexShape.embeddingUpIntLE p`, is `K` restricted along `ComplexShape.embeddingDownAdd b`, the
chain complex `n ↦ K.X (n + b)`, since `(b + p) - (n + b) = p - n`
(`ComplexShape.embeddingUpIntLE_f_embeddingDownAdd_f`).

This is the counterpart, for one extension and one restriction, of Tau Ceti's
`HomologicalComplex.extendExtendIso` for two extensions.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {K L : HomologicalComplex C c} (φ : K ⟶ L)

/-- Extension along an embedding of complex shapes keeps chain maps monomorphisms in each
degree. -/
lemma mono_extendMap_f [∀ i, Mono (φ.f i)] (i' : ι') : Mono ((extendMap φ e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [extendMap_f φ e hi]
    infer_instance
  · simp only [not_exists] at hi'
    exact ⟨fun g h _ ↦ (K.isZero_extend_X e i' hi').eq_of_tgt g h⟩

end HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {J : Type*} [Category* J] [HasLimitsOfShape J C]

variable (C) in
/-- Extension by zero along an embedding of complex shapes preserves limits: in a degree `e.f i`
it is evaluation in degree `i`, and in the other degrees it is zero. -/
instance : PreservesLimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesLimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' fun i h ↦ hi' ⟨i, h⟩) _

/-- With the identity in the first variable, `Functor.uncurry.obj F` followed by the extension
along `e` sends a map `g` in the second variable to the extension of `(F.obj M).map g`. -/
lemma uncurry_comp_extendFunctor_map_id_prod {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (F : D₁ ⥤ D₂ ⥤ HomologicalComplex C c) (M : D₁) {X Y : D₂} (g : X ⟶ Y) :
    (Functor.uncurry.obj F ⋙ e.extendFunctor C).map (𝟙 M ×ₘ g) =
      HomologicalComplex.extendMap ((F.obj M).map g) e := by
  simp only [Functor.comp_map, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, extendFunctor_map]

/-- The component at a complex `K` of `ComplexShape.Embedding.extendFunctorCompEvalIso` is the
isomorphism `HomologicalComplex.extendXIso` of `K`. -/
@[simp]
lemma extendFunctorCompEvalIso_hom_app {i : ι} {i' : ι'} (h : e.f i = i')
    (K : HomologicalComplex C c) :
    (e.extendFunctorCompEvalIso C h).hom.app K = (K.extendXIso e h).hom :=
  (rfl)

/-- The component at a complex `K` of the inverse of
`ComplexShape.Embedding.extendFunctorCompEvalIso` is the inverse of
`HomologicalComplex.extendXIso` of `K`. -/
@[simp]
lemma extendFunctorCompEvalIso_inv_app {i : ι} {i' : ι'} (h : e.f i = i')
    (K : HomologicalComplex C c) :
    (e.extendFunctorCompEvalIso C h).inv.app K = (K.extendXIso e h).inv :=
  (rfl)

end ComplexShape.Embedding

namespace ComplexShape

/-- Placing a chain complex `b` degrees higher (`n ↦ n + b`) and then in the cochain degrees
`b + p - •` is placing it in the cochain degrees `p - •`. -/
lemma embeddingUpIntLE_f_embeddingDownAdd_f (b : ℕ) (p : ℤ) (n : ℕ) :
    (embeddingUpIntLE (b + p)).f ((embeddingDownAdd b).f n) = (embeddingUpIntLE p).f n := by
  simp only [embeddingUpIntLE_f, embeddingDownAdd_f]
  lia

end ComplexShape

namespace HomologicalComplex

variable {ι ι' ι'' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} {c'' : ComplexShape ι''}
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {e : c.Embedding c'} {e' : c'.Embedding c''} {e'' : c.Embedding c''} [e.IsRelIff]
  [e''.IsRelIff] (he : ∀ i, e'.f (e.f i) = e''.f i) (K : HomologicalComplex C c')

/-- **Restricting an extended complex.** If `e'.f ∘ e.f = e''.f`, extending a complex `K` along `e'`
and then restricting along `e''` gives the restriction of `K` along `e`. In degree `i` the
isomorphism is the identification of both terms with `K.X (e.f i)`. -/
noncomputable def extendRestrictionIso : (K.extend e').restriction e'' ≅ K.restriction e :=
  Hom.isoOfComponents
    (fun i ↦ (K.extend e').restrictionXIso e'' rfl ≪≫ K.extendXIso e' (he i) ≪≫
      (K.restrictionXIso e rfl).symm)
    fun i j _ ↦ by
      simp [restrictionXIso, extend_d_eq K e' (he i) (he j)]

/-- The component in degree `i` of `HomologicalComplex.extendRestrictionIso`. -/
@[simp]
lemma extendRestrictionIso_hom_f (i : ι) :
    (extendRestrictionIso he K).hom.f i =
      ((K.extend e').restrictionXIso e'' rfl).hom ≫ (K.extendXIso e' (he i)).hom ≫
        (K.restrictionXIso e rfl).inv :=
  (rfl)

/-- The component in degree `i` of the inverse of `HomologicalComplex.extendRestrictionIso`. -/
@[simp]
lemma extendRestrictionIso_inv_f (i : ι) :
    (extendRestrictionIso he K).inv.f i =
      (K.restrictionXIso e rfl).hom ≫ (K.extendXIso e' (he i)).inv ≫
        ((K.extend e').restrictionXIso e'' rfl).inv := by
  simp [extendRestrictionIso]

/-- `HomologicalComplex.extendRestrictionIso` is natural in the complex. -/
@[reassoc]
lemma restrictionMap_extendMap_comp_extendRestrictionIso_hom {L : HomologicalComplex C c'}
    (φ : K ⟶ L) :
    restrictionMap (extendMap φ e') e'' ≫ (extendRestrictionIso he L).hom =
      (extendRestrictionIso he K).hom ≫ restrictionMap φ e := by
  ext i
  simp [extendRestrictionIso_hom_f, restrictionXIso, extendMap_f φ e' (he i)]

/-- `HomologicalComplex.extendRestrictionIso` is natural in the complex, stated with its inverse. -/
@[reassoc]
lemma restrictionMap_comp_extendRestrictionIso_inv {L : HomologicalComplex C c'} (φ : K ⟶ L) :
    restrictionMap φ e ≫ (extendRestrictionIso he L).inv =
      (extendRestrictionIso he K).inv ≫ restrictionMap (extendMap φ e') e'' := by
  rw [Iso.comp_inv_eq, Category.assoc, restrictionMap_extendMap_comp_extendRestrictionIso_hom,
    Iso.inv_hom_id_assoc]

end HomologicalComplex

end
