/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import TauCeti.Algebra.Homology.Embedding.Add

/-!
# Restricting an extended complex along another embedding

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

open CategoryTheory Category Limits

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

lemma extendRestrictionIso_hom_f (i : ι) :
    (extendRestrictionIso he K).hom.f i =
      ((K.extend e').restrictionXIso e'' rfl).hom ≫ (K.extendXIso e' (he i)).hom ≫
        (K.restrictionXIso e rfl).inv :=
  (rfl)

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
