/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
import SymplecticGeometry.Algebra.Homology.Embedding.IsSupported

/-!
# Chain maps out of an extended complex

Let `e : c.Embedding c'` be an embedding of complex shapes, `L` a complex of shape `c` and `K` a
complex of shape `c'`. Mathlib's `ComplexShape.Embedding.liftExtend` builds chain maps
`K ⟶ L.extend e` *into* an extension. This file builds the dual: a chain map
`φ : L ⟶ K.restriction e` gives a chain map `e.descExtend φ hφ : L.extend e ⟶ K`, whose component
in a degree `e.f i` is `φ.f i`, read through `HomologicalComplex.extendXIso` and
`HomologicalComplex.restrictionXIso` (`ComplexShape.Embedding.descExtend_f`), and which is zero in
the other degrees, where its source is zero.

The construction needs the condition `e.HasDesc φ`, dual to Mathlib's `e.HasLift`: at each degree
`j` of the upper boundary of `e` (`ComplexShape.Embedding.BoundaryLE`), the map `φ.f j` followed by
the differential of `K` out of `e.f j` vanishes. It holds for every `φ` when `e.IsTruncGE`
(`ComplexShape.Embedding.hasDesc_of_isTruncGE`), the dual of Tau Ceti's
`ComplexShape.Embedding.hasLift_of_isTruncLE`. For `embeddingUpIntLE p : n ↦ p - n` it says that
the degree `0` component of `φ` followed by the differential of `K` from degree `p` to `p + 1` is
zero (`ComplexShape.Embedding.hasDesc_embeddingUpIntLE_iff`).

A chain map out of `L.extend e` is determined by its components in the degrees `e.f i`
(`ComplexShape.Embedding.eq_descExtend_iff`), and `descExtend` is natural on both sides
(`ComplexShape.Embedding.extendMap_comp_descExtend`, `ComplexShape.Embedding.descExtend_comp`).
In a degree `e.f i` its component is isomorphic, as an arrow, to `φ.f i`
(`ComplexShape.Embedding.descExtendfArrowIso`), so it is an isomorphism, a monomorphism or an
epimorphism exactly when `φ.f i` is.

The construction and its lemmas follow, with the arrows reversed, Mathlib's
`ComplexShape.Embedding.liftExtend` and its lemmas in
`Mathlib.Algebra.Homology.Embedding.HomEquiv`: `liftExtend.f`, `liftExtend.f_eq`,
`liftExtend.comm`, `liftExtend_f`, `liftExtendfArrowIso` and `isIso_liftExtend_f_iff`.

Joël Riou's draft Mathlib pull request leanprover-community/mathlib4#25848 (branch
`jriou_localization`, commit `e312a501311bc3d21692fce35e61327a3056edef`, in its version of
`Mathlib/Algebra/Homology/Embedding/HomEquiv.lean`) already contains this dual, under the same
names: `HasDesc`, `descExtend.f`, `descExtend.f_eq`, `descExtend.comm`, `descExtend`,
`descExtend_f`, `descExtendfArrowIso`, `isIso_descExtend_f_iff`, `mono_descExtend_f_iff` and
`epi_descExtend_f_iff`. These declarations match that draft and their proofs follow it, some
lines unchanged, such as the boundary case of `descExtend.comm` and the body of
`descExtendfArrowIso`.
-/

public section

open CategoryTheory Category Limits HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  {C : Type*} [Category* C] [HasZeroMorphisms C]
  {K K' : HomologicalComplex C c'} {L L' : HomologicalComplex C c}

section

variable [e.IsRelIff]

/-- The condition on a chain map `φ : L ⟶ K.restriction e` under which it extends to a chain map
`L.extend e ⟶ K` (`ComplexShape.Embedding.descExtend`): at each degree `j` of the upper boundary
of `e`, the map `φ.f j` followed by any differential of `K` out of `e.f j` is zero. -/
def HasDesc (φ : L ⟶ K.restriction e) : Prop :=
  ∀ (j : ι) (_ : e.BoundaryLE j) (k' : ι') (_ : c'.Rel (e.f j) k'), φ.f j ≫ K.d _ k' = 0

/-- `e.HasDesc φ` holds exactly when, at each degree `j` of the upper boundary of `e`, `φ.f j`
followed by each differential of `K` out of `e.f j` is zero. -/
lemma hasDesc_iff (φ : L ⟶ K.restriction e) :
    e.HasDesc φ ↔ ∀ j, e.BoundaryLE j → ∀ k', c'.Rel (e.f j) k' → φ.f j ≫ K.d _ k' = 0 :=
  Iff.rfl

end

/-- Along an embedding satisfying `IsTruncGE`, every chain map `L ⟶ K.restriction e` satisfies
`e.HasDesc`: the embedding has no upper boundary. -/
lemma hasDesc_of_isTruncGE [e.IsTruncGE] (φ : L ⟶ K.restriction e) : e.HasDesc φ :=
  (e.hasDesc_iff φ).2 fun _ hj ↦ hj.false_of_isTruncGE.elim

variable [e.IsRelIff]

variable {e} in
/-- `HasDesc` is stable under postcomposition with the restriction of a chain map `K ⟶ K'`. -/
lemma HasDesc.comp {φ : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (β : K ⟶ K') :
    e.HasDesc (φ ≫ restrictionMap β e) := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp only [HomologicalComplex.comp_f, restrictionMap_f, assoc, β.comm]
  rw [reassoc_of% ((e.hasDesc_iff φ).1 hφ j hj k' hjk'), zero_comp]

variable {e} in
/-- `HasDesc` is stable under precomposition with a chain map `L' ⟶ L`. -/
lemma HasDesc.precomp {φ : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (α : L' ⟶ L) :
    e.HasDesc (α ≫ φ) := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp only [HomologicalComplex.comp_f, assoc, (e.hasDesc_iff φ).1 hφ j hj k' hjk', comp_zero]

/-- For the embedding `embeddingUpIntLE p : n ↦ p - n`, the condition `HasDesc` says that the
degree `0` component of `φ`, followed by the differential of `K` from degree
`(embeddingUpIntLE p).f 0 = p` to degree `p + 1`, is zero. -/
lemma hasDesc_embeddingUpIntLE_iff (p : ℤ) {K : CochainComplex C ℤ} {L : ChainComplex C ℕ}
    (φ : L ⟶ K.restriction (embeddingUpIntLE p)) :
    (embeddingUpIntLE p).HasDesc φ ↔ φ.f 0 ≫ K.d _ (p + 1) = 0 := by
  rw [hasDesc_iff]
  constructor
  · intro h
    exact h 0 ((boundaryLE_embeddingUpIntLE_iff p 0).2 rfl) _ (by simp)
  · intro h j hj k' hjk'
    obtain rfl := (boundaryLE_embeddingUpIntLE_iff p j).1 hj
    obtain rfl : k' = p + 1 := by simp at hjk'; lia
    exact h

variable [HasZeroObject C]

namespace descExtend

variable {e} (φ : L ⟶ K.restriction e)

open scoped Classical in
/-- Auxiliary definition for `ComplexShape.Embedding.descExtend`. -/
noncomputable def f (i' : ι') : (L.extend e).X i' ⟶ K.X i' :=
  if hi' : ∃ i, e.f i = i' then
    (L.extendXIso e hi'.choose_spec).hom ≫ φ.f hi'.choose ≫
      (K.restrictionXIso e hi'.choose_spec).hom
  else 0

lemma f_eq {i' : ι'} {i : ι} (hi : e.f i = i') :
    f φ i' = (L.extendXIso e hi).hom ≫ φ.f i ≫ (K.restrictionXIso e hi).hom := by
  have hi' : ∃ k, e.f k = i' := ⟨i, hi⟩
  have : hi'.choose = i := e.injective_f (by rw [hi'.choose_spec, hi])
  grind [f]

@[reassoc (attr := simp)]
lemma comm (hφ : e.HasDesc φ) (i' j' : ι') :
    f φ i' ≫ K.d i' j' = (L.extend e).d i' j' ≫ f φ j' := by
  by_cases hij' : c'.Rel i' j'
  · by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      rw [f_eq φ hi]
      by_cases hj' : ∃ j, e.f j = j'
      · obtain ⟨j, hj⟩ := hj'
        rw [f_eq φ hj, L.extend_d_eq e hi hj]
        subst hi hj
        simpa [restrictionXIso] using φ.comm i j
      · have : f φ j' = 0 := by
          apply (L.isZero_extend_X e j' (by simpa using hj')).eq_of_src
        rw [this, comp_zero]
        subst hi
        dsimp [restrictionXIso]
        rw [comp_id, assoc,
          (e.hasDesc_iff φ).1 hφ i (e.boundaryLE hij' (by simpa using hj')) j' hij', comp_zero]
    · apply (L.isZero_extend_X e i' (by simpa using hi')).eq_of_src
  · simp [HomologicalComplex.shape _ _ _ hij']

end descExtend

variable (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ)

/-- The chain map `L.extend e ⟶ K` given by a chain map `φ : L ⟶ K.restriction e` that satisfies
`e.HasDesc φ`: in a degree `e.f i` it is `φ.f i`, and in the other degrees its source is zero. -/
noncomputable def descExtend : L.extend e ⟶ K where
  f i' := descExtend.f φ i'
  comm' _ _ _ := descExtend.comm φ hφ _ _

variable {i' : ι'} {i : ι}

lemma descExtend_f (hi : e.f i = i') :
    (e.descExtend φ hφ).f i' = (L.extendXIso e hi).hom ≫ φ.f i ≫
      (K.restrictionXIso e hi).hom :=
  descExtend.f_eq φ hi

/-- Given `φ : L ⟶ K.restriction e` with `hφ : e.HasDesc φ`, this is the isomorphism in the
category of arrows between `(e.descExtend φ hφ).f i'` and `φ.f i` when `e.f i = i'`. -/
noncomputable def descExtendfArrowIso (hi : e.f i = i') :
    Arrow.mk ((e.descExtend φ hφ).f i') ≅ Arrow.mk (φ.f i) :=
  Arrow.isoMk (L.extendXIso e hi) (K.restrictionXIso e hi).symm
    (by simp [e.descExtend_f φ hφ hi])

lemma isIso_descExtend_f_iff (hi : e.f i = i') :
    IsIso ((e.descExtend φ hφ).f i') ↔ IsIso (φ.f i) :=
  (MorphismProperty.isomorphisms C).arrow_mk_iso_iff (e.descExtendfArrowIso φ hφ hi)

lemma mono_descExtend_f_iff (hi : e.f i = i') :
    Mono ((e.descExtend φ hφ).f i') ↔ Mono (φ.f i) :=
  (MorphismProperty.monomorphisms C).arrow_mk_iso_iff (e.descExtendfArrowIso φ hφ hi)

lemma epi_descExtend_f_iff (hi : e.f i = i') :
    Epi ((e.descExtend φ hφ).f i') ↔ Epi (φ.f i) :=
  (MorphismProperty.epimorphisms C).arrow_mk_iso_iff (e.descExtendfArrowIso φ hφ hi)

/-- A chain map `L.extend e ⟶ K` is `e.descExtend φ hφ` exactly when, in each degree `e.f i`, it
is `φ.f i` read through `HomologicalComplex.extendXIso`. -/
lemma eq_descExtend_iff (ψ : L.extend e ⟶ K) :
    ψ = e.descExtend φ hφ ↔ ∀ i, (L.extendXIso e rfl).inv ≫ ψ.f (e.f i) = φ.f i := by
  constructor
  · rintro rfl i
    simp [e.descExtend_f φ hφ rfl, restrictionXIso]
  · intro h
    refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
    rw [e.descExtend_f φ hφ rfl, ← h i]
    simp [restrictionXIso]

/-- Precomposing `descExtend` with the extension of a chain map `α : L' ⟶ L` is `descExtend` of
`α ≫ φ`. -/
@[reassoc]
lemma extendMap_comp_descExtend (α : L' ⟶ L) :
    extendMap α e ≫ e.descExtend φ hφ = e.descExtend (α ≫ φ) (hφ.precomp α) := by
  refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
  simp [extendMap_f α e rfl, e.descExtend_f _ _ rfl]

/-- Postcomposing `descExtend` with a chain map `β : K ⟶ K'` is `descExtend` of
`φ ≫ restrictionMap β e`. -/
@[reassoc]
lemma descExtend_comp (β : K ⟶ K') :
    e.descExtend φ hφ ≫ β = e.descExtend (φ ≫ restrictionMap β e) (hφ.comp β) := by
  refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
  simp [e.descExtend_f _ _ rfl, restrictionXIso]

end ComplexShape.Embedding
