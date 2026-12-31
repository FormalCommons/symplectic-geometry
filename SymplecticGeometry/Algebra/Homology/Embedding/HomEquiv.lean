/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
import TauCeti.Algebra.Homology.Embedding.Extend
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
zero (`ComplexShape.Embedding.hasDesc_embeddingUpIntLE_iff`). The condition is stable under
composition on either side (`ComplexShape.Embedding.HasDesc.comp`,
`ComplexShape.Embedding.HasDesc.precomp`) and, over a preadditive category, under sums, negation,
differences and integer multiples (`ComplexShape.Embedding.HasDesc.add`, `HasDesc.neg`,
`HasDesc.sub`, `HasDesc.zsmul`).

A chain map out of `L.extend e` is determined by its components in the degrees `e.f i`
(`ComplexShape.Embedding.eq_descExtend_iff`), and `descExtend` is natural on both sides
(`ComplexShape.Embedding.extendMap_comp_descExtend`, `ComplexShape.Embedding.descExtend_comp`),
and over a preadditive category it is additive in `φ` (`ComplexShape.Embedding.descExtend_add`,
`ComplexShape.Embedding.descExtend_zsmul`).
Conversely, a chain map `ψ : L.extend e ⟶ K` restricts to a chain map
`e.homRestrict' ψ : L ⟶ K.restriction e`, whose component in degree `i` is that of `ψ` in degree
`e.f i` (`ComplexShape.Embedding.homRestrict'_f`). It always satisfies `e.HasDesc`, since at an
upper boundary degree the differential of `L.extend e` lands in a zero object
(`ComplexShape.Embedding.homRestrict'_hasDesc`), so the condition `HasDesc` is necessary as well
as sufficient. Restricting and extending are mutually inverse, giving the bijection
`ComplexShape.Embedding.homEquiv'` between chain maps `L.extend e ⟶ K` and chain maps
`φ : L ⟶ K.restriction e` with `e.HasDesc φ`, the dual of Mathlib's
`ComplexShape.Embedding.homEquiv`.

In a degree `e.f i` the component of `descExtend` is isomorphic, as an arrow, to `φ.f i`
(`ComplexShape.Embedding.descExtendfArrowIso`), so it is an isomorphism, a monomorphism or an
epimorphism exactly when `φ.f i` is.

The construction and its lemmas follow, with the arrows reversed, Mathlib's
`ComplexShape.Embedding.liftExtend` and its lemmas in
`Mathlib.Algebra.Homology.Embedding.HomEquiv`: `liftExtend.f`, `liftExtend.f_eq`,
`liftExtend.comm`, `liftExtend_f`, `liftExtendfArrowIso`, `isIso_liftExtend_f_iff`,
`homRestrict`, `homRestrict_hasLift`, `liftExtend_homRestrict`, `homRestrict_liftExtend`,
`homRestrict_precomp`, `homRestrict_comp_extendMap` and `homEquiv`.

Joël Riou's draft Mathlib pull request leanprover-community/mathlib4#25848 (branch
`jriou_localization`, commit `e312a501311bc3d21692fce35e61327a3056edef`, in its version of
`Mathlib/Algebra/Homology/Embedding/HomEquiv.lean`) already contains this dual, under the same
names: `HasDesc`, `descExtend.f`, `descExtend.f_eq`, `descExtend.comm`, `descExtend`,
`descExtend_f`, `descExtendfArrowIso`, `isIso_descExtend_f_iff`, `mono_descExtend_f_iff` and
`epi_descExtend_f_iff`. These declarations match that draft and their proofs follow it, some
lines unchanged, such as the boundary case of `descExtend.comm` and the body of
`descExtendfArrowIso`. The same draft also has `homRestrict'`, `homRestrict'_f`,
`homRestrict'_hasDesc`, `descExtend_homRestrict'`, `homRestrict'_descExtend` and `homEquiv'`,
which this file follows under the same names, and the two naturality lemmas of `homRestrict'`, which
this file names `homRestrict'_comp` and `homRestrict'_extendMap_comp` after their statements,
where the draft has `homRestrict'_postcomp` and `extend_comp_homRestrict'`. Where the draft
assembles `homRestrict'` from its components, this file defines it as the inverse of Tau Ceti's
`ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso` followed by Mathlib's
`HomologicalComplex.restrictionMap`, and proves the naturality lemmas from `restrictionMap_comp`
and the naturality of that isomorphism.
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

/-- The chain map `L ⟶ K.restriction e` given by a chain map `ψ : L.extend e ⟶ K`: in degree `i`
it is the component of `ψ` in degree `e.f i`, read through `HomologicalComplex.extendXIso`. It is
the inverse of Tau Ceti's `ComplexShape.Embedding.extendFunctorCompRestrictionFunctorIso` at `L`,
followed by the restriction of `ψ`. -/
noncomputable def homRestrict' (ψ : L.extend e ⟶ K) : L ⟶ K.restriction e :=
  (e.extendFunctorCompRestrictionFunctorIso C).inv.app L ≫ restrictionMap ψ e

lemma homRestrict'_f (ψ : L.extend e ⟶ K) {i : ι} {i' : ι'} (h : e.f i = i') :
    (e.homRestrict' ψ).f i = (L.extendXIso e h).inv ≫ ψ.f i' ≫ (K.restrictionXIso e h).inv := by
  subst h
  simp [homRestrict', restrictionXIso]

/-- The restriction of a chain map `ψ : L.extend e ⟶ K` satisfies `e.HasDesc`: at a degree `j` of
the upper boundary of `e`, the differential of `L.extend e` out of `e.f j` lands in a zero
object. -/
lemma homRestrict'_hasDesc (ψ : L.extend e ⟶ K) : e.HasDesc (e.homRestrict' ψ) := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  have : (L.extend e).d (e.f j) k' = 0 :=
    (L.isZero_extend_X e k' (hj.notMem hjk')).eq_of_tgt _ _
  simp [homRestrict'_f _ _ rfl, restrictionXIso, this]

@[simp]
lemma descExtend_homRestrict' (ψ : L.extend e ⟶ K) :
    e.descExtend (e.homRestrict' ψ) (e.homRestrict'_hasDesc ψ) = ψ := by
  refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
  simp [e.homRestrict'_f _ rfl, e.descExtend_f _ _ rfl]

@[simp]
lemma homRestrict'_descExtend (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ) :
    e.homRestrict' (e.descExtend φ hφ) = φ := by
  ext i
  simp [e.homRestrict'_f _ rfl, e.descExtend_f _ _ rfl]

/-- Restricting the composite of `ψ : L.extend e ⟶ K` and `β : K ⟶ K'` is restricting `ψ`, then
composing with the restriction of `β`. -/
@[reassoc]
lemma homRestrict'_comp (ψ : L.extend e ⟶ K) (β : K ⟶ K') :
    e.homRestrict' (ψ ≫ β) = e.homRestrict' ψ ≫ restrictionMap β e := by
  simp [homRestrict', restrictionMap_comp]

/-- Restricting the composite of the extension of `α : L' ⟶ L` and `ψ : L.extend e ⟶ K` is
composing `α` with the restriction of `ψ`. -/
@[reassoc]
lemma homRestrict'_extendMap_comp (α : L' ⟶ L) (ψ : L.extend e ⟶ K) :
    e.homRestrict' (extendMap α e ≫ ψ) = α ≫ e.homRestrict' ψ := by
  rw [homRestrict', homRestrict', restrictionMap_comp,
    reassoc_of% ((e.extendFunctorCompRestrictionFunctorIso C).inv.naturality α)]
  simp only [extendFunctor_map, restrictionFunctor_map]

/-- The bijection between chain maps `L.extend e ⟶ K` and chain maps `φ : L ⟶ K.restriction e`
that satisfy `e.HasDesc φ`, given by `ComplexShape.Embedding.homRestrict'` and
`ComplexShape.Embedding.descExtend`. -/
@[expose, simps]
noncomputable def homEquiv' (L : HomologicalComplex C c) (K : HomologicalComplex C c') :
    (L.extend e ⟶ K) ≃ { φ : L ⟶ K.restriction e // e.HasDesc φ } where
  toFun ψ := ⟨e.homRestrict' ψ, e.homRestrict'_hasDesc ψ⟩
  invFun φ := e.descExtend φ.val φ.property
  left_inv ψ := by simp
  right_inv φ := by simp

end ComplexShape.Embedding

/-! ### Additivity of `HasDesc` and `descExtend` -/

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  [e.IsRelIff]

variable {C : Type*} [Category* C] [Preadditive C]
  {K : HomologicalComplex C c'} {L : HomologicalComplex C c}

variable {e}

/-- `HasDesc` is stable under sums. -/
lemma HasDesc.add {φ φ' : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (hφ' : e.HasDesc φ') :
    e.HasDesc (φ + φ') := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp [Preadditive.add_comp, (e.hasDesc_iff φ).1 hφ j hj k' hjk',
    (e.hasDesc_iff φ').1 hφ' j hj k' hjk']

/-- `HasDesc` is stable under negation. -/
lemma HasDesc.neg {φ : L ⟶ K.restriction e} (hφ : e.HasDesc φ) : e.HasDesc (-φ) := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp [Preadditive.neg_comp, (e.hasDesc_iff φ).1 hφ j hj k' hjk']

/-- `HasDesc` is stable under differences. -/
lemma HasDesc.sub {φ φ' : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (hφ' : e.HasDesc φ') :
    e.HasDesc (φ - φ') := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp [Preadditive.sub_comp, (e.hasDesc_iff φ).1 hφ j hj k' hjk',
    (e.hasDesc_iff φ').1 hφ' j hj k' hjk']

/-- `HasDesc` is stable under integer multiples. -/
lemma HasDesc.zsmul {φ : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (m : ℤ) :
    e.HasDesc (m • φ) := by
  refine (e.hasDesc_iff _).2 fun j hj k' hjk' ↦ ?_
  simp [(e.hasDesc_iff φ).1 hφ j hj k' hjk']

variable (e) [HasZeroObject C] (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ)

/-- `descExtend` is additive: `descExtend` of a sum `φ + φ'` is the sum of the two `descExtend`. -/
lemma descExtend_add (φ' : L ⟶ K.restriction e) (hφ' : e.HasDesc φ')
    (h : e.HasDesc (φ + φ')) :
    e.descExtend (φ + φ') h = e.descExtend φ hφ + e.descExtend φ' hφ' := by
  refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
  simp [e.descExtend_f _ _ rfl]

/-- `descExtend` commutes with integer multiples. -/
lemma descExtend_zsmul (m : ℤ) (h : e.HasDesc (m • φ)) :
    e.descExtend (m • φ) h = m • e.descExtend φ hφ := by
  refine hom_ext_of_isStrictlySupported_source e fun i ↦ ?_
  simp [e.descExtend_f _ _ rfl]

end ComplexShape.Embedding
