/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import SymplecticGeometry.Algebra.Homology.Embedding.HomEquiv

/-!
# Homotopies between chain maps out of an extended complex

Let `e : c.Embedding c'` be an embedding of complex shapes, `L` a complex of shape `c` and `K` a
complex of shape `c'`. A homotopy `H` between two chain maps `φ φ' : L ⟶ K.restriction e` that
satisfy `e.HasDesc` gives a homotopy `e.descExtendHomotopy hφ hφ' H` between the chain maps
`e.descExtend φ hφ` and `e.descExtend φ' hφ'` out of `L.extend e`. Its component from degree
`e.f i` to degree `e.f j` is `H.hom i j`, read through `HomologicalComplex.extendXIso` and
`HomologicalComplex.restrictionXIso` (`ComplexShape.Embedding.descExtendHomotopy_hom`), and its
other components vanish. No condition on `H` is needed: a component of `H` that would leave the
image of `e` is never asked for, since the differentials of `L.extend e` out of or into a degree
outside the image of `e` vanish, and those of `K` between `e.f i` and a degree outside the image
are matched in `L` by no relation of `c`.

The homotopy is natural on both sides
(`ComplexShape.Embedding.extendMap_f_comp_descExtendHomotopy_hom`): for chain maps `α : L ⟶ L'`
and `β : K ⟶ K'` and homotopies whose components commute with `α` and with the restriction of
`β`, the extended homotopies commute with `extendMap α e` and `β`.

The construction and the proof of the homotopy relation follow Mathlib's `Homotopy.extend` and
`Homotopy.extend.hom` (`Mathlib.Algebra.Homology.Embedding.ExtendHomotopy`), which extend a
homotopy between chain maps `L ⟶ L'` to one between their extensions; here the target `K` is not
an extension, so the component into a degree outside the image of `e` is set to zero instead of
landing in a zero object. The naturality lemma and its proof follow Tau Ceti's
`Homotopy.extend_hom_comm` (`TauCeti.Algebra.Homology.Embedding.HomotopyEquiv`), which states the
same compatibility for `Homotopy.extend`, with `β` here in place of the extension of a chain map.
-/

public section

open CategoryTheory Category Limits HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  [e.IsRelIff] {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  {K K' : HomologicalComplex C c'} {L L' : HomologicalComplex C c}

namespace descExtendHomotopy

variable {e} (H : ∀ i j, L.X i ⟶ (K.restriction e).X j)

open scoped Classical in
/-- Auxiliary definition for `ComplexShape.Embedding.descExtendHomotopy`: the component from
degree `e.f i` to degree `e.f j` is `H i j`, and the other components are zero. -/
noncomputable def hom (i' j' : ι') : (L.extend e).X i' ⟶ K.X j' :=
  if h : (∃ i, e.f i = i') ∧ ∃ j, e.f j = j' then
    (L.extendXIso e h.1.choose_spec).hom ≫ H h.1.choose h.2.choose ≫
      (K.restrictionXIso e h.2.choose_spec).hom
  else 0

lemma hom_eq {i' j' : ι'} {i j : ι} (hi : e.f i = i') (hj : e.f j = j') :
    hom H i' j' = (L.extendXIso e hi).hom ≫ H i j ≫ (K.restrictionXIso e hj).hom := by
  have h : (∃ k, e.f k = i') ∧ ∃ k, e.f k = j' := ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hi' : h.1.choose = i := e.injective_f (by rw [h.1.choose_spec, hi])
  have hj' : h.2.choose = j := e.injective_f (by rw [h.2.choose_spec, hj])
  grind [descExtendHomotopy.hom]

lemma hom_eq_zero₂ (i' j' : ι') (hj' : ∀ j, e.f j ≠ j') : hom H i' j' = 0 := by
  simp [descExtendHomotopy.hom, hj']

end descExtendHomotopy

variable {φ φ' : L ⟶ K.restriction e} (hφ : e.HasDesc φ) (hφ' : e.HasDesc φ')

/-- A homotopy `H` between chain maps `φ φ' : L ⟶ K.restriction e` that satisfy `e.HasDesc` gives
a homotopy between the chain maps `e.descExtend φ hφ` and `e.descExtend φ' hφ'` out of
`L.extend e`, whose component from degree `e.f i` to degree `e.f j` is `H.hom i j`
(`ComplexShape.Embedding.descExtendHomotopy_hom`) and whose other components vanish. -/
noncomputable def descExtendHomotopy (H : Homotopy φ φ') :
    Homotopy (e.descExtend φ hφ) (e.descExtend φ' hφ') where
  hom := descExtendHomotopy.hom H.hom
  zero i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      by_cases hj' : ∃ j, e.f j = j'
      · obtain ⟨j, rfl⟩ := hj'
        rw [descExtendHomotopy.hom_eq _ rfl rfl, H.zero _ _ (by rwa [← e.rel_iff]), zero_comp,
          comp_zero]
      · exact descExtendHomotopy.hom_eq_zero₂ _ _ _ (by tauto)
    · exact (isZero_extend_X _ _ _ (by tauto)).eq_of_src _ _
  comm i' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      rw [e.descExtend_f _ _ rfl, e.descExtend_f _ _ rfl, H.comm i, Preadditive.add_comp,
        Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, add_left_inj]
      congr 1
      · by_cases hi : c.Rel i (c.next i)
        · have hi' : c'.Rel (e.f i) (e.f (c.next i)) := by rwa [e.rel_iff]
          simp [dNext_eq _ hi, dNext_eq _ hi', descExtendHomotopy.hom_eq _ rfl rfl,
            extend_d_eq _ _ rfl rfl, restrictionXIso]
        · rw [dNext_eq_zero _ _ hi]
          by_cases hi' : c'.Rel (e.f i) (c'.next (e.f i))
          · simp [dNext_eq _ hi', L.extend_d_from_eq_zero _ _ _ _ rfl hi]
          · simp [dNext_eq_zero _ _ hi']
      · by_cases hi : c.Rel (c.prev i) i
        · have hi' : c'.Rel (e.f (c.prev i)) (e.f i) := by rwa [e.rel_iff]
          simp [prevD_eq _ hi, prevD_eq _ hi', descExtendHomotopy.hom_eq _ rfl rfl,
            restrictionXIso]
        · rw [prevD_eq_zero _ _ hi]
          by_cases hi' : c'.Rel (c'.prev (e.f i)) (e.f i)
          · -- the degree `c'.prev (e.f i)` is not in the image of `e`, since `c` has no relation
            -- into `i`, so the component of the homotopy into it is zero
            have hj : ∀ j, e.f j ≠ c'.prev (e.f i) := by
              intro j hj
              rw [← hj, e.rel_iff] at hi'
              exact hi (by rwa [c.prev_eq' hi'])
            simp [prevD_eq _ hi', descExtendHomotopy.hom_eq_zero₂ _ _ _ hj]
          · simp [prevD_eq_zero _ _ hi']
    · exact (isZero_extend_X _ _ _ (by tauto)).eq_of_src _ _

/-- The component of `ComplexShape.Embedding.descExtendHomotopy` from degree `e.f i` to degree
`e.f j`: the component `H.hom i j`, read through `HomologicalComplex.extendXIso` and
`HomologicalComplex.restrictionXIso`. -/
lemma descExtendHomotopy_hom (H : Homotopy φ φ') {i' j' : ι'} {i j : ι} (hi : e.f i = i')
    (hj : e.f j = j') :
    (e.descExtendHomotopy hφ hφ' H).hom i' j' =
      (L.extendXIso e hi).hom ≫ H.hom i j ≫ (K.restrictionXIso e hj).hom :=
  descExtendHomotopy.hom_eq H.hom hi hj

/-- The components of `ComplexShape.Embedding.descExtendHomotopy` into a degree outside the image
of `e` vanish. -/
lemma descExtendHomotopy_hom_eq_zero (H : Homotopy φ φ') (i' j' : ι') (hj' : ∀ j, e.f j ≠ j') :
    (e.descExtendHomotopy hφ hφ' H).hom i' j' = 0 :=
  descExtendHomotopy.hom_eq_zero₂ H.hom _ _ hj'

/-- **Naturality of `ComplexShape.Embedding.descExtendHomotopy`.** For chain maps `α : L ⟶ L'` and
`β : K ⟶ K'`, a homotopy `H` between chain maps `L ⟶ K.restriction e` and a homotopy `H'` between
chain maps `L' ⟶ K'.restriction e` whose components satisfy
`α.f i ≫ H'.hom i j = H.hom i j ≫ β.f (e.f j)`, the components of the extended homotopies satisfy
`(extendMap α e).f i' ≫ H'.hom i' j' = H.hom i' j' ≫ β.f j'`. -/
@[reassoc]
lemma extendMap_f_comp_descExtendHomotopy_hom {ψ ψ' : L' ⟶ K'.restriction e}
    (hψ : e.HasDesc ψ) (hψ' : e.HasDesc ψ') (H : Homotopy φ φ') (H' : Homotopy ψ ψ')
    (α : L ⟶ L') (β : K ⟶ K')
    (h : ∀ i j, α.f i ≫ H'.hom i j = H.hom i j ≫ (restrictionMap β e).f j) (i' j' : ι') :
    (extendMap α e).f i' ≫ (e.descExtendHomotopy hψ hψ' H').hom i' j' =
      (e.descExtendHomotopy hφ hφ' H).hom i' j' ≫ β.f j' := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj'
      simpa [extendMap_f α e rfl, descExtendHomotopy_hom _ _ _ _ rfl rfl, restrictionXIso]
        using h i j
    · rw [descExtendHomotopy_hom_eq_zero _ _ _ _ _ _ (by tauto),
        descExtendHomotopy_hom_eq_zero _ _ _ _ _ _ (by tauto), comp_zero, zero_comp]
  · exact (isZero_extend_X _ _ _ (by tauto)).eq_of_src _ _

end ComplexShape.Embedding
