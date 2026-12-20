/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Arrows with no auxiliary labels, and arrows from the sets of auxiliary marks

Complements to Tau Ceti's arrows `TauCeti.NodalGluing.AuxiliaryIso` of marked nodal curves with
unordered auxiliary marks. When the type `R` of auxiliary labels is empty, an arrow is just an
isomorphism of nodal curves that carries each distinguished mark to the distinguished mark of the
same label: the permutation of `R` is the identity, and there is no auxiliary mark to match. In
general the permutation is determined by the isomorphism of nodal curves, so an isomorphism that
fixes the distinguished marks and carries the set of auxiliary marks onto the other set is an
arrow. An arrow also identifies the automorphism groups of its source and its target, by
conjugation. The file has the name of Tau Ceti's file on the same subject, so that the two can
merge.

## Main definitions

* `TauCeti.NodalGluing.AuxiliaryIso.ofImageRangeEq`: the arrow given by an isomorphism of nodal
  curves that fixes every distinguished label and carries the set of auxiliary marks onto the set
  of auxiliary marks; the permutation of the labels is read off from it.
* `TauCeti.NodalGluing.AuxiliaryIso.autCongr`: conjugation by an arrow, an isomorphism between
  the automorphism groups of its source and its target, as in Mathlib's `Equiv.permCongr` and
  `AlgEquiv.autCongr`, and Tau Ceti's `LinearEquiv.autCongr`.
* `TauCeti.NodalGluing.AuxiliaryIso.ofIsEmpty`: the arrow with an empty type of auxiliary labels
  given by an isomorphism of nodal curves that fixes every distinguished label.
* `TauCeti.NodalGluing.AuxiliaryIso.forgetAuxiliary`: an arrow between markings with auxiliary
  labels, as an arrow between markings with the same distinguished marks and no auxiliary label.
-/

public section

open scoped ContDiff

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}

/-! ### Arrows from the sets of auxiliary marks, and conjugation -/

namespace AuxiliaryIso

variable {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **An arrow from the sets of auxiliary marks.** An isomorphism `f` of nodal curves that
carries the mark of each distinguished label of `m` to the mark of the same label of `m'`, and
the set of auxiliary marks of `m` onto that of `m'`, is an arrow from `m` to `m'`. Its
permutation sends `j` to the label of the auxiliary mark `f (m.point (.inr j))`. -/
noncomputable def ofImageRangeEq (f : Iso I n d d')
    (hinl : ∀ a, f (m.point (.inl a)) = m'.point (.inl a))
    (hinr : f '' Set.range (fun j ↦ m.point (.inr j)) = Set.range (fun j ↦ m'.point (.inr j))) :
    AuxiliaryIso I n m m' where
  toIso := f
  perm := (Equiv.ofInjective _ (m.point_injective.comp Sum.inr_injective)).trans <|
    ((EquivLike.toEquiv f).image _).trans <| (Set.equivOfEq hinr).trans
      (Equiv.ofInjective _ (m'.point_injective.comp Sum.inr_injective)).symm
  apply_inl' := hinl
  apply_inr' j := (Equiv.apply_ofInjective_symm (m'.point_injective.comp Sum.inr_injective)
    (Set.equivOfEq hinr ((EquivLike.toEquiv f).image _
      (Equiv.ofInjective _ (m.point_injective.comp Sum.inr_injective) j)))).symm

variable (f : Iso I n d d') (hinl : ∀ a, f (m.point (.inl a)) = m'.point (.inl a))
  (hinr : f '' Set.range (fun j ↦ m.point (.inr j)) = Set.range (fun j ↦ m'.point (.inr j)))

/-- The underlying isomorphism of `AuxiliaryIso.ofImageRangeEq f hinl hinr` is `f`. -/
@[simp]
theorem toIso_ofImageRangeEq : (ofImageRangeEq f hinl hinr).toIso = f :=
  (rfl)

/-- The arrow `AuxiliaryIso.ofImageRangeEq f hinl hinr` acts as `f`. -/
@[simp]
theorem coe_ofImageRangeEq : ⇑(ofImageRangeEq f hinl hinr) = f :=
  (rfl)

/-- **Conjugation by an arrow.** An arrow `e` from `m` to `m'` identifies the automorphism groups
of the two marked curves: an automorphism `g` of `m` goes to `e ∘ g ∘ e⁻¹`. -/
noncomputable def autCongr (e : AuxiliaryIso I n m m') :
    AuxiliaryAut I n m ≃* AuxiliaryAut I n m' where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := ext fun x ↦ by simp only [trans_apply, symm_apply_apply]
  right_inv g := ext fun x ↦ by simp only [trans_apply, apply_symm_apply]
  map_mul' g h := ext fun x ↦ by
    simp only [AuxiliaryAut.mul_apply, trans_apply, symm_apply_apply]

/-- Conjugation by `e` sends `g` to `e ∘ g ∘ e⁻¹`. -/
@[simp]
theorem autCongr_apply (e : AuxiliaryIso I n m m') (g : AuxiliaryAut I n m) :
    e.autCongr g = e.symm.trans (g.trans e) :=
  (rfl)

/-- The inverse of conjugation by `e` sends `g` to `e⁻¹ ∘ g ∘ e`. -/
theorem autCongr_symm_apply (e : AuxiliaryIso I n m m') (g : AuxiliaryAut I n m') :
    e.autCongr.symm g = e.trans (g.trans e.symm) :=
  (rfl)

/-- The inverse of conjugation by `e` is conjugation by the inverse arrow. -/
@[simp]
theorem autCongr_symm (e : AuxiliaryIso I n m m') : e.autCongr.symm = e.symm.autCongr :=
  MulEquiv.ext fun g ↦ by rw [autCongr_symm_apply, autCongr_apply, symm_symm]

/-- Conjugation by the identity arrow is the identity. -/
@[simp]
theorem autCongr_refl : (AuxiliaryIso.refl I n m).autCongr = MulEquiv.refl _ :=
  MulEquiv.ext fun g ↦ ext fun x ↦ by simp

/-- Conjugation by a composite arrow is the composite of the conjugations. -/
theorem autCongr_trans {ι'' Flag'' : Type*} {X'' : ι'' → Type*} [∀ i, TopologicalSpace (X'' i)]
    [∀ i, ChartedSpace H (X'' i)] {d'' : FlagPairData ι'' Flag'' X''}
    {m'' : Marking d'' (N ⊕ R)} (e : AuxiliaryIso I n m m') (e' : AuxiliaryIso I n m' m'') :
    (e.trans e').autCongr = e.autCongr.trans e'.autCongr :=
  MulEquiv.ext fun g ↦ ext fun x ↦ by simp

end AuxiliaryIso

/-! ### Arrows with no auxiliary labels -/

namespace AuxiliaryIso

variable {N R : Type*} [IsEmpty R] {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **An arrow with no auxiliary labels.** When the type `R` of auxiliary labels is empty, an
isomorphism `f` of nodal curves that carries the mark of each distinguished label of `m` to the
mark of the same label of `m'` is an arrow from `m` to `m'`, with the identity permutation. It
is `AuxiliaryIso.ofImageRangeEq` with both sets of auxiliary marks empty. -/
noncomputable def ofIsEmpty (f : Iso I n d d')
    (hf : ∀ a, f (m.point (.inl a)) = m'.point (.inl a)) : AuxiliaryIso I n m m' :=
  ofImageRangeEq f hf <| by simp only [Set.range_eq_empty, Set.image_empty]

variable (f : Iso I n d d') (hf : ∀ a, f (m.point (.inl a)) = m'.point (.inl a))

/-- The underlying isomorphism of `AuxiliaryIso.ofIsEmpty f hf` is `f`. -/
@[simp]
theorem toIso_ofIsEmpty : (ofIsEmpty f hf).toIso = f :=
  toIso_ofImageRangeEq ..

/-- The arrow `AuxiliaryIso.ofIsEmpty f hf` acts as `f`. -/
@[simp]
theorem coe_ofIsEmpty : ⇑(ofIsEmpty f hf) = f :=
  coe_ofImageRangeEq ..

/-- The permutation of `AuxiliaryIso.ofIsEmpty f hf` is the identity. -/
@[simp]
theorem perm_ofIsEmpty : (ofIsEmpty f hf).perm = Equiv.refl R :=
  Equiv.ext isEmptyElim

variable {R₁ : Type*} {m₁ : Marking d (N ⊕ R₁)} {m₁' : Marking d' (N ⊕ R₁)}

/-- **Forgetting the auxiliary marks of an arrow.** An arrow `e` from `m₁` to `m₁'`, markings with
auxiliary labels `R₁`, is an arrow from `m` to `m'`, markings with an empty type `R` of auxiliary
labels, when `m` and `m₁`, and `m'` and `m₁'`, have the same distinguished marks. Its isomorphism
of nodal curves is that of `e`. -/
noncomputable def forgetAuxiliary (e : AuxiliaryIso I n m₁ m₁')
    (hm : ∀ a, m₁.point (.inl a) = m.point (.inl a))
    (hm' : ∀ a, m₁'.point (.inl a) = m'.point (.inl a)) : AuxiliaryIso I n m m' :=
  ofIsEmpty e.toIso fun a ↦ by rw [← hm, ← hm', coe_toIso, apply_inl]

variable (e : AuxiliaryIso I n m₁ m₁') (hm : ∀ a, m₁.point (.inl a) = m.point (.inl a))
  (hm' : ∀ a, m₁'.point (.inl a) = m'.point (.inl a))

/-- The arrow with the auxiliary marks forgotten has the isomorphism of nodal curves of `e`. -/
@[simp]
theorem toIso_forgetAuxiliary : (forgetAuxiliary (m := m) (m' := m') e hm hm').toIso = e.toIso :=
  toIso_ofIsEmpty ..

/-- The arrow with the auxiliary marks forgotten acts as `e`. -/
@[simp]
theorem coe_forgetAuxiliary : ⇑(forgetAuxiliary (m := m) (m' := m') e hm hm') = e :=
  coe_ofIsEmpty ..

/-- The arrow with the auxiliary marks forgotten has the identity permutation. -/
@[simp]
theorem perm_forgetAuxiliary :
    (forgetAuxiliary (m := m) (m' := m') e hm hm').perm = Equiv.refl R :=
  perm_ofIsEmpty ..

end AuxiliaryIso

end TauCeti.NodalGluing

end
