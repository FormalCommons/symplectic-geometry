/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Topology.Constructions.Pi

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
  `AlgEquiv.autCongr`, and Tau Ceti's `LinearEquiv.autCongr`. It maps the automorphisms that fix
  every label onto those of the target (`TauCeti.NodalGluing.AuxiliaryIso.map_ordered_autCongr`).
* `TauCeti.NodalGluing.AuxiliaryIso.reindexPerm`: the identity of a curve, as the arrow from a
  marking to the same marking with its auxiliary labels permuted by `π`, whose permutation is `π`.
  Putting its inverse before an arrow does not change the map of the arrow
  (`TauCeti.NodalGluing.AuxiliaryIso.coe_reindexPerm_symm_trans`).
* `TauCeti.NodalGluing.AuxiliaryIso.ofMap`: an isomorphism of nodal curves, as the arrow from a
  marking to the marking carried along it (`TauCeti.NodalGluing.Marking.map`); it permutes no
  label.
* `TauCeti.NodalGluing.AuxiliaryIso.ofApplyEq`: an isomorphism of nodal curves that carries the
  mark of each label to the mark of the same label, as an arrow with the identity permutation.
* `TauCeti.NodalGluing.AuxiliaryIso.ofIsEmpty`: the arrow with an empty type of auxiliary labels
  given by an isomorphism of nodal curves that fixes every distinguished label.
* `TauCeti.NodalGluing.AuxiliaryIso.forgetAuxiliary`: an arrow between markings with auxiliary
  labels, as an arrow between markings with the same distinguished marks and no auxiliary label.
* `TauCeti.NodalGluing.Marking.auxiliaryPositions`: the tuples of points that can replace the
  auxiliary marks of a marking: pairwise distinct, and neither flag points nor distinguished
  marks. The tuples may be labelled by any type, not only by that of the auxiliary labels. They
  form an open set of tuples when the type of labels is finite
  (`TauCeti.NodalGluing.Marking.isOpen_auxiliaryPositions`).
* `TauCeti.NodalGluing.Marking.withAuxiliary`: the marking with the same distinguished marks and
  the auxiliary marks replaced by such a tuple, whose labels become the new auxiliary labels.
  Moving them to where they are gives the marking back
  (`TauCeti.NodalGluing.Marking.withAuxiliary_point_comp_inr`).
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.withAuxiliary`: a bundled curve with its auxiliary
  marks replaced by such a tuple.
* `TauCeti.NodalGluing.AuxiliaryIso.mapPosition`: a tuple of positions of the auxiliary marks
  carried by an arrow, with the auxiliary labels permuted as the arrow permutes them. For curves
  modelled on `ℂ` it is smooth (`TauCeti.NodalGluing.AuxiliaryIso.contMDiff_mapPosition`), and
  its differential moves each entry by the real differential of the arrow and permutes the entries
  (`TauCeti.NodalGluing.AuxiliaryIso.hasMFDerivAt_mapPosition`,
  `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_mapPosition_apply`); after a tuple of maps from a
  manifold, the chain rule gives the derivative of the composite
  (`TauCeti.NodalGluing.AuxiliaryIso.hasMFDerivAt_mapPosition_comp`). For the inverse of an
  arrow, the differential at the image of a tuple undoes the real differential of the arrow at
  that tuple (`TauCeti.NodalGluing.AuxiliaryIso.mfderiv_mapPosition_groupoid_inv`).
* `TauCeti.NodalGluing.AuxiliaryIso.withAuxiliary`: an arrow, read between the curves with their
  auxiliary marks moved to a tuple and to the tuple that it carries: the case of the next arrow
  with the permutation of the arrow.
* `TauCeti.NodalGluing.AuxiliaryIso.withAuxiliaryOfApplyEq`: an arrow, read between the curves
  with their auxiliary marks replaced by two tuples, labelled by any type, that it carries to each
  other up to a permutation of the labels, which becomes its permutation
  (`TauCeti.NodalGluing.AuxiliaryIso.comp_mem_auxiliaryPositions_iff`,
  `TauCeti.NodalGluing.AuxiliaryIso.mem_auxiliaryPositions_of_apply_eq`).

The identity arrow of a curve has the identity isomorphism of nodal curves and the identity
permutation (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.toIso_id`,
`TauCeti.NodalGluing.AuxiliaryMarkedCurve.perm_id`). The arrow `CategoryTheory.eqToHom` given by
an equality of curves has the identity permutation
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.perm_eqToHom`), and following an arrow by it leaves
the arrow's real derivative unchanged
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.mfderiv_trans_eqToHom`). Two equal pairs of a point
of a base and an arrow to the curve over it in a family differ by such an arrow
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.eq_trans_eqToHom_of_sigma_mk_eq`), and following an
arrow by it gives the same arrow up to the type of its target
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.trans_eqToHom_heq`). The inverse of an
arrow in the groupoid has the inverse isomorphism of nodal curves
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.toIso_groupoid_inv`, and
`TauCeti.NodalGluing.AuxiliaryMarkedCurve.toIso_inv` for `CategoryTheory.inv`), so that its
real derivative at `e z` undoes that of the arrow at `z`
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv`). The real
differential of a composite of arrows is the composite of their real differentials
(`TauCeti.NodalGluing.AuxiliaryIso.mfderiv_trans`, and
`TauCeti.NodalGluing.AuxiliaryIso.mfderiv_trans_apply` at a tangent vector). The normalization
of a curve is nonempty when its glued curve is
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.nonempty_sigma`). An arrow
carries marks exactly to marks (`TauCeti.NodalGluing.AuxiliaryIso.apply_mem_range_point_iff`),
and the special point of each branch or label to the special point of its image under the maps of
branches and of labels (`TauCeti.NodalGluing.AuxiliaryIso.apply_specialPoint`), on the component
that `TauCeti.NodalGluing.AuxiliaryIso.vertexEquiv_fst_specialPoint` gives.
An arrow has the identity permutation exactly when it carries each mark to the mark of the same
label (`TauCeti.NodalGluing.AuxiliaryIso.perm_eq_one_iff_forall_apply_point`), or, equivalently,
when its homeomorphism of glued curves does so for the images of the marks
(`TauCeti.NodalGluing.AuxiliaryIso.perm_eq_one_iff_forall_gluedCurveHomeomorph_mk_point`).
When the components are connected, an arrow carries the special points of each component onto
those of its image
(`TauCeti.NodalGluing.AuxiliaryIso.image_specialPoints`), so the two components have the same
number of special points (`TauCeti.NodalGluing.AuxiliaryIso.encard_specialPoints_vertexEquiv`).
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}

/-! ### Flag points under an arrow -/

namespace AuxiliaryIso

variable {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- An arrow of marked curves is continuous on the normalizations. This is `Iso.continuous` for
the underlying isomorphism of nodal curves. -/
@[continuity, fun_prop]
protected theorem continuous (e : AuxiliaryIso I n m m') : Continuous e := by
  rw [← coe_toIso]
  exact e.toIso.continuous

-- High priority, as for `Iso.apply_mem_flagPointSet_iff`: `simp` removes the arrow before
-- `mem_flagPointSet` unfolds the membership.
/-- **An arrow carries flag points exactly to flag points**: the image of `x` under `e` is a flag
point of the target if and only if `x` is a flag point of the source. This is
`Iso.apply_mem_flagPointSet_iff` for the underlying isomorphism of nodal curves. -/
@[simp high]
theorem apply_mem_flagPointSet_iff (e : AuxiliaryIso I n m m') (x : Σ i, X i) :
    e x ∈ flagPointSet d' ↔ x ∈ flagPointSet d := by
  rw [← coe_toIso, Iso.apply_mem_flagPointSet_iff]

-- High priority, as for `apply_mem_flagPointSet_iff`: `simp` removes the arrow before
-- `Set.mem_range` unfolds the membership.
/-- **An arrow carries marks exactly to marks**: the image of `x` under `e` is a mark of the
target if and only if `x` is a mark of the source. -/
@[simp high]
theorem apply_mem_range_point_iff (e : AuxiliaryIso I n m m') (x : Σ i, X i) :
    e x ∈ Set.range m'.point ↔ x ∈ Set.range m.point := by
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨Sum.map id e.perm.symm l, EquivLike.injective e ?_⟩,
    fun ⟨l, hl⟩ ↦ ⟨Sum.map id e.perm l, ?_⟩⟩
  · rw [apply_point, Sum.map_map, ← hl]
    congr 1
    cases l <;> simp
  · rw [← hl, apply_point]

/-- **An arrow carries special points to special points**: the special point of a branch `p` of a
node goes to the special point of the branch `e.toIso.branchEquiv p`, and the mark of a label `l`
to the mark of the label `Sum.map id e.perm l`. -/
theorem apply_specialPoint (e : AuxiliaryIso I n m m') (p : Flag × Bool ⊕ (N ⊕ R)) :
    e (m.specialPoint p) = m'.specialPoint (Sum.map e.toIso.branchEquiv (Sum.map id e.perm) p) := by
  rcases p with p | l
  · rw [Marking.specialPoint_inl, Sum.map_inl, Marking.specialPoint_inl,
      Iso.flagPoint_branchEquiv, coe_toIso]
  · rw [Marking.specialPoint_inr, Sum.map_inr, Marking.specialPoint_inr, apply_point]

end AuxiliaryIso

/-! ### Special points of a component under an arrow -/

namespace AuxiliaryIso

variable [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)] {N R : Type*}
  {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

-- High priority, as for `apply_mem_flagPointSet_iff`: `simp` removes the arrow before
-- `Marking.mem_specialPoints_iff` unfolds the membership.
/-- **An arrow keeps the special points of each component.** A point of the component `i` is a
special point, a flag point or a mark, exactly when its image on the component
`e.toIso.vertexEquiv i` is. -/
@[simp high]
theorem componentDiffeomorph_mem_specialPoints_iff (e : AuxiliaryIso I n m m') (i : ι) {z : X i} :
    e.toIso.componentDiffeomorph i z ∈ m'.specialPoints (e.toIso.vertexEquiv i) ↔
      z ∈ m.specialPoints i := by
  simp only [Marking.mem_specialPoints_iff, Iso.mk_componentDiffeomorph_apply,
    Iso.apply_mem_flagPointSet_iff]
  simpa only [coe_toIso, Set.mem_range] using or_congr_right (e.apply_mem_range_point_iff ⟨i, z⟩)

/-- An arrow carries the component of the special point `p` of the source to the component of
the special point of the target that `AuxiliaryIso.apply_specialPoint` gives for `p`. -/
theorem vertexEquiv_fst_specialPoint (e : AuxiliaryIso I n m m') (p : Flag × Bool ⊕ (N ⊕ R)) :
    e.toIso.vertexEquiv (m.specialPoint p).1 =
      (m'.specialPoint (Sum.map e.toIso.branchEquiv (Sum.map id e.perm) p)).1 := by
  rw [← Iso.fst_apply, coe_toIso, apply_specialPoint]

/-- **An arrow carries the special points of each component onto those of its image**: the
diffeomorphism of the component `i` onto the component `e.toIso.vertexEquiv i` maps the special
points of the one onto the special points of the other. -/
theorem image_specialPoints (e : AuxiliaryIso I n m m') (i : ι) :
    e.toIso.componentDiffeomorph i '' m.specialPoints i =
      m'.specialPoints (e.toIso.vertexEquiv i) := by
  ext y
  obtain ⟨z, rfl⟩ := (e.toIso.componentDiffeomorph i).surjective y
  simp

/-- **An arrow keeps the number of special points of each component**: the component
`e.toIso.vertexEquiv i` has as many special points as the component `i`. -/
theorem encard_specialPoints_vertexEquiv (e : AuxiliaryIso I n m m') (i : ι) :
    (m'.specialPoints (e.toIso.vertexEquiv i)).encard = (m.specialPoints i).encard := by
  rw [← image_specialPoints]
  exact (e.toIso.componentDiffeomorph i).injective.encard_image _

end AuxiliaryIso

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

/-- **Conjugation by an arrow identifies the automorphisms that fix every label**, whatever
permutation of the auxiliary labels the arrow has: an automorphism of `m'` fixes each auxiliary
label exactly when it is the conjugate by `e` of an automorphism of `m` that does. -/
theorem map_ordered_autCongr (e : AuxiliaryIso I n m m') :
    (AuxiliaryAut.ordered I n m).map e.autCongr.toMonoidHom = AuxiliaryAut.ordered I n m' := by
  ext g
  rw [Subgroup.mem_map_equiv, autCongr_symm, AuxiliaryAut.mem_ordered_iff,
    AuxiliaryAut.mem_ordered_iff, autCongr_apply]
  simp only [perm_trans, perm_symm, symm_symm]
  refine ⟨fun h ↦ Equiv.ext fun j ↦ ?_, fun h ↦ Equiv.ext fun j ↦ ?_⟩
  · simpa using Equiv.ext_iff.mp h (e.perm.symm j)
  · simp [h]

/-- Two marked curves related by an arrow both have, or both lack, an automorphism other than the
identity that fixes every auxiliary label. -/
theorem subsingleton_ordered_congr (e : AuxiliaryIso I n m m') :
    Subsingleton (AuxiliaryAut.ordered I n m) ↔ Subsingleton (AuxiliaryAut.ordered I n m') :=
  e.map_ordered_autCongr ▸ (e.autCongr.subgroupMap _).toEquiv.subsingleton_congr

end AuxiliaryIso

/-! ### Arrows that keep every label -/

namespace AuxiliaryIso

variable {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **An arrow that keeps every label.** An isomorphism `f` of nodal curves that carries the mark
of each label of `m`, distinguished or auxiliary, to the mark of the same label of `m'` is an
arrow from `m` to `m'`, with the identity permutation. -/
def ofApplyEq (f : Iso I n d d') (hf : ∀ l, f (m.point l) = m'.point l) :
    AuxiliaryIso I n m m' where
  toIso := f
  perm := 1
  apply_inl' a := hf (.inl a)
  apply_inr' j := hf (.inr j)

variable (f : Iso I n d d') (hf : ∀ l, f (m.point l) = m'.point l)

/-- The underlying isomorphism of `AuxiliaryIso.ofApplyEq f hf` is `f`. -/
@[simp]
theorem toIso_ofApplyEq : (ofApplyEq f hf).toIso = f :=
  (rfl)

/-- The arrow `AuxiliaryIso.ofApplyEq f hf` acts as `f`. -/
@[simp]
theorem coe_ofApplyEq : ⇑(ofApplyEq f hf) = f :=
  (rfl)

/-- The permutation of `AuxiliaryIso.ofApplyEq f hf` is the identity. -/
@[simp]
theorem perm_ofApplyEq : (ofApplyEq f hf).perm = 1 :=
  (rfl)

end AuxiliaryIso

/-! ### Arrows with no auxiliary labels -/

namespace AuxiliaryIso

variable {N R : Type*} [IsEmpty R] {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **An arrow with no auxiliary labels.** When the type `R` of auxiliary labels is empty, an
isomorphism `f` of nodal curves that carries the mark of each distinguished label of `m` to the
mark of the same label of `m'` is an arrow from `m` to `m'`, with the identity permutation. It
is `AuxiliaryIso.ofApplyEq`, with no auxiliary label to check. -/
def ofIsEmpty (f : Iso I n d d')
    (hf : ∀ a, f (m.point (.inl a)) = m'.point (.inl a)) : AuxiliaryIso I n m m' :=
  ofApplyEq f <| Sum.rec hf isEmptyElim

variable (f : Iso I n d d') (hf : ∀ a, f (m.point (.inl a)) = m'.point (.inl a))

/-- The underlying isomorphism of `AuxiliaryIso.ofIsEmpty f hf` is `f`. -/
@[simp]
theorem toIso_ofIsEmpty : (ofIsEmpty f hf).toIso = f :=
  toIso_ofApplyEq ..

/-- The arrow `AuxiliaryIso.ofIsEmpty f hf` acts as `f`. -/
@[simp]
theorem coe_ofIsEmpty : ⇑(ofIsEmpty f hf) = f :=
  coe_ofApplyEq ..

/-- The permutation of `AuxiliaryIso.ofIsEmpty f hf` is the identity. -/
@[simp]
theorem perm_ofIsEmpty : (ofIsEmpty f hf).perm = 1 :=
  perm_ofApplyEq ..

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
    (forgetAuxiliary (m := m) (m' := m') e hm hm').perm = 1 :=
  perm_ofIsEmpty ..

end AuxiliaryIso

/-! ### Relabelling the auxiliary marks -/

namespace AuxiliaryIso

variable {N R : Type*}

variable (I n) in
/-- **The arrow that relabels the auxiliary marks** by a permutation `π`: the identity of the
curve, as an arrow from `m` to `m` relabelled along `Sum.map id π.symm`, in which the auxiliary
mark `j` of `m` has the label `π j`; its permutation is `π`. -/
noncomputable def reindexPerm (m : Marking d (N ⊕ R)) (π : Equiv.Perm R) :
    AuxiliaryIso I n m (m.reindex (Equiv.sumCongr (Equiv.refl N) π.symm).toEmbedding) where
  toIso := Iso.refl I n d
  perm := π
  apply_inl' _ := by simp
  apply_inr' _ := by simp

variable (m : Marking d (N ⊕ R)) (π : Equiv.Perm R)

/-- The isomorphism of nodal curves of the arrow that relabels the auxiliary marks is the
identity. -/
@[simp]
theorem toIso_reindexPerm : (reindexPerm I n m π).toIso = Iso.refl I n d :=
  (rfl)

/-- The arrow that relabels the auxiliary marks acts as the identity. -/
@[simp]
theorem reindexPerm_apply (x : Σ i, X i) : reindexPerm I n m π x = x :=
  Iso.refl_apply x

/-- The inverse of the arrow that relabels the auxiliary marks acts as the identity. -/
@[simp]
theorem reindexPerm_symm_apply (x : Σ i, X i) : (reindexPerm I n m π).symm x = x :=
  (congrArg _ (reindexPerm_apply m π x).symm).trans (symm_apply_apply _ x)

/-- The permutation of the arrow that relabels the auxiliary marks by `π` is `π`. -/
@[simp]
theorem perm_reindexPerm : (reindexPerm I n m π).perm = π :=
  (rfl)

/-- **Relabelling the auxiliary marks before an arrow moves no point**: the composite of the
inverse of the arrow that relabels the auxiliary marks of `m` by `π` with an arrow `φ` from `m`
acts as `φ`. -/
@[simp]
theorem coe_reindexPerm_symm_trans {m' : Marking d' (N ⊕ R)} (φ : AuxiliaryIso I n m m') :
    ⇑((reindexPerm I n m π).symm.trans φ) = ⇑φ :=
  funext fun x ↦ (trans_apply _ _ x).trans (congrArg φ (reindexPerm_symm_apply m π x))

end AuxiliaryIso

/-! ### Carrying a marking along an isomorphism -/

namespace AuxiliaryIso

variable {N R : Type*}

/-- **The arrow to a marking carried along an isomorphism.** An isomorphism `f` of nodal curves,
as an arrow from `m` to the marking `m.map f` whose marks are the images under `f` of those of
`m`. It permutes no auxiliary label. This is the counterpart, for a change of curve, of
`AuxiliaryIso.reindexPerm`, which changes the labels. -/
noncomputable def ofMap (f : Iso I n d d') (m : Marking d (N ⊕ R)) :
    AuxiliaryIso I n m (m.map f) :=
  ofApplyEq f fun _ ↦ (Marking.point_map _ _ _).symm

variable (f : Iso I n d d') (m : Marking d (N ⊕ R))

/-- The isomorphism of nodal curves of `AuxiliaryIso.ofMap f m` is `f`. -/
@[simp]
theorem toIso_ofMap : (ofMap f m).toIso = f :=
  toIso_ofApplyEq ..

/-- The arrow `AuxiliaryIso.ofMap f m` acts as `f`. -/
@[simp]
theorem coe_ofMap : ⇑(ofMap f m) = f :=
  coe_ofApplyEq ..

/-- The arrow `AuxiliaryIso.ofMap f m` permutes no auxiliary label. -/
@[simp]
theorem perm_ofMap : (ofMap f m).perm = 1 :=
  perm_ofApplyEq ..

end AuxiliaryIso

/-! ### Arrows that fix every label -/

namespace AuxiliaryIso

variable {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}

/-- **An arrow permutes no auxiliary label exactly when it fixes every mark**: it carries the
mark of each label `l` of `m` to the mark of `l` of `m'`. For automorphisms this is Tau Ceti's
`AuxiliaryAut.mem_ordered_iff_forall`. -/
theorem perm_eq_one_iff_forall_apply_point (e : AuxiliaryIso I n m m') :
    e.perm = 1 ↔ ∀ l, e (m.point l) = m'.point l := by
  refine ⟨fun h l ↦ ?_, fun h ↦ Equiv.ext fun j ↦ (e.perm_apply_eq_iff j j).2 (h (.inr j))⟩
  rw [apply_point, h]
  cases l <;> rfl

/-- **An arrow permutes no auxiliary label exactly when it fixes every mark on the glued
curve**: the homeomorphism of glued curves that it induces carries the image of the mark of each
label `l` of `m` to the image of the mark of `l` of `m'`. Marks are not flag points, so a mark is
the only point of the normalization with its image in the glued curve
(`Marking.mk_eq_mk_point_iff`). -/
theorem perm_eq_one_iff_forall_gluedCurveHomeomorph_mk_point (e : AuxiliaryIso I n m m') :
    e.perm = 1 ↔ ∀ l, e.toIso.gluedCurveHomeomorph (Quotient.mk (gluedRelSetoid d) (m.point l)) =
      Quotient.mk (gluedRelSetoid d') (m'.point l) := by
  simp only [Iso.gluedCurveHomeomorph_mk, Marking.mk_eq_mk_point_iff, coe_toIso,
    perm_eq_one_iff_forall_apply_point]

end AuxiliaryIso

end TauCeti.NodalGluing

/-! ### Moving the auxiliary marks -/

namespace TauCeti.NodalGluing.Marking

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {N R R' : Type*}

/-- **The positions of the auxiliary marks** of a marking `m` with labels `N ⊕ R`, labelled by a
type `R'`: the tuples `x : R' → Σ i, X i` of pairwise distinct points of the normalization none of
which is a flag point or a distinguished mark of `m`. These are the tuples that can replace the
auxiliary marks of `m` (`Marking.withAuxiliary`); `R'` need not be `R`. -/
def auxiliaryPositions (m : Marking d (N ⊕ R)) : Set (R' → Σ i, X i) :=
  {x | Function.Injective x ∧ ∀ j, x j ∉ flagPointSet d ∧ ∀ a, x j ≠ m.point (.inl a)}

/-- A tuple is a position of the auxiliary marks of `m` when its points are pairwise distinct,
and none is a flag point or a distinguished mark of `m`. -/
theorem mem_auxiliaryPositions_iff {m : Marking d (N ⊕ R)} {x : R' → Σ i, X i} :
    x ∈ m.auxiliaryPositions ↔
      Function.Injective x ∧ ∀ j, x j ∉ flagPointSet d ∧ ∀ a, x j ≠ m.point (.inl a) :=
  Iff.rfl

/-- Relabelling a tuple by an equivalence `σ : R'' ≃ R'` does not change whether it is a position
of the auxiliary marks. -/
@[simp]
theorem comp_equiv_mem_auxiliaryPositions_iff {R'' : Type*} {m : Marking d (N ⊕ R)}
    {x : R' → Σ i, X i} (σ : R'' ≃ R') :
    x ∘ σ ∈ m.auxiliaryPositions ↔ x ∈ m.auxiliaryPositions := by
  simp only [mem_auxiliaryPositions_iff, Equiv.injective_comp, Function.comp_apply]
  exact and_congr Iff.rfl
    (σ.surjective.forall (p := fun j ↦ x j ∉ flagPointSet d ∧ ∀ a, x j ≠ m.point (.inl a))).symm

/-- The auxiliary marks of `m` are at a position of auxiliary marks of `m`. -/
theorem point_comp_inr_mem_auxiliaryPositions (m : Marking d (N ⊕ R)) :
    m.point ∘ Sum.inr ∈ m.auxiliaryPositions :=
  ⟨m.point_injective.comp Sum.inr_injective, fun _ ↦
    ⟨m.point_notMem_flagPointSet _, fun _ h ↦ Sum.inr_ne_inl (m.point_injective h)⟩⟩

/-- The chosen lifts to the normalization of pairwise distinct points `x j` of the glued curve,
none of them a node or a distinguished mark of `m`, are a position of the auxiliary marks of
`m`. -/
theorem out_mem_auxiliaryPositions {m : Marking d (N ⊕ R)} {x : R' → GluedCurve d}
    (hx : Function.Injective x) (hn : ∀ j, x j ∉ nodeSet d)
    (hm : ∀ j a, x j ≠ Quotient.mk _ (m.point (.inl a))) :
    (fun j ↦ (x j).out) ∈ m.auxiliaryPositions :=
  mem_auxiliaryPositions_iff.2 ⟨Quotient.out_injective.comp hx, fun j ↦
    ⟨out_notMem_flagPointSet (hn j), fun a h ↦ hm j a (by rw [← Quotient.out_eq (x j), h])⟩⟩

/-- **The auxiliary marks replaced.** The marking with the distinguished marks of `m` and the
auxiliary mark `j` at `x j`, for a position `x : R' → Σ i, X i` of the auxiliary marks of `m`:
the new marks of `Marking.sumElim` added to the distinguished marks of `m`. The auxiliary marks of
`m` are forgotten, and the new ones are labelled by `R'`. -/
def withAuxiliary (m : Marking d (N ⊕ R)) (x : R' → Σ i, X i) (hx : x ∈ m.auxiliaryPositions) :
    Marking d (N ⊕ R') :=
  (m.reindex .inl).sumElim x hx.1 fun j ↦ ⟨(hx.2 j).1, fun a ↦ by
    simpa only [point_reindex, Function.Embedding.inl_apply] using (hx.2 j).2 a⟩

variable (m : Marking d (N ⊕ R)) (x : R' → Σ i, X i) (hx : x ∈ m.auxiliaryPositions)

/-- The distinguished marks do not move. -/
@[simp]
theorem point_withAuxiliary_inl (a : N) :
    (m.withAuxiliary x hx).point (.inl a) = m.point (.inl a) := by
  rw [withAuxiliary, point_sumElim_inl, point_reindex, Function.Embedding.inl_apply]

/-- The new auxiliary mark `j` is at `x j`. -/
@[simp]
theorem point_withAuxiliary_inr (j : R') : (m.withAuxiliary x hx).point (.inr j) = x j := by
  rw [withAuxiliary, point_sumElim_inr]

/-- Moving the auxiliary marks to where they are gives the marking back. -/
@[simp]
theorem withAuxiliary_point_comp_inr (h : m.point ∘ Sum.inr ∈ m.auxiliaryPositions) :
    m.withAuxiliary (m.point ∘ Sum.inr) h = m :=
  ext fun l ↦ by cases l <;> simp

/-- Reading the new auxiliary marks back as a tuple gives `x`. -/
@[simp]
theorem point_withAuxiliary_comp_inr : (m.withAuxiliary x hx).point ∘ Sum.inr = x :=
  funext fun _ ↦ point_withAuxiliary_inr ..

/-- Replacing the auxiliary marks does not change the positions of auxiliary marks, with any label
type: the distinguished marks and the flag points stay. -/
@[simp]
theorem auxiliaryPositions_withAuxiliary {R'' : Type*} :
    (m.withAuxiliary x hx).auxiliaryPositions (R' := R'') = m.auxiliaryPositions := by
  ext y
  simp [mem_auxiliaryPositions_iff]

/-- **The positions of the auxiliary marks form an open set**: pairwise distinctness and avoiding
the finitely many flag points and distinguished marks are open conditions on a finite tuple of
points of a Hausdorff space. -/
theorem isOpen_auxiliaryPositions [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [Finite Flag] [Finite N] [Finite R'] (m : Marking d (N ⊕ R)) :
    IsOpen (m.auxiliaryPositions (R' := R')) := by
  have h : m.auxiliaryPositions (R' := R') = {x | Function.Injective x} ∩
      ⋂ j, ((fun x : R' → Σ i, X i ↦ x j) ⁻¹' (flagPointSet d)ᶜ ∩
        ⋂ a, (fun x : R' → Σ i, X i ↦ x j) ⁻¹' {m.point (.inl a)}ᶜ) := by
    ext x
    simp [mem_auxiliaryPositions_iff]
  rw [h]
  exact TauCeti.isOpen_setOf_injective.inter (isOpen_iInter_of_finite fun j ↦
    ((complFlagPointSet d).isOpen.preimage (continuous_apply j)).inter
      (isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton.preimage (continuous_apply j)))

end TauCeti.NodalGluing.Marking

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R R' : Type*}

/-- **A curve with new auxiliary marks** at a position `x : R' → Σ i, C.X i` of its
auxiliary marks: the nodal curve of `C`, with its distinguished marks, its auxiliary marks
forgotten, and the auxiliary mark `j` at `x j` (`Marking.withAuxiliary`). -/
@[expose]
def withAuxiliary (C : AuxiliaryMarkedCurve I n N R) (x : R' → Σ i, C.X i)
    (hx : x ∈ C.marking.auxiliaryPositions) : AuxiliaryMarkedCurve I n N R' :=
  { C with marking := C.marking.withAuxiliary x hx }

variable (C : AuxiliaryMarkedCurve I n N R)

/-- The marks of the curve with new auxiliary marks are those of `Marking.withAuxiliary`. -/
@[simp]
theorem marking_withAuxiliary (x : R' → Σ i, C.X i) (hx : x ∈ C.marking.auxiliaryPositions) :
    (C.withAuxiliary x hx).marking = C.marking.withAuxiliary x hx :=
  (rfl)

/-- Moving the auxiliary marks of a curve to where they are gives the curve back. -/
@[simp]
theorem withAuxiliary_point_comp_inr
    (h : C.marking.point ∘ Sum.inr ∈ C.marking.auxiliaryPositions) :
    C.withAuxiliary (C.marking.point ∘ Sum.inr) h = C := by
  simp [withAuxiliary]

open CategoryTheory in
/-- The isomorphism of nodal curves underlying the identity arrow of a curve is the identity. -/
@[simp]
theorem toIso_id :
    AuxiliaryIso.toIso (m := C.marking) (m' := C.marking) (𝟙 C) = Iso.refl I n C.data := by
  rw [id_def, AuxiliaryIso.toIso_refl]

open CategoryTheory in
/-- The identity arrow of a curve permutes no auxiliary label. -/
@[simp]
theorem perm_id : AuxiliaryIso.perm (m := C.marking) (m' := C.marking) (𝟙 C) = 1 := by
  rw [id_def, AuxiliaryIso.perm_refl, Equiv.Perm.one_def]

/-- **The arrow given by an equality of curves has the identity permutation.** -/
@[simp]
theorem perm_eqToHom {C C' : AuxiliaryMarkedCurve I n N R} (h : C = C') :
    AuxiliaryIso.perm (m := C.marking) (m' := C'.marking) (CategoryTheory.eqToHom h) = 1 := by
  subst h
  rw [CategoryTheory.eqToHom_refl, perm_id]

/-- **Two equal pairs of a point and an arrow to a curve of a family**: for a family `F` of curves
over `B`, if the pairs `⟨b, φ⟩` and `⟨b', φ'⟩` of a point of `B` and an arrow from a marking `m`
to the curve over it are equal, then `φ` is `φ'` followed by the arrow `eqToHom` from `F b'` to
`F b`. -/
theorem eq_trans_eqToHom_of_sigma_mk_eq {ι Flag : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X}
    {m : Marking d (N ⊕ R)} {B : Type*} {F : B → AuxiliaryMarkedCurve I n N R} {b b' : B}
    {φ : AuxiliaryIso I n m (F b).marking} {φ' : AuxiliaryIso I n m (F b').marking}
    (h : (⟨b, φ⟩ : Σ b, AuxiliaryIso I n m (F b).marking) = ⟨b', φ'⟩) :
    φ = φ'.trans (CategoryTheory.eqToHom (congrArg F (congrArg Sigma.fst h).symm)) := by
  cases h
  rw [CategoryTheory.eqToHom_refl, id_def, AuxiliaryIso.trans_refl]

/-- **An arrow followed by `eqToHom` is the same arrow**: for an arrow `φ` from a marking `m` to
a curve `C` and an equality `h : C = C'`, the arrow `φ` followed by `eqToHom h` is `φ`, as a
heterogeneous equality between arrows to `C'` and to `C`. -/
theorem trans_eqToHom_heq {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace H (X i)] {d : FlagPairData ι Flag X} {m : Marking d (N ⊕ R)}
    {C C' : AuxiliaryMarkedCurve I n N R} (h : C = C') (φ : AuxiliaryIso I n m C.marking) :
    φ.trans (CategoryTheory.eqToHom h) ≍ φ := by
  subst h
  rw [CategoryTheory.eqToHom_refl, id_def, AuxiliaryIso.trans_refl]

/-- The isomorphism of nodal curves underlying the inverse of an arrow in the groupoid is the
inverse of the isomorphism underlying the arrow. The simp normal form, with
`CategoryTheory.inv` in place of `CategoryTheory.Groupoid.inv`, is `toIso_inv`. -/
theorem toIso_groupoid_inv {C C' : AuxiliaryMarkedCurve I n N R} (e : C ⟶ C') :
    AuxiliaryIso.toIso (m := C'.marking) (m' := C.marking) (CategoryTheory.Groupoid.inv e) =
      (AuxiliaryIso.toIso (m := C.marking) (m' := C'.marking) e).symm := by
  rw [inv_def, AuxiliaryIso.toIso_symm]

/-- The isomorphism of nodal curves underlying the inverse of an arrow is the inverse of the
isomorphism underlying the arrow. -/
@[simp]
theorem toIso_inv {C C' : AuxiliaryMarkedCurve I n N R} (e : C ⟶ C') :
    AuxiliaryIso.toIso (m := C'.marking) (m' := C.marking) (CategoryTheory.inv e) =
      (AuxiliaryIso.toIso (m := C.marking) (m' := C'.marking) e).symm := by
  rw [← CategoryTheory.Groupoid.inv_eq_inv, toIso_groupoid_inv]

/-- The real derivative of the inverse of an arrow of auxiliary marked curves at `e z`, composed
with the real derivative of the arrow at `z`, is the identity. -/
theorem realMFDeriv_inv_comp_realMFDeriv {C C' : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R}
    (e : C ⟶ C') (z : Σ i, C.X i) :
    ((CategoryTheory.Groupoid.inv e).toIso.realMFDeriv (e.toIso z)).comp
      (e.toIso.realMFDeriv z) = ContinuousLinearMap.id ℝ _ := by
  rw [toIso_groupoid_inv]
  exact Iso.realMFDeriv_symm_comp_realMFDeriv _ z

/-- **The real derivative of an arrow followed by `eqToHom`**: for curves modelled on `ℂ`, an
arrow `φ` from a marking `m` to a curve `C` and an equality `h : C = C'`, following `φ` by the
arrow `eqToHom h` does not change the real derivative of `φ` at any point, both read as maps
`ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_trans_eqToHom {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X} {m : Marking d (N ⊕ R)}
    {C C' : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R} (h : C = C')
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m C.marking) (z : Σ i, X i) :
    @Eq (ℂ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.trans (CategoryTheory.eqToHom h)) z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
  subst h
  rw [CategoryTheory.eqToHom_refl, id_def, AuxiliaryIso.trans_refl]

/-- The normalization of a curve whose glued curve is nonempty is nonempty. -/
instance nonempty_sigma [Nonempty (GluedCurve C.data)] : Nonempty (Σ i, C.X i) :=
  (nonempty_quotient_iff _).mp ‹_›

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

/-! ### Arrows between curves with their auxiliary marks moved -/

namespace TauCeti.NodalGluing.AuxiliaryIso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
  {N R : Type*} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}
  (e : AuxiliaryIso I n m m')

/-- **A tuple of positions of the auxiliary marks carried by an arrow** `e`: the auxiliary mark
`e.perm j` goes to the image under `e` of the point `x j`, as `e` carries the auxiliary mark `j`
to the auxiliary mark `e.perm j`. -/
noncomputable def mapPosition (x : R → Σ i, X i) : R → Σ i, X' i :=
  e ∘ x ∘ e.perm.symm

/-- The auxiliary mark `j` of the carried tuple is the image under `e` of `x (e.perm.symm j)`. -/
theorem mapPosition_apply (x : R → Σ i, X i) (j : R) :
    e.mapPosition x j = e (x (e.perm.symm j)) :=
  (rfl)

/-- An arrow carries the present position of the auxiliary marks to the present position. -/
@[simp]
theorem mapPosition_point_comp_inr : e.mapPosition (m.point ∘ Sum.inr) = m'.point ∘ Sum.inr :=
  funext fun j ↦ by simp [mapPosition_apply]

/-- An arrow of marked curves modelled on `ℂ` is smooth on the normalizations, the components
being read as real surfaces. -/
theorem contMDiff_real {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
    {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)]
    {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {m : Marking d (N ⊕ R)}
    {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
  simpa only [coe_toIso] using e.toIso.contMDiff_real

/-- **An arrow of marked curves is `C^n` over every subfield.** If the components are complex
manifolds, an arrow of marked curves is `C^n` on the normalizations for the models `𝓘(𝕜, ℂ)`,
for every field `𝕜` over which `ℂ` is a normed algebra and every `n`, `n = ω` included. Unlike
`TauCeti.NodalGluing.AuxiliaryIso.contMDiff_real`, this needs the manifold structure of the
components. -/
theorem contMDiff_restrictScalars {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {X' : ι' → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (X' i)]
    {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {m : Marking d (N ⊕ R)}
    {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {n : WithTop ℕ∞} :
    ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n e := by
  simpa only [coe_toIso] using e.toIso.contMDiff_restrictScalars

/-- An arrow of marked curves modelled on `ℂ` is a local diffeomorphism at each point of the
normalization, the components being read as real surfaces. -/
theorem isLocalDiffeomorph_real {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
  simpa only [coe_toIso] using e.toIso.isLocalDiffeomorph_real

/-- An arrow of marked curves modelled on `ℂ` is real differentiable at every point of the
normalization, the components being read as real surfaces. -/
theorem mdifferentiableAt_real {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m')
    (z : Σ i, X i) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z :=
  e.contMDiff_real.mdifferentiableAt (by simp)

/-- The map `mapPosition` is continuous on tuples. -/
theorem continuous_mapPosition : Continuous e.mapPosition :=
  continuous_pi fun _ ↦ e.continuous.comp (continuous_apply _)

/-- **The map `mapPosition` is smooth**: for curves modelled on `ℂ`, read as real surfaces, the
tuple carried by an arrow depends smoothly on the tuple, since each of its entries is the image of
an entry under the smooth map of the arrow. -/
theorem contMDiff_mapPosition [Fintype R] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m') :
    ContMDiff (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ)) ∞ e.mapPosition :=
  contMDiff_pi_iff.2 fun _ ↦ e.contMDiff_real.comp contMDiff_apply

/-- **The chain rule for `mapPosition` after a tuple of maps**: for curves modelled on `ℂ`, read
as real surfaces, if each `ζ k` from a manifold `M` to the normalization has derivative `a k` at
`t`, then `s ↦ e.mapPosition (fun k ↦ ζ k s)` has at `t` the derivative whose entry `j` is the
real differential of `e` at `ζ (e.perm.symm j) t` after `a (e.perm.symm j)`. -/
theorem hasMFDerivAt_mapPosition_comp [Fintype R] {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m')
    {ζ : R → M → Σ i, X i} {t : M} {a : R → TangentSpace J t →L[ℝ] ℂ}
    (hζ : ∀ k, HasMFDerivAt J 𝓘(ℝ, ℂ) (ζ k) t (a k)) :
    HasMFDerivAt J (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ))
      (fun s ↦ e.mapPosition fun k ↦ ζ k s) t
      (ContinuousLinearMap.pi fun j ↦
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (ζ (e.perm.symm j) t) : ℂ →L[ℝ] ℂ) ∘L a (e.perm.symm j)) :=
  TauCeti.hasMFDerivAt_pi fun j ↦
    (e.mdifferentiableAt_real _).hasMFDerivAt.comp t (hζ (e.perm.symm j))

/-- **The differential of `mapPosition`**: for curves modelled on `ℂ`, read as real surfaces, the
differential at `x` of the map carrying tuples by an arrow `e` sends a tuple `v` of tangent
vectors to the tuple whose entry `j` is the real differential of `e` at `x (e.perm.symm j)`
applied to `v (e.perm.symm j)`: each entry is moved by the differential of `e`, and the entries
are permuted as `e` permutes the auxiliary labels. This is
`AuxiliaryIso.hasMFDerivAt_mapPosition_comp` for the coordinate projections. -/
theorem hasMFDerivAt_mapPosition [Fintype R] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m')
    (x : R → Σ i, X i) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ)) e.mapPosition x
      (ContinuousLinearMap.pi fun j ↦
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (x (e.perm.symm j)) : ℂ →L[ℝ] ℂ) ∘L
          ContinuousLinearMap.proj (e.perm.symm j)) :=
  e.hasMFDerivAt_mapPosition_comp fun k ↦
    TauCeti.hasMFDerivAt_apply (I := fun _ : R ↦ 𝓘(ℝ, ℂ)) k x

/-- The entry `j` of the differential of `mapPosition` on a tuple `v` of tangent vectors is the
real differential of `e` at `x (e.perm.symm j)` applied to `v (e.perm.symm j)`
(`AuxiliaryIso.hasMFDerivAt_mapPosition`). -/
theorem mfderiv_mapPosition_apply [Fintype R] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)} (e : AuxiliaryIso 𝓘(ℂ) ∞ m m')
    (x : R → Σ i, X i) (v : R → ℂ) (j : R) :
    mfderiv (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ)) (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ))
        e.mapPosition x v j =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (x (e.perm.symm j)) (v (e.perm.symm j)) := by
  rw [(e.hasMFDerivAt_mapPosition x).mfderiv]
  -- `rfl`: the entries of `ContinuousLinearMap.pi` and the differential of `e` take values in the
  -- tangent spaces of the curve, which are `ℂ` only after unfolding `TangentSpace`, so
  -- `rw [ContinuousLinearMap.pi_apply]` fails on the motive.
  rfl

/-- **The differential of `mapPosition` for an inverse arrow undoes the differential of the
arrow**: for an arrow `ε : C ⟶ C'` of curves modelled on `ℂ`, a tuple `x` of points of `C` and a
tuple `v` of tangent vectors, the differential of `(Groupoid.inv ε).mapPosition` at
`ε.mapPosition x` sends the tuple whose entry `j` is the real differential of `ε` at
`x (ε.perm.symm j)` applied to `v (ε.perm.symm j)` back to `v`. -/
theorem mfderiv_mapPosition_groupoid_inv [Fintype R] {C C' : AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R}
    (ε : C ⟶ C') (x : R → Σ i, C.X i) (v : R → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ)) (ModelWithCorners.pi fun _ : R ↦ 𝓘(ℝ, ℂ))
        (CategoryTheory.Groupoid.inv ε).mapPosition (ε.mapPosition x)
        (fun j ↦ ε.toIso.realMFDeriv (x (ε.perm.symm j)) (v (ε.perm.symm j))) =
      v := by
  funext j
  have hperm : (CategoryTheory.Groupoid.inv ε).perm.symm j = ε.perm j := by
    rw [AuxiliaryMarkedCurve.inv_def, perm_symm, Equiv.symm_symm]
  refine (mfderiv_mapPosition_apply _ _ _ j).trans ?_
  rw [hperm, mapPosition_apply]
  -- `Equiv.symm_apply_apply` cannot rewrite the point of the derivative of `ε`, through which
  -- the vector is typed, so that point is first changed by `Iso.realMFDeriv_congr_point_apply`.
  rw [ε.toIso.realMFDeriv_congr_point_apply (congrArg x (ε.perm.symm_apply_apply j)),
    ε.perm.symm_apply_apply]
  have h := DFunLike.congr_fun (AuxiliaryMarkedCurve.realMFDeriv_inv_comp_realMFDeriv ε (x j))
    (v j)
  rw [Iso.realMFDeriv_def (e := (CategoryTheory.Groupoid.inv ε).toIso),
    coe_toIso (CategoryTheory.Groupoid.inv ε), coe_toIso] at h
  -- `h` is the goal with the composite of the two derivatives applied to the vector.
  exact h

/-- **The chain rule for arrows**: for curves modelled on `ℂ`, read as real surfaces, the real
differential of the composite `φ.trans ψ` at `z` is that of `ψ` at `φ z` composed with that of `φ`
at `z` (`TauCeti.NodalGluing.Iso.realMFDeriv_trans` for the underlying isomorphisms of nodal
curves). -/
theorem mfderiv_trans {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
    {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)]
    {ι'' Flag'' : Type*} {X'' : ι'' → Type*} [∀ i, TopologicalSpace (X'' i)]
    [∀ i, ChartedSpace ℂ (X'' i)] {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'}
    {d'' : FlagPairData ι'' Flag'' X''} {m : Marking d (N ⊕ R)} {m' : Marking d' (N ⊕ R)}
    {m'' : Marking d'' (N ⊕ R)} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m m') (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m' m'')
    (z : Σ i, X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.trans ψ) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
  rw [← coe_toIso, toIso_trans, ← Iso.realMFDeriv_def, ← coe_toIso ψ, ← Iso.realMFDeriv_def,
    ← coe_toIso φ, ← Iso.realMFDeriv_def]
  exact Iso.realMFDeriv_trans φ.toIso ψ.toIso z

/-- **The chain rule for arrows, at a tangent vector**: for arrows `φ` and `ψ` of marked curves
modelled on `ℂ`, the real differential of `φ.trans ψ` at `z` sends `v` to the image under the real
differential of `ψ` at `φ z` of the image of `v` under that of `φ` at `z`. -/
theorem mfderiv_trans_apply {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
    [∀ i, ChartedSpace ℂ (X' i)] {ι'' Flag'' : Type*} {X'' : ι'' → Type*}
    [∀ i, TopologicalSpace (X'' i)] [∀ i, ChartedSpace ℂ (X'' i)] {d : FlagPairData ι Flag X}
    {d' : FlagPairData ι' Flag' X'} {d'' : FlagPairData ι'' Flag'' X''} {m : Marking d (N ⊕ R)}
    {m' : Marking d' (N ⊕ R)} {m'' : Marking d'' (N ⊕ R)} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m m')
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m' m'') (z : Σ i, X i) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.trans ψ) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) :=
  DFunLike.congr_fun (mfderiv_trans φ ψ z) v

section NewLabels

variable {R' : Type*}

/-- **An arrow carries positions of the auxiliary marks with any labels exactly to positions**:
a tuple `y`, labelled by any type `R'`, is a position of the auxiliary marks of `m` if and only if
its image under `e` is one of `m'`. -/
@[simp]
theorem comp_mem_auxiliaryPositions_iff {y : R' → Σ i, X i} :
    ⇑e ∘ y ∈ m'.auxiliaryPositions ↔ y ∈ m.auxiliaryPositions := by
  simp only [Marking.mem_auxiliaryPositions_iff, Function.comp_apply, apply_mem_flagPointSet_iff,
    EquivLike.comp_injective]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ and_congr Iff.rfl (forall_congr' fun a ↦ ?_))
  rw [← apply_inl e a, (EquivLike.injective e).ne_iff]

/-- **An arrow carries positions of the auxiliary marks exactly to positions**: a tuple is a
position of the auxiliary marks of `m` if and only if its image under `e` is one of `m'`. -/
@[simp]
theorem mapPosition_mem_auxiliaryPositions_iff {x : R → Σ i, X i} :
    e.mapPosition x ∈ m'.auxiliaryPositions ↔ x ∈ m.auxiliaryPositions := by
  rw [mapPosition, ← Function.comp_assoc, Marking.comp_equiv_mem_auxiliaryPositions_iff,
    comp_mem_auxiliaryPositions_iff]

variable {y : R' → Σ i, X i} (hy : y ∈ m.auxiliaryPositions) {y' : R' → Σ i, X' i}
  (σ : Equiv.Perm R') (h : ∀ j, e (y j) = y' (σ j))

include hy h in
/-- A tuple `y'` with `e (y j) = y' (σ j)` for a permutation `σ` of the labels is a position of
the auxiliary marks of `m'` when `y` is one of `m`. -/
theorem mem_auxiliaryPositions_of_apply_eq : y' ∈ m'.auxiliaryPositions := by
  rw [show y' = (⇑e ∘ y) ∘ σ.symm from funext fun j ↦ by simp [h],
    Marking.comp_equiv_mem_auxiliaryPositions_iff, comp_mem_auxiliaryPositions_iff]
  exact hy

/-- **An arrow between the curves with new auxiliary marks**: for a position `y` of the auxiliary
marks of `m` and a tuple `y'`, both labelled by any type `R'`, with `e (y j) = y' (σ j)` for a
permutation `σ` of `R'`, the arrow `e` read from `m` with its auxiliary marks replaced by `y` to
`m'` with its auxiliary marks replaced by `y'`. It has the isomorphism of nodal curves of `e` and
the permutation `σ`. The labels `R'` of the new marks need not be those of the old ones. -/
noncomputable def withAuxiliaryOfApplyEq :
    AuxiliaryIso I n (m.withAuxiliary y hy)
      (m'.withAuxiliary y' (e.mem_auxiliaryPositions_of_apply_eq hy σ h)) where
  toIso := e.toIso
  perm := σ
  apply_inl' a := by simp
  apply_inr' j := by simp [h]

/-- The arrow between the curves with new auxiliary marks has the isomorphism of nodal curves of
`e`. -/
@[simp]
theorem toIso_withAuxiliaryOfApplyEq : (e.withAuxiliaryOfApplyEq hy σ h).toIso = e.toIso :=
  (rfl)

/-- The arrow between the curves with new auxiliary marks acts as `e`. -/
@[simp]
theorem coe_withAuxiliaryOfApplyEq : ⇑(e.withAuxiliaryOfApplyEq hy σ h) = e :=
  (rfl)

/-- The arrow between the curves with new auxiliary marks has the permutation `σ`. -/
@[simp]
theorem perm_withAuxiliaryOfApplyEq : (e.withAuxiliaryOfApplyEq hy σ h).perm = σ :=
  (rfl)

end NewLabels

/-- **An arrow between the curves with their auxiliary marks moved**: the arrow `e` from `m` to
`m'`, from `m` with its auxiliary marks moved to `x` to `m'` with its auxiliary marks moved to
`e.mapPosition x`. It is `AuxiliaryIso.withAuxiliaryOfApplyEq` with the permutation of `e`, so it
has the isomorphism of nodal curves and the permutation of `e`
(`AuxiliaryIso.toIso_withAuxiliaryOfApplyEq`, `AuxiliaryIso.perm_withAuxiliaryOfApplyEq`). -/
noncomputable abbrev withAuxiliary (x : R → Σ i, X i) (hx : x ∈ m.auxiliaryPositions) :
    AuxiliaryIso I n (m.withAuxiliary x hx)
      (m'.withAuxiliary (e.mapPosition x) (e.mapPosition_mem_auxiliaryPositions_iff.mpr hx)) :=
  e.withAuxiliaryOfApplyEq hx e.perm fun j ↦ by rw [mapPosition_apply, Equiv.symm_apply_apply]

end TauCeti.NodalGluing.AuxiliaryIso

end
