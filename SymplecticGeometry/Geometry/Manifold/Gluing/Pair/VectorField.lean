/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Gluing.Pair
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# Gluing two vector fields along open subsets

Let `φ : U₁ ≃ₘ^∞⟮I, I⟯ U₂` be a smooth diffeomorphism of open subsets of the manifolds `M₁` and
`M₂`, and `SymplecticGeometry.GluedAlong φ.toHomeomorph` the manifold glued along it
(`Geometry/Manifold/Gluing/Pair.lean`), with its canonical local diffeomorphisms `inl` and `inr`.
Vector fields `X₁` on `M₁` and `X₂` on `M₂` that correspond on the overlap,
`φ^*(X₂|U₂) = X₁|U₁`, where restricting a field to an open subset is pulling it back along
`Subtype.val`, glue to a vector field on the glued manifold: at a point `inl x` it is the image
of `X₁ x` under the differential of `inl`, and at the other points, which are of the form
`inr y`, the image of `X₂ y` under the differential of `inr`. This is the counterpart for vector
fields of `GluedAlong.gluedForm`.

The glued field is `inl`-related to `X₁` and `inr`-related to `X₂`; for `inr` at a point of `U₂`
this is the chain rule along `inr ∘ φ = inl` on `U₁`. So it pulls back to `X₁` by `inl` and to
`X₂` by `inr`, and it is the only field that does, since the differentials of `inl` and `inr` are
invertible and their ranges cover the glued manifold. Since `inl` and `inr` are local
diffeomorphisms, a vector field on the glued manifold is `C^m` exactly when its two pull-backs
are, and, for a smooth two-form `α` and a `C¹` field `Z`, `Z` is a Liouville field of `α`
exactly when each pull-back of `Z` is a Liouville field of the pull-back of `α`, by the
invariance of the Lie derivative under local diffeomorphisms
(`IsLocalDiffeomorph.mlieDerivForm_mpullback_apply_eq_iff`). In particular the glued field of two
Liouville fields of forms that glue is a Liouville field of the glued form.

## Main definitions

* `SymplecticGeometry.GluedAlong.gluedVectorField`: the vector field glued from fields on `M₁`
  and `M₂`.

## Main results

* `SymplecticGeometry.GluedAlong.gluedVectorField_inl`, `gluedVectorField_inr`: the values of
  the glued field, which is related to the two fields by `inl` and `inr`.
* `SymplecticGeometry.GluedAlong.mpullback_inl_gluedVectorField`,
  `mpullback_inr_gluedVectorField`, `eq_gluedVectorField_iff`: the glued field is the unique
  field with the given pull-backs.
* `SymplecticGeometry.GluedAlong.contMDiff_iff_contMDiff_mpullback`,
  `contMDiff_gluedVectorField_iff`: a field on the glued manifold is `C^m` exactly when its
  pull-backs are, and the glued field exactly when both fields are.
* `SymplecticGeometry.GluedAlong.isLiouvilleVectorField_iff_isLiouvilleVectorField_mpullback`,
  `isLiouvilleVectorField_gluedVectorField_iff`: the same for Liouville fields of a two-form,
  and of the glued form.

The proof that the glued field pulls back to `X₂` by `inr` follows that of
`GluedAlong.mpullback_inr_glue` for forms, and the smoothness of the glued field is Tau Ceti's
`IsLocalDiffeomorphAt.contMDiffAt_of_related`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 8 (vector fields and related vector fields).
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SymplecticGeometry

namespace GluedAlong

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace H M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₁] [IsManifold I ∞ M₂]
  {U₁ : Opens M₁} {U₂ : Opens M₂} (φ : U₁ ≃ₘ^∞⟮I, I⟯ U₂)

/-- Two vector fields on the glued manifold with the same pull-backs by `inl` and by `inr` are
equal. -/
theorem vectorField_ext {V W : Π z : GluedAlong φ.toHomeomorph, TangentSpace I z}
    (h₁ : VectorField.mpullback I I (inl φ.toHomeomorph) V =
      VectorField.mpullback I I (inl φ.toHomeomorph) W)
    (h₂ : VectorField.mpullback I I (inr φ.toHomeomorph) V =
      VectorField.mpullback I I (inr φ.toHomeomorph) W) :
    V = W := by
  funext z
  rcases exists_inl_or_exists_inr φ.toHomeomorph z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [← VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inl φ x).isInvertible_mfderiv (by simp)) V, congrFun h₁ x,
      VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inl φ x).isInvertible_mfderiv (by simp))]
  · rw [← VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inr φ y).isInvertible_mfderiv (by simp)) V, congrFun h₂ y,
      VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inr φ y).isInvertible_mfderiv (by simp))]

open Classical in
/-- **Gluing vector fields.** The vector field on `GluedAlong φ.toHomeomorph` glued from vector
fields `X₁` on `M₁` and `X₂` on `M₂`: at `inl x` the image of `X₁ x` under the differential of
`inl`, and at the other points, which are of the form `inr y`, the image of `X₂ y` under the
differential of `inr`. When the fields correspond on the overlaps,
`φ^*(X₂|U₂) = X₁|U₁`, it is the only field whose pull-backs by `inl` and `inr` are `X₁` and
`X₂` (`eq_gluedVectorField_iff`). -/
def gluedVectorField (X₁ : Π x : M₁, TangentSpace I x) (X₂ : Π y : M₂, TangentSpace I y) :
    Π z : GluedAlong φ.toHomeomorph, TangentSpace I z := fun z ↦
  if hz : ∃ x, inl φ.toHomeomorph x = z then
    tangentSpaceCast I (inl φ.toHomeomorph hz.choose) z
      (mfderiv I I (inl φ.toHomeomorph) hz.choose (X₁ hz.choose))
  else if hz' : ∃ y, inr φ.toHomeomorph y = z then
    tangentSpaceCast I (inr φ.toHomeomorph hz'.choose) z
      (mfderiv I I (inr φ.toHomeomorph) hz'.choose (X₂ hz'.choose))
  else 0

variable {φ} {X₁ : Π x : M₁, TangentSpace I x} {X₂ : Π y : M₂, TangentSpace I y}

omit [IsManifold I ∞ M₁] [IsManifold I ∞ M₂] in
/-- At `inl x`, the glued field is the image of `X₁ x` under the differential of `inl`. -/
@[simp]
theorem gluedVectorField_inl (x : M₁) :
    gluedVectorField φ X₁ X₂ (inl φ.toHomeomorph x) =
      mfderiv I I (inl φ.toHomeomorph) x (X₁ x) := by
  have hz : ∃ x', inl φ.toHomeomorph x' = inl φ.toHomeomorph x := ⟨x, rfl⟩
  rw [gluedVectorField, dite_eq_left hz, inl_injective φ.toHomeomorph hz.choose_spec,
    tangentSpaceCast_self]

/-- If the fields correspond on the overlap, `φ^*(X₂|U₂) = X₁|U₁`, then at `inr y` the glued
field is the image of `X₂ y` under the differential of `inr`. -/
theorem gluedVectorField_inr
    (hX : VectorField.mpullback I I φ (VectorField.mpullback I I Subtype.val X₂) =
      VectorField.mpullback I I Subtype.val X₁) (y : M₂) :
    gluedVectorField φ X₁ X₂ (inr φ.toHomeomorph y) =
      mfderiv I I (inr φ.toHomeomorph) y (X₂ y) := by
  by_cases hz : ∃ x, inl φ.toHomeomorph x = inr φ.toHomeomorph y
  · obtain ⟨x, hx⟩ := hz
    obtain ⟨hxU, rfl⟩ := (inl_eq_inr_diffeomorph_iff φ).1 hx
    set u : U₁ := ⟨x, hxU⟩
    rw [← hx, gluedVectorField_inl]
    have hd₁ : MDifferentiable I I (Subtype.val : U₁ → M₁) := mdifferentiable_subtypeVal
    have hd₂ : MDifferentiable I I (Subtype.val : U₂ → M₂) := mdifferentiable_subtypeVal
    have hφd : MDifferentiable I I φ := φ.contMDiff.mdifferentiable (by simp)
    have hinl : MDifferentiable I I (inl φ.toHomeomorph) :=
      (isLocalDiffeomorph_inl φ).mdifferentiable (by simp)
    have hinr : MDifferentiable I I (inr φ.toHomeomorph) :=
      (isLocalDiffeomorph_inr φ).mdifferentiable (by simp)
    have hcomp : (inr φ.toHomeomorph ∘ Subtype.val) ∘ φ = inl φ.toHomeomorph ∘ Subtype.val := by
      funext v; exact inr_diffeomorph_apply φ v
    have hφu : mfderiv I I φ u (VectorField.mpullback I I Subtype.val X₁ u) =
        VectorField.mpullback I I Subtype.val X₂ (φ u) := by
      rw [← hX]
      exact VectorField.mfderiv_apply_mpullback (φ.isInvertible_mfderiv (x := u) (by simp)) _
    have key := mfderiv_comp_apply u (hinr.comp hd₂ (φ u)) (hφd u)
      (VectorField.mpullback I I Subtype.val X₁ u)
    rw [hcomp, mfderiv_comp_apply u (hinl _) (hd₁ u), hφu,
      mfderiv_comp_apply (φ u) (hinr _) (hd₂ _),
      VectorField.mfderiv_subtypeVal_mpullback_subtypeVal,
      VectorField.mfderiv_subtypeVal_mpullback_subtypeVal] at key
    exact key
  · have hz' : ∃ y', inr φ.toHomeomorph y' = inr φ.toHomeomorph y := ⟨y, rfl⟩
    rw [gluedVectorField, dite_eq_right hz, dite_eq_left hz',
      inr_injective φ.toHomeomorph hz'.choose_spec, tangentSpaceCast_self]

/-- The glued field pulls back by `inl` to the field on `M₁`. -/
@[simp]
theorem mpullback_inl_gluedVectorField :
    VectorField.mpullback I I (inl φ.toHomeomorph) (gluedVectorField φ X₁ X₂) = X₁ :=
  funext fun x ↦ (VectorField.mpullback_apply_eq_iff
    ((isLocalDiffeomorph_inl φ x).isInvertible_mfderiv (by simp)) _ _).2
      (gluedVectorField_inl x).symm

/-- If the fields correspond on the overlap, `φ^*(X₂|U₂) = X₁|U₁`, the glued field pulls back by
`inr` to the field on `M₂`. -/
theorem mpullback_inr_gluedVectorField
    (hX : VectorField.mpullback I I φ (VectorField.mpullback I I Subtype.val X₂) =
      VectorField.mpullback I I Subtype.val X₁) :
    VectorField.mpullback I I (inr φ.toHomeomorph) (gluedVectorField φ X₁ X₂) = X₂ :=
  funext fun y ↦ (VectorField.mpullback_apply_eq_iff
    ((isLocalDiffeomorph_inr φ y).isInvertible_mfderiv (by simp)) _ _).2
      (gluedVectorField_inr hX y).symm

/-- If the fields correspond on the overlap, `φ^*(X₂|U₂) = X₁|U₁`, the glued field is the only
vector field on `GluedAlong φ.toHomeomorph` whose pull-backs by `inl` and `inr` are the fields on
`M₁` and `M₂`. -/
theorem eq_gluedVectorField_iff
    (hX : VectorField.mpullback I I φ (VectorField.mpullback I I Subtype.val X₂) =
      VectorField.mpullback I I Subtype.val X₁)
    {V : Π z : GluedAlong φ.toHomeomorph, TangentSpace I z} :
    V = gluedVectorField φ X₁ X₂ ↔
      VectorField.mpullback I I (inl φ.toHomeomorph) V = X₁ ∧
        VectorField.mpullback I I (inr φ.toHomeomorph) V = X₂ := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ vectorField_ext φ ?_ ?_⟩
  · rintro rfl
    exact ⟨mpullback_inl_gluedVectorField, mpullback_inr_gluedVectorField hX⟩
  · rw [h₁, mpullback_inl_gluedVectorField]
  · rw [h₂, mpullback_inr_gluedVectorField hX]

section Smooth

variable [CompleteSpace E] {m : ℕ∞ω}

variable (φ) in
/-- For `m + 1 ≤ ∞`, a vector field on the glued manifold is `C^m` exactly when its pull-backs
by `inl` and `inr` are. -/
theorem contMDiff_iff_contMDiff_mpullback (hm : m + 1 ≤ ∞)
    {V : Π z : GluedAlong φ.toHomeomorph, TangentSpace I z} :
    ContMDiff I I.tangent m (T% V) ↔
      ContMDiff I I.tangent m (T% (VectorField.mpullback I I (inl φ.toHomeomorph) V)) ∧
        ContMDiff I I.tangent m (T% (VectorField.mpullback I I (inr φ.toHomeomorph) V)) := by
  refine ⟨fun h ↦ ⟨(isLocalDiffeomorph_inl φ).contMDiff_mpullback h hm,
    (isLocalDiffeomorph_inr φ).contMDiff_mpullback h hm⟩, fun ⟨h₁, h₂⟩ z ↦ ?_⟩
  rcases exists_inl_or_exists_inr φ.toHomeomorph z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (isLocalDiffeomorph_inl φ x).contMDiffAt_of_related hm (h₁ x)
      (.of_forall fun x' ↦ VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inl φ x').isInvertible_mfderiv (by simp)) V)
  · exact (isLocalDiffeomorph_inr φ y).contMDiffAt_of_related hm (h₂ y)
      (.of_forall fun y' ↦ VectorField.mfderiv_apply_mpullback
        ((isLocalDiffeomorph_inr φ y').isInvertible_mfderiv (by simp)) V)

/-- For `m + 1 ≤ ∞`, if the fields correspond on the overlap, `φ^*(X₂|U₂) = X₁|U₁`, the glued
field is `C^m` exactly when the fields on `M₁` and `M₂` are. -/
theorem contMDiff_gluedVectorField_iff (hm : m + 1 ≤ ∞)
    (hX : VectorField.mpullback I I φ (VectorField.mpullback I I Subtype.val X₂) =
      VectorField.mpullback I I Subtype.val X₁) :
    ContMDiff I I.tangent m (T% (gluedVectorField φ X₁ X₂)) ↔
      ContMDiff I I.tangent m (T% X₁) ∧ ContMDiff I I.tangent m (T% X₂) := by
  rw [contMDiff_iff_contMDiff_mpullback φ hm, mpullback_inl_gluedVectorField,
    mpullback_inr_gluedVectorField hX]

end Smooth

section Liouville

variable [CompleteSpace E]

variable (φ) in
/-- A `C¹` vector field `Z` on the glued manifold is a Liouville field of a smooth two-form `α`
exactly when its pull-backs by `inl` and `inr` are Liouville fields of the pull-backs of `α`. -/
theorem isLiouvilleVectorField_iff_isLiouvilleVectorField_mpullback
    {α : SmoothTwoForm I (GluedAlong φ.toHomeomorph)}
    {Z : Π z : GluedAlong φ.toHomeomorph, TangentSpace I z}
    (hZ : ContMDiff I I.tangent 1 (T% Z)) :
    IsLiouvilleVectorField α.val Z ↔
      IsLiouvilleVectorField
          (SmoothForm.mpullback (inl φ.toHomeomorph) (isLocalDiffeomorph_inl φ).contMDiff α).val
          (VectorField.mpullback I I (inl φ.toHomeomorph) Z) ∧
        IsLiouvilleVectorField
          (SmoothForm.mpullback (inr φ.toHomeomorph) (isLocalDiffeomorph_inr φ).contMDiff α).val
          (VectorField.mpullback I I (inr φ.toHomeomorph) Z) := by
  simp only [isLiouvilleVectorField_iff, funext_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ((isLocalDiffeomorph_inl φ).mlieDerivForm_mpullback_apply_eq_iff
    (hZ _)).2 (h _), fun y ↦ ((isLocalDiffeomorph_inr φ).mlieDerivForm_mpullback_apply_eq_iff
    (hZ _)).2 (h _)⟩, fun ⟨h₁, h₂⟩ z ↦ ?_⟩
  rcases exists_inl_or_exists_inr φ.toHomeomorph z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ((isLocalDiffeomorph_inl φ).mlieDerivForm_mpullback_apply_eq_iff (hZ _)).1 (h₁ x)
  · exact ((isLocalDiffeomorph_inr φ).mlieDerivForm_mpullback_apply_eq_iff (hZ _)).1 (h₂ y)

variable {σ₁ : SmoothTwoForm I M₁} {σ₂ : SmoothTwoForm I M₂}
  {hσ : SmoothForm.mpullback φ φ.contMDiff
      (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ₂) =
    SmoothForm.mpullback Subtype.val contMDiff_subtypeVal σ₁}

/-- Let the two-forms `σ₁`, `σ₂` and the `C¹` vector fields `X₁`, `X₂` correspond on the
overlap. The glued field is a Liouville field of the glued form exactly when `X₁` is a Liouville
field of `σ₁` and `X₂` one of `σ₂`. -/
theorem isLiouvilleVectorField_gluedVectorField_iff
    (hX₁ : ContMDiff I I.tangent 1 (T% X₁)) (hX₂ : ContMDiff I I.tangent 1 (T% X₂))
    (hX : VectorField.mpullback I I φ (VectorField.mpullback I I Subtype.val X₂) =
      VectorField.mpullback I I Subtype.val X₁) :
    IsLiouvilleVectorField (gluedForm φ σ₁ σ₂ hσ).val (gluedVectorField φ X₁ X₂) ↔
      IsLiouvilleVectorField σ₁.val X₁ ∧ IsLiouvilleVectorField σ₂.val X₂ := by
  rw [isLiouvilleVectorField_iff_isLiouvilleVectorField_mpullback φ
      ((contMDiff_gluedVectorField_iff (by simp) hX).2 ⟨hX₁, hX₂⟩),
    mpullback_inl_gluedForm, mpullback_inr_gluedForm, mpullback_inl_gluedVectorField,
    mpullback_inr_gluedVectorField hX]

end Liouville

end GluedAlong

end SymplecticGeometry
