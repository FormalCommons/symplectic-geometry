/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Symplectic.Moser.Field
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Liouville field of a one-form

For a smooth one-form `α`, the vector field `α.liouvilleField` is `x ↦ ((dα)♭_x)⁻¹ α_x`: the
inverse of the flat map of `dα` at `x`, applied to the covector `α_x`. Where that flat map is
invertible, it is the only vector `X` with `ι_X dα = α` at `x`; elsewhere it is `0`, the value
of `ContinuousLinearMap.inverse` at a map that is not invertible. Defining it pointwise, as Tau
Ceti's `TauCeti.SmoothTwoForm.hamiltonianVectorField`, lets it be used where `dα` is
nondegenerate only near a point; where `dα` is nondegenerate everywhere it is the field that Tau
Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` assigns to `α`.

When `dα` is nondegenerate, the field is smooth and a Liouville field of `dα`, since
`ι_X dα = α` and so `L_X dα = d ι_X dα = dα` (Tau Ceti's
`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`).

## Main declarations

* `TauCeti.SmoothForm.liouvilleField`: the field `((dα)♭)⁻¹ α`, with
  `TauCeti.SmoothForm.liouvilleField_def`.
* `TauCeti.SmoothForm.liouvilleField_smul`: scaling `α` by a nonzero constant leaves its field
  unchanged.
* `TauCeti.SmoothForm.eval₂_liouvilleField` and `TauCeti.SmoothForm.liouvilleField_eq_iff`: at a
  point where the flat map of `dα` is invertible, `dα(X, w) = α(w)` for every `w`, and `X` is the
  only vector with this property. `TauCeti.SmoothForm.bilinFormAt_mextDerivₗ_liouvilleField`
  states the first through the bilinear form of `dα` at the point.
* `TauCeti.SmoothForm.interior_liouvilleField_apply`: `ι_X dα = α` at such a point.
* `TauCeti.SmoothForm.contMDiffAt_liouvilleField`: the field is smooth at such a point.
* `TauCeti.SmoothForm.isInvertible_flat_mextDerivₗ_mpullback_iff` and
  `TauCeti.SmoothForm.mfderiv_liouvilleField_mpullback`: along a smooth map `f` whose
  differential at `x` is invertible, such as a diffeomorphism or a local diffeomorphism at `x`,
  the flat map of `d (f^* α)` is invertible at `x` exactly when that of `dα` is invertible at
  `f x`, and then `d_x f` sends the field of `f^* α` at `x` to the field of `α` at `f x`. The
  second follows from `TauCeti.SmoothForm.liouvilleField_eq_iff`, since `d` commutes with the
  pull-back (Tau Ceti's `TauCeti.SmoothForm.mextDerivₗ_mpullback`). In the form of
  `TauCeti.SmoothForm.liouvilleField_mpullback_apply`, the field of `f^* α` at `x` is the
  pull-back `VectorField.mpullback` of the field of `α`.
* `SymplecticGeometry.IsSmoothFamily.contMDiffAt_liouvilleField`: for a smooth family `α` of
  one-forms over a manifold `N`, the map `(t, x) ↦ (α t).liouvilleField x` is smooth at each
  point where the flat map of `d (α t)` at `x` is invertible, since it is the Moser field, with
  cut-off `1`, of the forms on `N × M` whose slices are `d (α t)` and `-α t`
  (`SymplecticGeometry.contMDiffAt_moserField`).
* `TauCeti.SmoothForm.liouvilleField_eq_interiorEquiv_symm`,
  `TauCeti.SmoothForm.interior_liouvilleField`, `TauCeti.SmoothForm.contMDiff_liouvilleField`
  and `TauCeti.SmoothForm.isLiouvilleVectorField_liouvilleField`: for `dα` nondegenerate, the
  field is Tau Ceti's `interiorEquiv.symm α`, `ι_X dα = α`, and the field is smooth and a
  Liouville field of `dα`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 11
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (α : SmoothForm I M ℝ 1)

/-- The **Liouville field of a one-form** `α`: the vector field `X = ((dα)♭)⁻¹ α`. Where the flat
map of `dα` is invertible, `X` is the vector with `ι_X dα = α`; elsewhere it is `0`. -/
def liouvilleField (x : M) : TangentSpace I x :=
  (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).inverse (degreeOneEquiv α x)

/-- The Liouville field of `α` unfolds as the inverse flat map of `dα` applied to `α`. -/
theorem liouvilleField_def (x : M) :
    α.liouvilleField x = (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).inverse (degreeOneEquiv α x) :=
  (rfl)

variable {α}

/-- **The Liouville field is unchanged by scaling.** For `c ≠ 0`, the one-forms `c • α` and `α`
have the same Liouville field: `d(c • α) = c • dα`, and the factor `c` cancels. -/
@[simp]
theorem liouvilleField_smul {c : ℝ} (hc : c ≠ 0) : (c • α).liouvilleField = α.liouvilleField := by
  funext x
  rw [liouvilleField_def, liouvilleField_def, map_smul, SmoothTwoForm.flat_smul,
    ContinuousLinearMap.inverse_smul, map_smul, smul_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, inv_smul_smul₀ hc]

/-- At a point where the flat map of `dα` is invertible, `dα(X, w) = α(w)` for the Liouville
field `X` of `α`. -/
theorem eval₂_liouvilleField {x : M} (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).IsInvertible)
    (w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (mextDerivₗ I 1 α) x (α.liouvilleField x) w = α.val x ![w] := by
  rw [liouvilleField_def, SmoothTwoForm.eval₂_flat_inverse_apply hx,
    degreeOneEquiv_apply_apply_vec]

/-- At a point `x` where the flat map of `dα` is invertible, the bilinear form of `dα` at `x`
satisfies `dα(X, w) = α(w)` for the Liouville field `X` of `α`. -/
theorem bilinFormAt_mextDerivₗ_liouvilleField {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).IsInvertible) (w : TangentSpace I x) :
    (mextDerivₗ I 1 α).bilinFormAt x (α.liouvilleField x) w = α.val x ![w] := by
  rw [bilinFormAt_apply, eval₂_liouvilleField hx]

/-- At a point where the flat map of `dα` is invertible, the Liouville field of `α` is the only
vector `v` with `dα(v, w) = α(w)` for every `w`. -/
theorem liouvilleField_eq_iff {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).IsInvertible) {v : TangentSpace I x} :
    α.liouvilleField x = v ↔
      ∀ w, SmoothBundleForm.eval₂ (mextDerivₗ I 1 α) x v w = α.val x ![w] := by
  simp only [liouvilleField_def, SmoothTwoForm.flat_inverse_apply_eq_iff hx,
    degreeOneEquiv_apply_apply_vec]

/-- **The contraction identity at a point.** Where the flat map of `dα` is invertible at `x`,
the Liouville field `X` of `α` satisfies `ι_X dα = α` at `x`. -/
theorem interior_liouvilleField_apply {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).IsInvertible) :
    RoughForm.interior α.liouvilleField (mextDerivₗ I 1 α).val x = α.val x := by
  ext v
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  rw [RoughForm.interior_apply, hv, ← SmoothBundleForm.eval₂_apply, eval₂_liouvilleField hx]

/-- **The Liouville field is smooth where `dα` is nondegenerate.** If the flat map of `dα` is
invertible at `x`, the Liouville field of `α` is smooth at `x`, as a map into the tangent
bundle. -/
theorem contMDiffAt_liouvilleField [CompleteSpace E] {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x).IsInvertible) :
    ContMDiffAt I I.tangent ∞ (T% α.liouvilleField) x :=
  SmoothTwoForm.contMDiffAt_sectionAlong_flat_inverse_apply (b := id)
    (σ := fun _ : M ↦ mextDerivₗ I 1 α) (SmoothForm.contMDiff _).contMDiffAt hx
    (contMDiff_degreeOneEquiv_comp α contMDiff_id x)

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : M → M'} {x : M}

/-- Along a smooth map `f` whose differential at `x` is invertible, the flat map of `d (f^* α)`
is invertible at `x` exactly when the flat map of `dα` is invertible at `f x`. -/
theorem isInvertible_flat_mextDerivₗ_mpullback_iff (hf : ContMDiff I I' ∞ f)
    (hdf : (mfderiv I I' f x).IsInvertible) (α : SmoothForm I' M' ℝ 1) :
    (SmoothTwoForm.flat (mextDerivₗ I 1 (mpullback f hf α)) x).IsInvertible ↔
      (SmoothTwoForm.flat (mextDerivₗ I' 1 α) (f x)).IsInvertible := by
  rw [mextDerivₗ_mpullback]
  exact SmoothTwoForm.isInvertible_flat_mpullback_iff hf hdf _

/-- **The Liouville field of a pulled-back one-form.** Let `f` be a smooth map whose differential
at `x` is invertible, and `α` a one-form such that the flat map of `dα` is invertible at `f x`.
Then `d_x f` sends the Liouville field of `f^* α` at `x` to the Liouville field of `α` at
`f x`. -/
theorem mfderiv_liouvilleField_mpullback (hf : ContMDiff I I' ∞ f)
    (hdf : (mfderiv I I' f x).IsInvertible) {α : SmoothForm I' M' ℝ 1}
    (hα : (SmoothTwoForm.flat (mextDerivₗ I' 1 α) (f x)).IsInvertible) :
    mfderiv I I' f x ((mpullback f hf α).liouvilleField x) = α.liouvilleField (f x) := by
  have hα' := (isInvertible_flat_mextDerivₗ_mpullback_iff hf hdf α).2 hα
  refine ((liouvilleField_eq_iff hα).2 fun w ↦ ?_).symm
  obtain ⟨u, rfl⟩ := hdf.surjective w
  rw [← eval₂_mpullback f hf, ← mextDerivₗ_mpullback f hf, eval₂_liouvilleField hα',
    mpullback_apply_one]

/-- **The Liouville field of a pulled-back one-form is the pulled-back field.** Let `f` be a
smooth map whose differential at `x` is invertible, and `α` a one-form such that the flat map of
`dα` is invertible at `f x`. Then the Liouville field of `f^* α` at `x` is the pull-back along
`f` of the Liouville field of `α`, that is, `(d_x f)⁻¹` applied to its value at `f x`. -/
theorem liouvilleField_mpullback_apply (hf : ContMDiff I I' ∞ f)
    (hdf : (mfderiv I I' f x).IsInvertible) {α : SmoothForm I' M' ℝ 1}
    (hα : (SmoothTwoForm.flat (mextDerivₗ I' 1 α) (f x)).IsInvertible) :
    (mpullback f hf α).liouvilleField x = VectorField.mpullback I I' f α.liouvilleField x := by
  rw [VectorField.mpullback_apply, eq_comm, hdf.inverse_apply_eq,
    mfderiv_liouvilleField_mpullback hf hdf hα]

end Pullback

variable [FiniteDimensional ℝ E]

/-- Where `dα` is nondegenerate, the Liouville field of `α` is the vector field that Tau Ceti's
contraction equivalence `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` assigns to `α`. -/
theorem liouvilleField_eq_interiorEquiv_symm
    (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 α)) :
    α.liouvilleField = ⇑(hα.interiorEquiv.symm α) :=
  funext fun x ↦ by
    rw [liouvilleField_def, SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply]

/-- Where `dα` is nondegenerate, the Liouville field `X` of `α` satisfies `ι_X dα = α`. -/
theorem interior_liouvilleField (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 α)) :
    RoughForm.interior α.liouvilleField (mextDerivₗ I 1 α).val = α.val := by
  rw [liouvilleField_eq_interiorEquiv_symm hα,
    SmoothTwoForm.IsNondegenerate.interior_interiorEquiv_symm]

/-- Where `dα` is nondegenerate, the Liouville field of `α` is smooth. -/
theorem contMDiff_liouvilleField (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 α)) :
    ContMDiff I I.tangent ∞ (T% α.liouvilleField) := by
  rw [liouvilleField_eq_interiorEquiv_symm hα]
  exact ContMDiffSection.contMDiff _

/-- **The Liouville field of `α` is a Liouville field of `dα`** when `dα` is nondegenerate:
`L_X dα = dα`. -/
theorem isLiouvilleVectorField_liouvilleField
    (hα : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 α)) :
    IsLiouvilleVectorField (mextDerivₗ I 1 α).val α.liouvilleField := by
  rw [mextDerivₗ_apply]
  refine isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((contMDiff_liouvilleField hα).mdifferentiable (by simp)) ?_
  rw [← mextDerivₗ_apply, interior_liouvilleField hα]

end TauCeti.SmoothForm

namespace SymplecticGeometry

open TauCeti

variable {E H M EN HN N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **Joint smoothness of the Liouville fields of a smooth family.** For a smooth family `α` of
one-forms on `M` over `N`, the map `(t, x) ↦ (α t).liouvilleField x`, into the tangent bundle,
is smooth at each point `(t, x)` of `N × M` where the flat map of `d (α t)` at `x` is
invertible. -/
theorem IsSmoothFamily.contMDiffAt_liouvilleField {α : N → SmoothForm I M ℝ 1}
    (hα : IsSmoothFamily J α) {p : N × M}
    (hp : (SmoothTwoForm.flat (mextDerivₗ I 1 (α p.1)) p.2).IsInvertible) :
    ContMDiffAt (J.prod I) I.tangent ∞
      (fun q : N × M ↦ (⟨q.2, (α q.1).liouvilleField q.2⟩ : TangentBundle I M)) p := by
  obtain ⟨β, hβ⟩ := isSmoothFamily_def.1 hα
  obtain ⟨σ, hσ⟩ := isSmoothFamily_def.1 hα.mextDeriv
  -- The field is the Moser field, with no cut-off, of the forms on `N × M` whose slices are
  -- the exterior derivatives of the forms of the family and the negatives of these forms.
  have h (q : N × M) : (α q.1).liouvilleField q.2 = moserField σ (-β) 1 q.1 q.2 := by
    rw [SmoothForm.liouvilleField_def, moserField_def, hσ]
    simp only [Pi.one_apply, map_neg, hβ, ContMDiffSection.coe_neg, Pi.neg_apply, neg_neg,
      one_smul]
  simp_rw [h]
  exact contMDiffAt_moserField σ (-β) contMDiffAt_const fun _ ↦ by rwa [hσ]

end SymplecticGeometry

end
