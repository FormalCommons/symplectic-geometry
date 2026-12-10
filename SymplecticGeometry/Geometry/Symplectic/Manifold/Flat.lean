/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Pullback

/-!
# Inverse flat maps of covector fields

For a two-form `σ` and a covector field `c` on `M`, the vector field `x ↦ (σ♭_x)⁻¹ (c x)`
contracts with `σ` to `c` at each point where the flat map `σ♭_x` is invertible, and it is
smooth at each point where `c` is smooth and `σ♭` is invertible. Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` gives this field for a one-form smooth on
all of `M` and a nondegenerate form; the lemmas here are pointwise, so they apply to covector
fields smooth only near a set, and to families of two-forms along a map.

## Main results

* `TauCeti.SmoothTwoForm.flat_smul`: the flat map of `c • σ` is `c` times that of `σ`.
* `TauCeti.SmoothTwoForm.interior_flat_inverse_apply`: `ι_{(σ♭)⁻¹ c} σ = c` at a point where
  `σ♭` is invertible, and
  `TauCeti.SmoothTwoForm.IsNondegenerate.interior_flat_inverse_evalL`, the identity of
  rough one-forms for a nondegenerate `σ`.
* `TauCeti.SmoothTwoForm.eq_zero_of_forall_val_apply_eq_zero`: at a point where `σ♭` is
  injective, the only vector `v` with `σ_x(v, ·) = 0` is `0`.
* `TauCeti.SmoothTwoForm.eval₂_flat_inverse_apply` and
  `TauCeti.SmoothTwoForm.flat_inverse_apply_eq_iff`: at a point where `σ♭` is invertible,
  `(σ♭)⁻¹ c` pairs in `σ` with each vector `v` to `c v`, and it is the only such vector.
* `TauCeti.SmoothTwoForm.exists_forall_val_apply_eq`: in finite dimensions, at a point where
  `σ` is nondegenerate, every covector is `σ_x(z, ·)` for some vector `z`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.eval₂_interiorEquiv_symm` and
  `TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply_eq_iff`: pointwise, the field
  that Tau Ceti's `interiorEquiv` assigns to a one-form `α` pairs in `σ` with each vector `v` to
  `α(v)`, and it is the only vector with that property.
* `TauCeti.SmoothTwoForm.contMDiffAt_sectionAlong_flat_inverse_apply`: the field `(σ♭)⁻¹ c`, for
  a family of two-forms along a map, is smooth where `c` and the forms are and the flat map is
  invertible. For a single two-form, Tau Ceti's `TauCeti.SmoothTwoForm.contMDiffAt_inverse_flat`
  gives the smoothness of `(σ♭)⁻¹` at such a point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.orthogonal_flat` and
  `TauCeti.SmoothTwoForm.Compatible.orthogonal_flatComp`: the orthogonal of a subspace for the
  bilinear form `σ♭_x` is its symplectic complement, and, for a compatible almost complex
  structure `J`, its orthogonal for `σ(J ·, ·)` is its orthogonal for the metric `σ(·, J ·)`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.ker_toLinearMap₁₂_flat_eq_bot`: for a nondegenerate
  `σ`, the bilinear form `σ♭_x` has kernel `0`.
* `TauCeti.SmoothTwoForm.Tames.flatComp_apply_self_eq_zero_iff`: if `σ` tames `J`, the form
  `σ(J ·, ·)` vanishes on the diagonal only at `0`.
* `TauCeti.SmoothTwoForm.contMDiff_flat_pullback` and
  `TauCeti.SmoothTwoForm.contMDiff_flatComp_pullback`: along a smooth map `f`, the forms
  `σ♭_{f q}` and `σ(C ·, ·)` at `f q` are smooth sections of the bundle of bilinear forms on
  the pull-back `f *ᵖ TM`.
* `TauCeti.SmoothTwoForm.flat_mpullback_apply` and
  `TauCeti.SmoothTwoForm.isInvertible_flat_mpullback_iff`: the flat map of `f^* σ` at `x` is
  that of `σ` at `f x` read through `d_x f`, so where `d_x f` is invertible, one is invertible
  exactly when the other is.

The smoothness lemma takes the argument by which Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.interiorEquiv` shows that its inverse is smooth
(`ContMDiffAt.clm_bundle_inverse`, then `ContMDiffAt.clm_bundle_apply`) and makes it
pointwise, for a family of two-forms along a map.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

section FlatInverse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- The flat map of a constant multiple of a two-form: `(c • σ)♭_x = c • σ♭_x`. -/
@[simp]
theorem flat_smul (c : ℝ) (σ : SmoothTwoForm I M) (x : M) : (c • σ).flat x = c • σ.flat x := by
  ext v w
  simp [SmoothBundleForm.eval₂_apply]

/-- At a point `x` where the flat map of `σ` is invertible, the vector field
`y ↦ (σ♭_y)⁻¹ (c y)` contracts with `σ` to the covector `c x`, read as a one-form:
`ι_{(σ♭)⁻¹ c} σ = c` at `x`. -/
theorem interior_flat_inverse_apply (σ : SmoothTwoForm I M)
    (c : (x : M) → TangentSpace I x →L[ℝ] ℝ) {x : M} (hx : (σ.flat x).IsInvertible) :
    RoughForm.interior (fun y ↦ (σ.flat y).inverse (c y)) σ.val x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (c x) := by
  rw [interior_apply_eq_ofSubsingleton_flat, hx.self_apply_inverse]

/-- At a point `x` where the flat map of `σ` is injective, the only tangent vector `v` with
`σ_x(v, w) = 0` for all `w` is `0`. -/
theorem eq_zero_of_forall_val_apply_eq_zero {x : M} (hx : Function.Injective (σ.flat x))
    {v : TangentSpace I x} (hv : ∀ w, σ.val x ![v, w] = 0) : v = 0 :=
  hx <| ContinuousLinearMap.ext fun w ↦ by
    rw [map_zero, zero_apply, flat_apply, SmoothBundleForm.eval₂_apply]
    exact hv w

/-- At a point `x` where the flat map of `σ` is invertible, the vector `(σ♭_x)⁻¹ c` pairs in `σ`
with each tangent vector `v` at `x` to `c v`: `σ_x((σ♭_x)⁻¹ c, v) = c v`. -/
theorem eval₂_flat_inverse_apply {x : M} (hx : (σ.flat x).IsInvertible)
    (c : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x ((σ.flat x).inverse c) v = c v := by
  rw [← flat_apply, hx.self_apply_inverse]

/-- At a point `x` where the flat map of `σ` is invertible, `(σ♭_x)⁻¹ c` is the unique tangent
vector `v` at `x` with `σ_x(v, w) = c w` for all `w`. -/
theorem flat_inverse_apply_eq_iff {x : M} (hx : (σ.flat x).IsInvertible)
    (c : TangentSpace I x →L[ℝ] ℝ) {v : TangentSpace I x} :
    (σ.flat x).inverse c = v ↔ ∀ w, SmoothBundleForm.eval₂ σ x v w = c w := by
  rw [hx.inverse_apply_eq, ContinuousLinearMap.ext_iff]
  simp only [flat_apply, eq_comm]

/-- For a nondegenerate two-form `σ` on a finite-dimensional manifold and a rough one-form `β`,
the vector field `x ↦ (σ♭_x)⁻¹ β_x`, with `β_x` the covector `β.evalL x`, contracts with `σ`
to `β`. -/
theorem IsNondegenerate.interior_flat_inverse_evalL [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (β : RoughForm I M ℝ 1) :
    RoughForm.interior (fun x ↦ (σ.flat x).inverse (β.evalL x)) σ.val = β :=
  funext fun x ↦ (interior_flat_inverse_apply σ _ (h.isInvertible_flat x)).trans
    (RoughForm.ofSubsingleton_evalL β x)

/-- On a finite-dimensional manifold, let `σ` be a two-form that is nondegenerate at `x`: the
only vector `v` with `σ_x(v, w) = 0` for all `w` is `0`. Then every covector `c` at `x` is
`σ_x(z, ·)` for some vector `z`. -/
theorem exists_forall_val_apply_eq [FiniteDimensional ℝ E] (σ : SmoothTwoForm I M) {x : M}
    (hσ : ∀ v : TangentSpace I x, (∀ w, σ.val x ![v, w] = 0) → v = 0)
    (c : TangentSpace I x →L[ℝ] ℝ) : ∃ z : TangentSpace I x, ∀ v, σ.val x ![z, v] = c v := by
  have hnd : (σ.bilinFormAt x).Nondegenerate :=
    (SmoothForm.isAlt_bilinFormAt σ x).isRefl.nondegenerate_iff_separatingLeft.2
      fun v hv ↦ hσ v fun w ↦ (SmoothBundleForm.eval₂_apply _ x v w).symm.trans
        ((SmoothForm.bilinFormAt_apply σ x v w).symm.trans (hv w))
  obtain ⟨z, hz⟩ := (isInvertible_flat_iff.2 hnd).surjective c
  exact ⟨z, fun v ↦ (SmoothBundleForm.eval₂_apply _ x z v).symm.trans
    ((flat_apply σ x z v).symm.trans (congrArg (fun L ↦ L v) hz))⟩

variable [CompleteSpace E]

/-- **Inverse flat maps along a smooth family of two-forms.** Let `σ m` be smooth two-forms on
`M` and `c m` covectors at `b m`, depending on `m ∈ N`, along a map `b : N → M`. If the values
`(σ m)_(b m)` and the covectors `c m` depend `C^n` on `m` at `m₀`, and the flat map of `σ m₀` at
`b m₀` is invertible, then the vectors `((σ m)♭_(b m))⁻¹ (c m)` depend `C^n` on `m` at `m₀`, as a
map into the tangent bundle. -/
theorem contMDiffAt_sectionAlong_flat_inverse_apply {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {n : WithTop ℕ∞} {b : N → M} {σ : N → SmoothTwoForm I M}
    {c : (m : N) → TangentSpace I (b m) →L[ℝ] ℝ} {m₀ : N}
    (hσ : ContMDiffAt J (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) (b m) ((σ m).val (b m)))
      m₀)
    (hinv : ((σ m₀).flat (b m₀)).IsInvertible)
    (hc : ContMDiffAt J (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (b m)
        (c m)) m₀) :
    ContMDiffAt J I.tangent n
      (fun m ↦ (⟨b m, ((σ m).flat (b m)).inverse (c m)⟩ : TangentBundle I M)) m₀ :=
  (ContMDiffAt.clm_bundle_inverse (x := m₀) (b := b) (E₁ := TangentSpace I)
    (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (ϕ := fun m ↦ (σ m).flat (b m))
    (contMDiffAt_sectionAlong_flat hσ) hinv).clm_bundle_apply hc

end FlatInverse

section InteriorEquiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- For a nondegenerate two-form `σ` and a smooth one-form `α`, the vector field
`X = (σ♭)⁻¹ α` pairs with every tangent vector `v` at `x` to `α_x(v)`: `σ_x(X x, v) = α_x(v)`. -/
theorem IsNondegenerate.eval₂_interiorEquiv_symm (h : σ.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (h.interiorEquiv.symm α x) v = α.val x ![v] := by
  rw [IsNondegenerate.interiorEquiv_symm_apply, eval₂_flat_inverse_apply (h.isInvertible_flat x),
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- For a nondegenerate two-form `σ` and a smooth one-form `α`, the value at `x` of the vector
field `(σ♭)⁻¹ α` is the unique vector `v` with `σ_x(v, w) = α_x(w)` for all `w`. -/
theorem IsNondegenerate.interiorEquiv_symm_apply_eq_iff (h : σ.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) {x : M} {v : TangentSpace I x} :
    h.interiorEquiv.symm α x = v ↔ ∀ w, SmoothBundleForm.eval₂ σ x v w = α.val x ![w] := by
  simp only [IsNondegenerate.interiorEquiv_symm_apply,
    flat_inverse_apply_eq_iff (h.isInvertible_flat x), SmoothForm.degreeOneEquiv_apply_apply_vec]

end InteriorEquiv

section Orthogonal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {Jc : SmoothAlmostComplexStructure I M}

/-- The orthogonal of a subspace for the flat map of a nondegenerate two-form is its symplectic
complement. -/
theorem IsNondegenerate.orthogonal_flat (hω : σ.IsNondegenerate) (x : M)
    (N : Submodule ℝ (TangentSpace I x)) :
    LinearMap.BilinForm.orthogonal (σ.flat x).toLinearMap₁₂ N =
      (hω.symplecticFormAt x).orthogonal N := by
  rw [SymplecticForm.orthogonal_def]
  congr 1
  ext v w
  simp

/-- The flat map of a nondegenerate two-form, as a bilinear form, has kernel `0`: the only vector
`v` with `σ_x(v, ·) = 0` is `0`. -/
theorem IsNondegenerate.ker_toLinearMap₁₂_flat_eq_bot (hω : σ.IsNondegenerate) (x : M) :
    LinearMap.ker (σ.flat x).toLinearMap₁₂ = ⊥ :=
  LinearMap.ker_eq_bot.mpr fun _ _ h ↦
    isNondegenerate_iff_injective_flat.mp hω x (ContinuousLinearMap.coe_injective h)

/-- For a compatible almost complex structure `J`, the orthogonal of a subspace for the forms
`σ(J ·, ·)` is its orthogonal for the metric `g = σ(·, J ·)`: by invariance, the two forms differ
by a sign. -/
theorem Compatible.orthogonal_flatComp (hc : σ.Compatible Jc) (x : M)
    (N : Submodule ℝ (TangentSpace I x)) :
    LinearMap.BilinForm.orthogonal (σ.flatComp Jc.toEndomorphism x).toLinearMap₁₂ N =
      ((hc.isNondegenerate.symplecticFormAt x).associatedBilinForm
        (Jc.almostComplexStructureAt x)).orthogonal N := by
  ext w
  simp only [LinearMap.BilinForm.mem_orthogonal_iff]
  refine forall₂_congr fun v _ ↦ ?_
  simp only [SymplecticForm.associatedBilinForm_apply, ContinuousLinearMap.toLinearMap₁₂_apply,
    flatComp_apply, ← neg_eq_zero (a := (hc.isNondegenerate.symplecticFormAt x) v _),
    ← (hc.compatibleAt x).invariant.apply_apply_eq_neg]
  simp

/-- If `σ` tames `J`, the bilinear form `σ(J ·, ·)` vanishes on the diagonal only at `0`, since
`σ(J u, u) = -σ(u, J u)`. -/
theorem Tames.flatComp_apply_self_eq_zero_iff (h : σ.Tames Jc) {x : M} {u : TangentSpace I x} :
    σ.flatComp Jc.toEndomorphism x u u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  by_contra hne
  have hp := tames_iff.1 h x u hne
  rw [flatComp_apply, ContinuousLinearMap.comp_apply, flat_apply, SmoothBundleForm.eval₂_swap,
    neg_eq_zero] at hu
  exact hp.ne' (by simpa using hu)

end Orthogonal

section Pullback

variable {E E' H H' M Q K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [FunLike K Q M] [ContinuousMapClass K Q M]

/-- Along a `C^∞` map `f`, the flat maps `v ↦ σ(v, ·)` of `σ` at the points `f q` form a smooth
section of the bundle of bilinear forms on the pull-back `f *ᵖ TM`. -/
theorem contMDiff_flat_pullback (σ : SmoothTwoForm I M) (f : K) (hf : ContMDiff J I ∞ f) :
    ContMDiff J (J.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun q ↦ ((f : Q → M) *ᵖ (TangentSpace I)) q →L[ℝ]
          ((f : Q → M) *ᵖ (TangentSpace I)) q →L[ℝ] ℝ) q (σ.flat (f q))) :=
  (Bundle.Pullback.contMDiff_bilinear_section_iff f hf _).mpr (σ.contMDiff_flat.comp hf)

/-- Along a `C^∞` map `f`, the forms `σ(C ·, ·)` at the points `f q`, for a smooth section `C` of
`End(TM)`, form a smooth section of the bundle of bilinear forms on the pull-back `f *ᵖ TM`. -/
theorem contMDiff_flatComp_pullback (σ : SmoothTwoForm I M)
    (C : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (f : K)
    (hf : ContMDiff J I ∞ f) :
    ContMDiff J (J.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun q ↦ ((f : Q → M) *ᵖ (TangentSpace I)) q →L[ℝ]
          ((f : Q → M) *ᵖ (TangentSpace I)) q →L[ℝ] ℝ) q (σ.flatComp C (f q))) :=
  (Bundle.Pullback.contMDiff_bilinear_section_iff f hf _).mpr
    ((σ.flatComp C).contMDiff.comp hf)

end Pullback

section MPullback

variable {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : M → M'}

/-- The flat map at `x` of the pull-back `f^* σ` of a two-form along a smooth map `f` is the flat
map of `σ` at `f x`, evaluated on the images of the vectors under `d_x f`. -/
theorem flat_mpullback_apply (hf : ContMDiff I I' ∞ f) (σ : SmoothTwoForm I' M') (x : M)
    (v w : TangentSpace I x) :
    flat (SmoothForm.mpullback f hf σ) x v w =
      σ.flat (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  rw [flat_apply, flat_apply, SmoothForm.eval₂_mpullback]

/-- Along a smooth map `f` whose differential at `x` is invertible, the flat map of the pull-back
`f^* σ` of a two-form is invertible at `x` exactly when the flat map of `σ` is invertible at
`f x`. -/
theorem isInvertible_flat_mpullback_iff (hf : ContMDiff I I' ∞ f) {x : M}
    (hdf : (mfderiv I I' f x).IsInvertible) (σ : SmoothTwoForm I' M') :
    (flat (SmoothForm.mpullback f hf σ) x).IsInvertible ↔ (σ.flat (f x)).IsInvertible := by
  obtain ⟨e, he⟩ := hdf
  -- The flat map of `f^* σ` is that of `σ`, conjugated by `d_x f` and its transpose.
  have h : flat (SmoothForm.mpullback f hf σ) x =
      ((e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm :
        (TangentSpace I' (f x) →L[ℝ] ℝ) →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L σ.flat (f x) ∘L
        (e : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) := by
    ext v w
    rw [flat_mpullback_apply]
    simp [← he]
  rw [h, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

end MPullback

end SmoothTwoForm

end TauCeti

end
