/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic

/-!
# The complex-linear extension of a real map from `ℝⁿ`

Let `F` be a complex normed space. A real-linear map `f : ℝⁿ → F` extends uniquely to a
complex-linear map `ℂⁿ → F`, namely `x + i y ↦ f x + i f y`, where `x + i y` is the splitting of a
point of `ℂⁿ` into its real and imaginary parts (Tau Ceti's
`TauCeti.complexEuclideanEquivRealProd`). This file defines this extension, as a real continuous
linear map in `f`, and gives its basic properties.

More generally, for a real normed space `W` with a real-linear endomorphism `J`, a real-linear map
`f : ℝⁿ → W` extends to `x + i y ↦ f x + J (f y)`. When `J² = -1` this takes multiplication by
`i` to `J`, so it is the extension adapted to an almost complex structure on `W`.

## Main definitions

* `ContinuousLinearMap.complexExtensionOf`: the map `f ↦ (x + i y ↦ f x + J (f y))` from
  `EuclideanSpace ℝ ι →L[ℝ] W` to `EuclideanSpace ℂ ι →L[ℝ] W`, for `J : W →L[ℝ] W`.
* `ContinuousLinearMap.complexExtension`: the map `f ↦ (x + i y ↦ f x + i f y)` from
  `EuclideanSpace ℝ ι →L[ℝ] F` to `EuclideanSpace ℂ ι →L[ℝ] F`, defined as `complexExtensionOf`
  along multiplication by `i`.

## Main results

* `ContinuousLinearMap.complexExtension_apply`: the formula `f x + i f y`.
* `ContinuousLinearMap.complexExtension_apply_smul`: the extension is complex linear.
* `ContinuousLinearMap.complexExtension_unique`: it is the only real-linear map that commutes
  with multiplication by `i` and agrees with `f` on the real points.
* `ContinuousLinearMap.complexExtension_injective`: the extension of an injective map whose image
  is totally real (Tau Ceti's `TauCeti.IsTotallyReal`) is injective.
* `ContinuousLinearMap.complexExtensionOf_apply_I_smul`: for `J² = -1`, the extension along `J`
  takes multiplication by `i` to `J`.
* `ContinuousLinearMap.complexExtensionOf_injective`: the extension along `J` of a map `f` with
  `J ∘ f` injective and image totally real for `J` is injective. Its proof reads the extension
  as the doubled frame `(f, J ∘ f)` (`ContinuousLinearMap.complexExtensionOf_eq_coprod_comp`),
  which is injective by `TauCeti.IsTotallyReal.injective_coprod`.
* `ContinuousMultilinearMap.eq_zero_of_map_update_I_smul`: a real-multilinear map on `ℂⁿ` that
  commutes with multiplication by `i` in each argument and vanishes on tuples of real points is
  zero.

Along the way, `TauCeti.complexEuclideanEquivRealProd_I_smul` and
`TauCeti.I_smul_complexEuclideanEquivRealProd_symm` say how multiplication by `i` acts on real
and imaginary parts. `EuclideanSpace.reCLM_apply`, `EuclideanSpace.imCLM_apply` and
`EuclideanSpace.ofRealCLM_apply` identify Tau Ceti's maps `EuclideanSpace.reCLM`,
`EuclideanSpace.imCLM` and `EuclideanSpace.ofRealCLM` with the components of
`TauCeti.complexEuclideanEquivRealProd` and of its inverse on `(x, 0)`, so that Tau Ceti's
`EuclideanSpace.norm_reCLM_le`, `EuclideanSpace.norm_imCLM_le` and
`EuclideanSpace.norm_ofRealCLM` bound the norms of the real and imaginary parts and give the norm
of the point `x + i 0`. `TauCeti.norm_complexEuclideanEquivRealProd_symm_zero_mk` gives the norm
of the point `0 + i y`. `TauCeti.norm_sub_complexEuclideanEquivRealProd_symm_fst_zero` gives
the distance `‖y‖` from `x + i y` to `x + i 0`, and
`TauCeti.norm_complexEuclideanEquivRealProd_symm_fst_zero_sub_le` says that `x + i 0` is at
least as close as `x + i y` to every real point. Finally
`TauCeti.complexEuclideanEquivRealProd_snd_eq_zero_iff` says that the
points with imaginary part `0` are those of Tau Ceti's `TauCeti.realSubspace`,
`TauCeti.complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero` that such a point is the
point `x + i 0` of its real part `x` (`EuclideanSpace.ofRealCLM_reCLM_of_imCLM_eq_zero` says
this with Tau Ceti's maps), and
`TauCeti.complexEuclideanEquivRealProd_sumEquivProd_symm_snd_eq_zero_iff` reads this through
`EuclideanSpace.sumEquivProd` as the vanishing of the imaginary parts of all coordinates, and
`TauCeti.infDist_realSubspace` that the distance from `x + i y` to `TauCeti.realSubspace` is
`‖y‖`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 (complexification
  of real vector spaces and of linear maps).
-/

public section

noncomputable section

open TauCeti

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- Tau Ceti's componentwise real part `EuclideanSpace.reCLM` is the first component of
`TauCeti.complexEuclideanEquivRealProd`. -/
theorem reCLM_apply (z : EuclideanSpace ℂ ι) :
    reCLM z = (complexEuclideanEquivRealProd ι z).1 := by
  ext i
  simp

/-- Tau Ceti's componentwise imaginary part `EuclideanSpace.imCLM` is the second component of
`TauCeti.complexEuclideanEquivRealProd`. -/
theorem imCLM_apply (z : EuclideanSpace ℂ ι) :
    imCLM z = (complexEuclideanEquivRealProd ι z).2 := by
  ext i
  simp

/-- Tau Ceti's embedding `EuclideanSpace.ofRealCLM` sends `x` to the point `x + i 0` of
`TauCeti.complexEuclideanEquivRealProd`. -/
theorem ofRealCLM_apply (x : EuclideanSpace ℝ ι) :
    ofRealCLM x = (complexEuclideanEquivRealProd ι).symm (x, 0) := by
  ext i
  simp

/-- A point of `ℂⁿ` with imaginary part `0` is the real point `ofRealCLM x` of its real part
`x`. -/
theorem ofRealCLM_reCLM_of_imCLM_eq_zero {z : EuclideanSpace ℂ ι} (hz : imCLM z = 0) :
    ofRealCLM (reCLM z) = z := by
  simpa [hz] using ofRealCLM_reCLM_add_I_smul z

end EuclideanSpace

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (ι) in
/-- The extension `x + i y ↦ f x + J (f y)` of a real-linear map `f : ℝⁿ → W` to `ℂⁿ`, for a
real-linear endomorphism `J` of the real normed space `W`, as a real continuous linear map in
`f`. Here `x` and `y` are the real and imaginary parts of a point of `ℂⁿ`. When `J² = -1` it
takes multiplication by `i` to `J` (`complexExtensionOf_apply_I_smul`), and for `J`
multiplication by `i` it is `complexExtension` (`complexExtension_def`). -/
def complexExtensionOf (J : W →L[ℝ] W) :
    (EuclideanSpace ℝ ι →L[ℝ] W) →L[ℝ] (EuclideanSpace ℂ ι →L[ℝ] W) :=
  precomp W EuclideanSpace.reCLM +
    (compL ℝ (EuclideanSpace ℂ ι) W W J).comp (precomp W EuclideanSpace.imCLM)

/-- The extension along `J` is precomposition with the real part `reCLM`, plus precomposition
with the imaginary part `imCLM` followed by `J`. -/
theorem complexExtensionOf_def (J : W →L[ℝ] W) :
    complexExtensionOf ι J = precomp W EuclideanSpace.reCLM +
      (compL ℝ (EuclideanSpace ℂ ι) W W J).comp (precomp W EuclideanSpace.imCLM) :=
  (rfl)

/-- The extension of `f` along `J` sends `z` to `f x + J (f y)`, where `(x, y)` are the real and
imaginary parts of `z`. -/
theorem complexExtensionOf_apply (J : W →L[ℝ] W) (f : EuclideanSpace ℝ ι →L[ℝ] W)
    (z : EuclideanSpace ℂ ι) :
    complexExtensionOf ι J f z = f (complexEuclideanEquivRealProd ι z).1 +
      J (f (complexEuclideanEquivRealProd ι z).2) := by
  simp [complexExtensionOf_def, EuclideanSpace.reCLM_apply, EuclideanSpace.imCLM_apply]

/-- The extension of `f` along `J` sends `x + i y` to `f x + J (f y)`. -/
@[simp]
theorem complexExtensionOf_apply_symm (J : W →L[ℝ] W) (f : EuclideanSpace ℝ ι →L[ℝ] W)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexExtensionOf ι J f ((complexEuclideanEquivRealProd ι).symm p) = f p.1 + J (f p.2) := by
  rw [complexExtensionOf_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- On the real points `x + i 0` of `ℂⁿ`, the extension of `f` along `J` is `f`. -/
theorem complexExtensionOf_apply_symm_real (J : W →L[ℝ] W) (f : EuclideanSpace ℝ ι →L[ℝ] W)
    (x : EuclideanSpace ℝ ι) :
    complexExtensionOf ι J f ((complexEuclideanEquivRealProd ι).symm (x, 0)) = f x := by
  simp

/-- The extension of `f` along `J` is the doubled frame `(x, y) ↦ f x + J (f y)` of Tau Ceti's
`TauCeti.bijective_coprod_iff_isMaximalTotallyReal_range`, read on the real and imaginary
parts. -/
theorem complexExtensionOf_eq_coprod_comp (J : W →L[ℝ] W) (f : EuclideanSpace ℝ ι →L[ℝ] W) :
    complexExtensionOf ι J f =
      (f.coprod (J.comp f)).comp (complexEuclideanEquivRealProd ι).toContinuousLinearMap := by
  ext z
  simp [complexExtensionOf_apply]

variable (ι F) in
/-- The complex-linear extension `x + i y ↦ f x + i f y` of a real-linear map `f : ℝⁿ → F` to
`ℂⁿ`, for a complex normed space `F`, as a real continuous linear map in `f`. Here `x` and `y`
are the real and imaginary parts of a point of `ℂⁿ`. It is the extension along multiplication by
`i` (`complexExtension_def`). -/
def complexExtension : (EuclideanSpace ℝ ι →L[ℝ] F) →L[ℝ] (EuclideanSpace ℂ ι →L[ℝ] F) :=
  complexExtensionOf ι (Complex.I • ContinuousLinearMap.id ℝ F)

variable (ι F) in
/-- The complex-linear extension is the extension along multiplication by `i`. -/
theorem complexExtension_def :
    complexExtension ι F = complexExtensionOf ι (Complex.I • ContinuousLinearMap.id ℝ F) :=
  (rfl)

/-- The complex-linear extension of `f` sends `z` to `f x + i f y`, where `(x, y)` are the real
and imaginary parts of `z`. -/
theorem complexExtension_apply (f : EuclideanSpace ℝ ι →L[ℝ] F) (z : EuclideanSpace ℂ ι) :
    complexExtension ι F f z = f (complexEuclideanEquivRealProd ι z).1 +
      Complex.I • f (complexEuclideanEquivRealProd ι z).2 := by
  simp [complexExtension_def, complexExtensionOf_apply]

/-- The complex-linear extension sends `x + i y` to `f x + i f y`. -/
@[simp]
theorem complexExtension_apply_symm (f : EuclideanSpace ℝ ι →L[ℝ] F)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexExtension ι F f ((complexEuclideanEquivRealProd ι).symm p) =
      f p.1 + Complex.I • f p.2 := by
  rw [complexExtension_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Multiplication by `i` on `ℂⁿ` sends `x + i y` to `-y + i x`. -/
theorem _root_.TauCeti.complexEuclideanEquivRealProd_I_smul (z : EuclideanSpace ℂ ι) :
    complexEuclideanEquivRealProd ι (Complex.I • z) =
      (-(complexEuclideanEquivRealProd ι z).2, (complexEuclideanEquivRealProd ι z).1) := by
  ext i <;> simp

/-- Multiplication by `i` on `ℂⁿ` sends `x + i y` to `-y + i x`. -/
theorem _root_.TauCeti.I_smul_complexEuclideanEquivRealProd_symm
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Complex.I • (complexEuclideanEquivRealProd ι).symm p =
      (complexEuclideanEquivRealProd ι).symm (-p.2, p.1) := by
  ext i
  simp
  linear_combination (↑(p.2.ofLp i) : ℂ) * Complex.I_sq

/-- The purely imaginary point `0 + i y` of `ℂⁿ` has the norm of `y`. -/
@[simp]
theorem _root_.TauCeti.norm_complexEuclideanEquivRealProd_symm_zero_mk
    (y : EuclideanSpace ℝ ι) : ‖(complexEuclideanEquivRealProd ι).symm (0, y)‖ = ‖y‖ := by
  have h := norm_complexEuclideanEquivRealProd_symm_sq (ι := ι) (0, y)
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- A point `x + i y` of `ℂⁿ` lies at distance `‖y‖` from the real point `x + i 0`. -/
theorem _root_.TauCeti.norm_sub_complexEuclideanEquivRealProd_symm_fst_zero
    (z : EuclideanSpace ℂ ι) :
    ‖z - (complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι z).1, 0)‖ =
      ‖(complexEuclideanEquivRealProd ι z).2‖ := by
  have h : z - (complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι z).1, 0) =
      (complexEuclideanEquivRealProd ι).symm (0, (complexEuclideanEquivRealProd ι z).2) :=
    (complexEuclideanEquivRealProd ι).injective (by ext <;> simp)
  rw [h, norm_complexEuclideanEquivRealProd_symm_zero_mk]

/-- Replacing a point `x + i y` of `ℂⁿ` by its real point `x + i 0` does not increase its
distance to a real point `k`. -/
theorem _root_.TauCeti.norm_complexEuclideanEquivRealProd_symm_fst_zero_sub_le
    (z : EuclideanSpace ℂ ι) {k : EuclideanSpace ℂ ι}
    (hk : (complexEuclideanEquivRealProd ι k).2 = 0) :
    ‖(complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι z).1, 0) - k‖ ≤
      ‖z - k‖ := by
  have h : (complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι z).1, 0) - k =
      (complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι (z - k)).1, 0) :=
    (complexEuclideanEquivRealProd ι).injective (by ext <;> simp [hk])
  rw [h, ← EuclideanSpace.ofRealCLM_apply, EuclideanSpace.norm_ofRealCLM,
    ← EuclideanSpace.reCLM_apply]
  exact EuclideanSpace.norm_reCLM_le _

/-- A point of `ℂⁿ` has imaginary part `0` exactly when it lies in the real subspace `ℝⁿ`. -/
theorem _root_.TauCeti.complexEuclideanEquivRealProd_snd_eq_zero_iff {z : EuclideanSpace ℂ ι} :
    (complexEuclideanEquivRealProd ι z).2 = 0 ↔ z ∈ realSubspace ι := by
  simp [PiLp.ext_iff]

/-- A point `z` of `ℂⁿ` with imaginary part `0` is the point `x + i 0` of its real part `x`. -/
theorem _root_.TauCeti.complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero
    {z : EuclideanSpace ℂ ι} (hz : (complexEuclideanEquivRealProd ι z).2 = 0) :
    (complexEuclideanEquivRealProd ι).symm ((complexEuclideanEquivRealProd ι z).1, 0) = z := by
  rw [← hz]
  simp

/-- The distance from a point `x + i y` of `ℂⁿ` to the real subspace `ℝⁿ` is `‖y‖`. -/
theorem _root_.TauCeti.infDist_realSubspace (z : EuclideanSpace ℂ ι) :
    Metric.infDist z (realSubspace ι : Set (EuclideanSpace ℂ ι)) =
      ‖(complexEuclideanEquivRealProd ι z).2‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, zero_mem _⟩).2 fun k hk ↦ ?_)
  · refine (Metric.infDist_le_dist_of_mem (complexEuclideanEquivRealProd_snd_eq_zero_iff.1
      (by simp : (complexEuclideanEquivRealProd ι ((complexEuclideanEquivRealProd ι).symm
        ((complexEuclideanEquivRealProd ι z).1, 0))).2 = 0))).trans_eq ?_
    rw [dist_eq_norm, norm_sub_complexEuclideanEquivRealProd_symm_fst_zero]
  · have hk : (complexEuclideanEquivRealProd ι k).2 = 0 :=
      complexEuclideanEquivRealProd_snd_eq_zero_iff.2 hk
    calc ‖(complexEuclideanEquivRealProd ι z).2‖
        = ‖(complexEuclideanEquivRealProd ι (z - k)).2‖ := by simp [hk]
      _ ≤ dist z k := by
        rw [dist_eq_norm, ← EuclideanSpace.imCLM_apply]
        exact EuclideanSpace.norm_imCLM_le _

/-- The point of `EuclideanSpace ℂ (ι ⊕ κ)` that corresponds to `p = (z, w)` has imaginary part
`0` exactly when all coordinates of `z` and of `w` are real. -/
theorem _root_.TauCeti.complexEuclideanEquivRealProd_sumEquivProd_symm_snd_eq_zero_iff
    {κ : Type*} [Fintype κ] {p : EuclideanSpace ℂ ι × EuclideanSpace ℂ κ} :
    (complexEuclideanEquivRealProd _ (EuclideanSpace.sumEquivProd.symm p)).2 = 0 ↔
      (∀ i, (p.1 i).im = 0) ∧ ∀ j, (p.2 j).im = 0 := by
  simp [PiLp.ext_iff]

/-- For `J` with `J² = -1`, the extension of `f` along `J` takes multiplication by `i` to `J`. -/
theorem complexExtensionOf_apply_I_smul {J : W →L[ℝ] W}
    (hJ : J.comp J = -ContinuousLinearMap.id ℝ W) (f : EuclideanSpace ℝ ι →L[ℝ] W)
    (z : EuclideanSpace ℂ ι) :
    complexExtensionOf ι J f (Complex.I • z) = J (complexExtensionOf ι J f z) := by
  have hJJ (v : W) : J (J v) = -v := by simpa using congr($hJ v)
  rw [complexExtensionOf_apply, complexExtensionOf_apply, complexEuclideanEquivRealProd_I_smul,
    map_add, hJJ, map_neg, add_comm]

/-- Let `f : ℝⁿ → W` be a real-linear map such that `J ∘ f` is injective, and whose image is
totally real for `J`, that is meets its image under `J` only in `0`. Then the extension of `f`
along `J` is injective. -/
theorem complexExtensionOf_injective {J : W →L[ℝ] W} {f : EuclideanSpace ℝ ι →L[ℝ] W}
    (hJf : Function.Injective (J.comp f))
    (hfR : IsTotallyReal J.toLinearMap (LinearMap.range f.toLinearMap)) :
    Function.Injective (complexExtensionOf ι J f) := by
  have h : ⇑(f.coprod (J.comp f)) = f.toLinearMap.coprod (J.toLinearMap ∘ₗ f.toLinearMap) := by
    ext p
    simp
  rw [complexExtensionOf_eq_coprod_comp, coe_comp, h]
  exact (hfR.injective_coprod hJf).comp (complexEuclideanEquivRealProd ι).injective

/-- The complex-linear extension of `f` commutes with multiplication by `i`. -/
theorem complexExtension_apply_I_smul (f : EuclideanSpace ℝ ι →L[ℝ] F)
    (z : EuclideanSpace ℂ ι) :
    complexExtension ι F f (Complex.I • z) = Complex.I • complexExtension ι F f z :=
  complexExtensionOf_apply_I_smul (by ext; simp [smul_smul]) f z

/-- The complex-linear extension of `f` is complex linear. -/
@[simp]
theorem complexExtension_apply_smul (f : EuclideanSpace ℝ ι →L[ℝ] F) (c : ℂ)
    (z : EuclideanSpace ℂ ι) :
    complexExtension ι F f (c • z) = c • complexExtension ι F f z :=
  (complexExtension ι F f).toLinearMap.map_smul_of_map_I_smul (complexExtension_apply_I_smul f) c z

/-- The complex-linear extension of `f` is the only real-linear map `ℂⁿ → F` that commutes with
multiplication by `i` and agrees with `f` on the real points `x + i 0`. -/
theorem complexExtension_unique (f : EuclideanSpace ℝ ι →L[ℝ] F)
    {g : EuclideanSpace ℂ ι →L[ℝ] F} (hg : ∀ z, g (Complex.I • z) = Complex.I • g z)
    (hgf : ∀ x, g ((complexEuclideanEquivRealProd ι).symm (x, 0)) = f x) :
    g = complexExtension ι F f := by
  ext z
  obtain ⟨p, rfl⟩ := (complexEuclideanEquivRealProd ι).symm.surjective z
  -- Split `x + i y` as `(x + i 0) + i (y + i 0)`.
  have hp : (complexEuclideanEquivRealProd ι).symm p =
      (complexEuclideanEquivRealProd ι).symm (p.1, 0) +
        Complex.I • (complexEuclideanEquivRealProd ι).symm (p.2, 0) := by
    apply (complexEuclideanEquivRealProd ι).injective
    simp [complexEuclideanEquivRealProd_I_smul]
  rw [complexExtension_apply_symm, hp, map_add, hg, hgf, hgf]

/-- The complex-linear extension of an injective real-linear map `f : ℝⁿ → F` whose image is
totally real, that is meets its image under multiplication by `i` only in `0`, is injective. -/
theorem complexExtension_injective {f : EuclideanSpace ℝ ι →L[ℝ] F}
    (hf : Function.Injective f)
    (hfR : IsTotallyReal ((LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ)
      (LinearMap.range f.toLinearMap)) :
    Function.Injective (complexExtension ι F f) :=
  complexExtensionOf_injective ((smul_right_injective F Complex.I_ne_zero).comp hf) hfR

end ContinuousLinearMap

namespace ContinuousMultilinearMap

variable {ι : Type*} [Fintype ι] {κ : Type*} [Finite κ] [DecidableEq κ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A real-multilinear map on `ℂⁿ` with values in a complex normed space that commutes with
multiplication by `i` in each argument, and vanishes when all its arguments are real points
`x + i 0`, is zero. This is the multilinear form of
`ContinuousLinearMap.complexExtension_unique`. -/
theorem eq_zero_of_map_update_I_smul
    {P : ContinuousMultilinearMap ℝ (fun _ : κ ↦ EuclideanSpace ℂ ι) F}
    (hI : ∀ m i v, P (Function.update m i (Complex.I • v)) =
      Complex.I • P (Function.update m i v))
    (hre : ∀ x : κ → EuclideanSpace ℝ ι,
      P (fun i ↦ (complexEuclideanEquivRealProd ι).symm (x i, 0)) = 0) :
    P = 0 := by
  have := Fintype.ofFinite κ
  set e := complexEuclideanEquivRealProd ι
  -- Induction on a set of arguments outside which all arguments are real.
  suffices h : ∀ S : Finset κ, ∀ m : κ → EuclideanSpace ℂ ι, (∀ i ∉ S, (e (m i)).2 = 0) →
      P m = 0 by
    ext m
    exact h Finset.univ m (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    have hm' : m = fun i ↦ e.symm ((e (m i)).1, 0) := by
      funext i
      rw [← hm i (Finset.notMem_empty i)]
      simp
    rw [hm', hre]
  | insert i S hi ih =>
    intro m hm
    -- In the argument `i`, `P` is complex linear and vanishes on the real points.
    have hg : P.toContinuousLinearMap m i = 0 := by
      refine (ContinuousLinearMap.complexExtension_unique 0 (hI m i) fun x ↦ ?_).trans
        (ContinuousLinearMap.complexExtension ι F).map_zero
      refine (P.toContinuousLinearMap_apply m i _).trans (ih _ fun j hj ↦ ?_)
      rcases eq_or_ne j i with rfl | hji
      · simp [e]
      · rw [Function.update_of_ne hji]
        exact hm j (by simp [hji, hj])
    simpa using congr($hg (m i))

end ContinuousMultilinearMap
