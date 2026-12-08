/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Analysis.Calculus.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie derivatives of forms on a manifold: linearity, horizontal fields, naturality

Tau Ceti's `TauCeti.mlieDerivFormWithin` and `TauCeti.mlieDerivForm` are additive in the vector
field (`TauCeti.mlieDerivFormWithin_add_left`, `TauCeti.mlieDerivForm_add_left`). This file adds
the rest of their linearity in the field: they vanish along the zero field and commute with
constant multiples of the field, `L_{c V} φ = c L_V φ`, with no differentiability asked of the
field or of the form. Both are read in charts from the flat statements
`TauCeti.lieDerivFormWithin_zero_left` and `TauCeti.lieDerivFormWithin_const_smul_left` of
`SymplecticGeometry.Analysis.Calculus.DifferentialForm.LieDeriv`. The proofs follow Tau Ceti's
`VectorField.mlieBracket_const_smul_left_field`.

At a zero `x` of the field, on a boundaryless manifold, the Lie derivative only sees the chart
derivative `A` of the field at `x`: `(L_V φ)_x (v₀, …, vₖ₋₁) = ∑ i, φ_x (v₀, …, A vᵢ, …, vₖ₋₁)`
(`TauCeti.mlieDerivForm_apply_of_eq_zero`), read off Tau Ceti's flat formula
`TauCeti.lieDerivFormWithin_apply` in the chart at `x`. At a point, the Lie derivative depends
only on the germ of the form there (`TauCeti.mlieDerivForm_congr_of_eventuallyEq`); the proof
reads both forms in the chart and follows Tau Ceti's
`TauCeti.mextDerivWithin_congr_of_eventuallyEq`.

For a smooth vector field `X`, given as a smooth section of the tangent bundle,
`TauCeti.SmoothForm.lieDeriv X` is the Lie derivative `φ ↦ L_X φ` as a real-linear map from smooth
`k`-forms to smooth `k`-forms. Its rough form is `TauCeti.mlieDerivForm X` (`coe_lieDeriv`), and
it is smooth by Tau Ceti's `TauCeti.SmoothForm.mlieDerivForm_mem_smoothBundleForms`. Additivity in
the form comes from Tau Ceti's `TauCeti.mlieDerivForm_add`, as in Tau Ceti's `TauCeti.mextDerivₗ`,
and the definition follows `TauCeti.SmoothForm.interiorProduct` of `DifferentialForm/Interior.lean`.
Cartan's formula is restated for it with the bundled exterior derivative `TauCeti.mextDerivₗ` and
the bundled interior product, from Tau Ceti's
`TauCeti.SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add` and, in degree `0`,
`TauCeti.mlieDerivForm_eq_interior_mextDeriv`.

On a product `N × P`, a form whose slices `ι_s^* β`, `ι_s : y ↦ (s, y)`, do not depend on `s` has
a Lie derivative with vanishing slices along the horizontal lift `(X, 0)` of any vector field `X`
on `N`. The proof extends tangent vectors of `P` to vector fields (`FiberBundle.extend`), lifts
them vertically, and evaluates the Lie derivative by the bracket formula
`TauCeti.mlieDerivForm_apply_vectorField`: the brackets vanish since horizontal and vertical
lifts commute (`Manifold.mlieBracket_prodVectorField_horizontal_vertical`), and the remaining
term differentiates a function of `P` alone along `(X, 0)`. No boundarylessness is needed.

The Lie derivative is natural along related vector fields, and this is proved pointwise first
(`TauCeti.mpullback_mlieDerivForm_apply_of_eventually_related`): if `Φ : M' → M` is `C²` at `x`,
pulls a form `σ`, `C¹` at `Φ x`, back to `η` near `x`, and `dΦ_y (Y y) = X (Φ y)` for `y` near
`x`, then `(Φ^* (L_X σ))_x = (L_Y η)_x`, in every degree, with no invertibility of `dΦ` asked.
Both sides are expanded by Cartan's formula (on functions `L_X f = ι_X df`,
`TauCeti.mlieDerivForm_eq_interior_mextDeriv`), and the pullback commutes at `x` with interior
products of related fields (`TauCeti.mpullback_interior_at`) and with the exterior derivative
(`TauCeti.mpullback_mextDeriv_at`). The global statement `Φ^* (L_X σ) = L_Y (Φ^* σ)`
(`TauCeti.mpullback_mlieDerivForm_of_related`) follows at each point.

## Main declarations

* `TauCeti.mlieDerivFormWithin_zero_left`, `TauCeti.mlieDerivForm_zero_left`: the Lie derivative
  along the zero field.
* `TauCeti.mlieDerivFormWithin_const_smul_left`, `TauCeti.mlieDerivForm_const_smul_left`:
  homogeneity in the field.
* `Filter.EventuallyEq.mlieDerivForm_apply_eq`: at a point, the Lie derivative only depends on
  the germ of the field there.
* `TauCeti.mlieDerivForm_congr_of_eventuallyEq`: at a point, it only depends on the germ of the
  form there.
* `TauCeti.mlieDerivForm_apply_of_eq_zero`: the Lie derivative at a zero of the field.
* `TauCeti.SmoothForm.lieDeriv`: the Lie derivative of smooth forms along a smooth vector field,
  as a linear map.
* `TauCeti.SmoothForm.lieDeriv_eq_interiorProduct_add`,
  `TauCeti.SmoothForm.lieDeriv_eq_interiorProduct_mextDerivₗ`: Cartan's formula
  `L_X = ι_X d + d ι_X` for it, and `L_X f = ι_X df` on functions.
* `TauCeti.mpullback_prodMk_mlieDerivForm_prodVectorField_zero_eq_zero`: the slices of the Lie
  derivative of a form with constant slices along a horizontal field vanish.
* `TauCeti.mpullback_mlieDerivForm_of_related`: the Lie derivative commutes with pullback along
  related vector fields.
* `TauCeti.mpullback_mlieDerivForm_apply_of_eventually_related`: the same at one point, for forms
  of any degree and fields related near that point.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14, and Corollary 12.33 (the bracket formula for Lie derivatives of
  forms).
-/

public section

noncomputable section

open Set Bundle VectorField
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The Lie derivative within a set of a form along the zero vector field vanishes. -/
@[simp]
theorem mlieDerivFormWithin_zero_left (φ : RoughForm I M F k) (s : Set M) (x : M) :
    mlieDerivFormWithin (0 : (x : M) → TangentSpace I x) φ s x = 0 := by
  rw [mlieDerivFormWithin_def, VectorField.mpullbackWithin_zero]
  exact lieDerivFormWithin_zero_left _ _ _

/-- The Lie derivative of a form along the zero vector field vanishes. -/
@[simp]
theorem mlieDerivForm_zero_left (φ : RoughForm I M F k) :
    mlieDerivForm (0 : (x : M) → TangentSpace I x) φ = 0 := by
  rw [← mlieDerivFormWithin_univ]
  exact funext (mlieDerivFormWithin_zero_left φ univ)

/-- The Lie derivative within a set commutes with constant multiples of the vector field, where
derivatives within the set are unique. -/
@[simp]
theorem mlieDerivFormWithin_const_smul_left (c : ℝ) (V : (x : M) → TangentSpace I x)
    (φ : RoughForm I M F k) {s : Set M} {x : M} (hs : UniqueMDiffWithinAt I s x) :
    mlieDerivFormWithin (c • V) φ s x = c • mlieDerivFormWithin V φ s x := by
  simp only [mlieDerivFormWithin_def, VectorField.mpullbackWithin_const_smul]
  exact lieDerivFormWithin_const_smul_left c _ _ hs

/-- The Lie derivative commutes with constant multiples of the vector field:
`L_{c V} φ = c L_V φ`. -/
@[simp]
theorem mlieDerivForm_const_smul_left (c : ℝ) (V : (x : M) → TangentSpace I x)
    (φ : RoughForm I M F k) :
    mlieDerivForm (c • V) φ = c • mlieDerivForm V φ := by
  rw [← mlieDerivFormWithin_univ, ← mlieDerivFormWithin_univ]
  exact funext fun _ ↦ mlieDerivFormWithin_const_smul_left c V φ (uniqueMDiffWithinAt_univ I)

/-- **The Lie derivative at a point only sees the field near that point.** If the vector fields
`X` and `Y` agree near `x`, then `(L_Y σ)_x = (L_X σ)_x` for every form `σ`, of any degree. -/
theorem _root_.Filter.EventuallyEq.mlieDerivForm_apply_eq {x : M} {σ : RoughForm I M F k}
    {X Y : (y : M) → TangentSpace I y} (hXY : Y =ᶠ[𝓝 x] X) :
    mlieDerivForm Y σ x = mlieDerivForm X σ x := by
  -- The chart pullbacks of `Y` and `X` agree near the image of `x` in the chart.
  have h : VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y (range I)
      =ᶠ[𝓝 (extChartAt I x x)]
        VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (range I) := by
    filter_upwards [(continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [extChartAt_to_inv] :
        {y | Y y = X y} ∈ 𝓝 ((extChartAt I x).symm (extChartAt I x x)))] with y hy
    rw [VectorField.mpullbackWithin_apply, VectorField.mpullbackWithin_apply, hy]
  -- In the chart, fields are functions `E → E`; the pullbacks are read as such.
  have key {V W : E → E} (hVW : V =ᶠ[𝓝 (extChartAt I x x)] W) :
      lieDerivFormWithin V (σ.inChartAt x) (range I) (extChartAt I x x) =
        lieDerivFormWithin W (σ.inChartAt x) (range I) (extChartAt I x x) := by
    rw [lieDerivFormWithin_def, lieDerivFormWithin_def, hVW.self_of_nhds,
      hVW.fderivWithin_eq_of_nhds]
  rw [mlieDerivForm_def, mlieDerivForm_def]
  exact key h

/-- **The Lie derivative at a point only sees the form near that point.** If the forms `σ` and
`τ` agree near `x`, then `(L_X σ)_x = (L_X τ)_x` for every vector field `X`. -/
theorem mlieDerivForm_congr_of_eventuallyEq {x : M} {σ τ : RoughForm I M F k}
    (X : (y : M) → TangentSpace I y) (h : ∀ᶠ y in 𝓝 x, σ y = τ y) :
    mlieDerivForm X σ x = mlieDerivForm X τ x := by
  have h' : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)), σ y = τ y := by
    rwa [extChartAt_to_inv]
  have hmem : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  -- In the chart at `x`, the two forms agree near the image of `x`.
  have hc : σ.inChartAt x =ᶠ[𝓝[range I] extChartAt I x x] τ.inChartAt x := by
    filter_upwards [nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds h')]
      with z hz
    ext v
    simp only [RoughForm.inChartAt_apply]
    rw [hz]
  -- In the chart, fields are functions `E → E`; the pullback of `X` is read as one.
  have key (V : E → E) :
      lieDerivFormWithin V (σ.inChartAt x) (range I) (extChartAt I x x) =
        lieDerivFormWithin V (τ.inChartAt x) (range I) (extChartAt I x x) := by
    rw [lieDerivFormWithin_def, lieDerivFormWithin_def,
      hc.fderivWithin_eq (hc.eq_of_nhdsWithin hmem), hc.eq_of_nhdsWithin hmem]
  rw [mlieDerivForm_def, mlieDerivForm_def]
  exact key _

/-! ### The Lie derivative at a zero of the field -/

/-- **The Lie derivative at a zero of the field.** On a boundaryless manifold, at a zero `x` of a
vector field `V`, the Lie derivative of a form `φ` along `V` depends only on the chart derivative
`A` of `V` at `x`: `(L_V φ)_x (v₀, …, vₖ₋₁) = ∑ i, φ_x (v₀, …, A vᵢ, …, vₖ₋₁)`. No
differentiability of `V` or of `φ` is needed. -/
theorem mlieDerivForm_apply_of_eq_zero [I.Boundaryless] [IsManifold I 1 M]
    {V : (x : M) → TangentSpace I x} {x : M} (hV : V x = 0) (φ : RoughForm I M F k)
    (v : Fin k → TangentSpace I x) :
    mlieDerivForm V φ x v =
      ∑ i, φ x (Function.update v i (vectorFieldChartDerivative I V x (v i))) := by
  set Y : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I)
  have hY : Y (extChartAt I x x) = 0 := (mpullbackWithin_extChartAt_symm_self V x).trans hV
  have hA : fderivWithin ℝ Y (range I) (extChartAt I x x) =
      (vectorFieldChartDerivative I V x : E →ₗ[ℝ] E) := by
    rw [vectorFieldChartDerivative_def, I.range_eq_univ, fderivWithin_univ]
    simp only [Y, I.range_eq_univ, VectorField.mpullbackWithin_univ]
  rw [mlieDerivForm_def]
  refine (lieDerivFormWithin_apply (V := Y) (φ.inChartAt x) v).trans ?_
  rw [hY, map_zero, RoughForm.inChartAt_extChartAt_self, ← hA]
  -- The zero form is applied to tangent vectors at `x`, which are vectors of `E` only up to
  -- unfolding `TangentSpace`, so `ContinuousAlternatingMap.coe_zero` does not rewrite it.
  exact zero_add _

/-! ### Lie derivatives along horizontal fields of a product -/

section Horizontal

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
  [TopologicalSpace HN] {K : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold K 2 N]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] [IsManifold J 2 P]

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField in
/-- **Lie derivatives of a form with constant slices.** Let `β` be a form on `N × P` whose slices
`ι_s^* β`, `ι_s : y ↦ (s, y)`, do not depend on `s ∈ N`, and let `X` be a vector field on `N`,
lifted horizontally to `(X, 0)` on `N × P`. Then the slice at time `t` of the Lie derivative
`L_{(X, 0)} β` vanishes at every `x` such that `β` is differentiable at `(t, x)` and `X` at `t`. -/
theorem mpullback_prodMk_mlieDerivForm_prodVectorField_zero_eq_zero
    {β : RoughForm (K.prod J) (N × P) F k} {X : Π s : N, TangentSpace K s} {t : N} {x : P}
    (hβ : MDifferentiableAt (K.prod J) ((K.prod J).prod 𝓘(ℝ, (EN × E') [⋀^Fin k]→L[ℝ] F))
      (fun p ↦ TotalSpace.mk' ((EN × E') [⋀^Fin k]→L[ℝ] F) p (β p)) (t, x))
    (hX : MDifferentiableAt K K.tangent (fun s ↦ (⟨s, X s⟩ : TangentBundle K N)) t)
    (hslice : ∀ s, mpullback J (K.prod J) (Prod.mk s) β = mpullback J (K.prod J) (Prod.mk t) β) :
    mpullback J (K.prod J) (Prod.mk t)
      (mlieDerivForm (Manifold.prodVectorField X (0 : Π y : P, TangentSpace J y)) β) x = 0 := by
  ext v
  -- Extend each vector `v i` to a field `V i` on `P`, and lift it vertically to `(0, V i)`.
  set V : Fin k → Π y : P, TangentSpace J y := fun i ↦ FiberBundle.extend E' (v i)
  have hV (i : Fin k) :
      MDifferentiableAt J J.tangent (fun y ↦ (⟨y, V i y⟩ : TangentBundle J P)) x :=
    FiberBundle.mdifferentiableAt_extend J E' (v i)
  have h0 : MDifferentiableAt K K.tangent
      (fun s ↦ (⟨s, (0 : Π s : N, TangentSpace K s) s⟩ : TangentBundle K N)) t :=
    (contMDiff_zeroSection ℝ (TangentSpace K)).mdifferentiableAt one_ne_zero
  set Y : Fin k → Π q : N × P, TangentSpace (K.prod J) q :=
    fun i ↦ Manifold.prodVectorField 0 (V i)
  have hY (i : Fin k) : MDifferentiableAt (K.prod J) (K.prod J).tangent
      (fun q ↦ (⟨q, Y i q⟩ : TangentBundle (K.prod J) (N × P))) (t, x) :=
    Manifold.mdifferentiableAt_prodVectorField h0 (hV i)
  -- The vertical lift of a vector field is the image of the field under `dι_s`.
  have hι (q : N × P) (i : Fin k) :
      Y i q = mfderiv J (K.prod J) (Prod.mk q.1) q.2 (V i q.2) := by
    obtain ⟨s, y⟩ := q
    apply (TauCeti.Manifold.tangentSpaceProdEquiv (s, y)).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField,
      TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMk_right, Pi.zero_apply]
  have hYv : (Y · (t, x)) = fun i ↦ mfderiv J (K.prod J) (Prod.mk t) x (v i) := by
    funext i
    rw [hι (t, x) i]
    simp [V]
  rw [mpullback_apply, ← hYv, mlieDerivForm_apply_vectorField hβ hY]
  -- Horizontal and vertical lifts commute, so the bracket terms vanish.
  have hbr (i : Fin k) : mlieBracket (K.prod J) (Manifold.prodVectorField X 0) (Y i) (t, x) = 0 :=
    Manifold.mlieBracket_prodVectorField_horizontal_vertical hX (hV i)
  simp only [hbr, ContinuousAlternatingMap.map_update_zero, Finset.sum_const_zero, sub_zero]
  -- The evaluation of `β` on the vertical lifts is a function on `P` alone.
  have hg : (fun q : N × P ↦ β q (Y · q)) =
      (fun y ↦ mpullback J (K.prod J) (Prod.mk t) β y (V · y)) ∘ Prod.snd := by
    funext q
    rw [Function.comp_apply, ← hslice q.1, mpullback_apply]
    exact congrArg (β q) (funext fun i ↦ hι q i)
  rw [hg, mvfderiv_comp_snd_apply, Manifold.prodVectorField_snd, Pi.zero_apply, map_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

end Horizontal

/-! ### Naturality along related fields -/

section Related

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I 2 M] [IsManifold I' 2 M']

/-- **Pointwise naturality of the Lie derivative along related fields.** Let `Φ : M' → M` be `C²`
at `x`, pulling the form `σ`, of any degree and `C¹` at `Φ x`, back to the form `η`,
differentiable at `x`, near `x`. Let `X`, `C¹` at `Φ x`, and `Y`, differentiable at `x`, be vector
fields on `M` and `M'` with `dΦ_y (Y y) = X (Φ y)` for `y` near `x`. Then
`(Φ^* (L_X σ))_x = (L_Y η)_x`. The differential of `Φ` need not be invertible. -/
theorem mpullback_mlieDerivForm_apply_of_eventually_related {Φ : M' → M} {x : M'}
    (hΦ : ContMDiffAt I' I 2 Φ x) {σ : RoughForm I M F k}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (σ y)) (Φ x))
    {η : RoughForm I' M' F k}
    (hη : MDifferentiableAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (η y)) x)
    (hση : ∀ᶠ y in 𝓝 x, mpullback I' I Φ σ y = η y)
    {X : (y : M) → TangentSpace I y} {Y : (y : M') → TangentSpace I' y}
    (hX : ContMDiffAt I I.tangent 1 (fun y ↦ (X y : TangentBundle I M)) (Φ x))
    (hY : MDifferentiableAt I' I'.tangent (fun y ↦ (Y y : TangentBundle I' M')) x)
    (hXY : ∀ᶠ y in 𝓝 x, mfderiv I' I Φ y (Y y) = X (Φ y)) :
    mpullback I' I Φ (mlieDerivForm X σ) x = mlieDerivForm Y η x := by
  -- Each term of Cartan's formula `L_X σ = ι_X dσ + d (ι_X σ)` pulls back to the one for `η`.
  have hd : mpullback I' I Φ (mextDeriv σ) x = mextDeriv η x := by
    rw [mpullback_mextDeriv_at hΦ hσ, mextDeriv_congr_of_eventuallyEq hση]
  have hιd : mpullback I' I Φ ((mextDeriv σ).interior X) x = (mextDeriv η).interior Y x := by
    ext v
    rw [mpullback_interior_at (F := F) Φ Y X _ hXY.self_of_nhds, RoughForm.interior_apply,
      RoughForm.interior_apply, hd]
  cases k with
  | zero =>
    -- On functions Cartan's formula reads `L_X f = ι_X df`.
    rwa [mlieDerivForm_eq_interior_mextDeriv, mlieDerivForm_eq_interior_mextDeriv]
  | succ k =>
    have hι : ∀ᶠ y in 𝓝 x, mpullback I' I Φ (RoughForm.interior (F := F) X σ) y =
        RoughForm.interior (F := F) Y η y := by
      filter_upwards [hση, hXY] with y h₁ h₂
      ext v
      rw [mpullback_interior_at (F := F) Φ Y X σ h₂, RoughForm.interior_apply,
        RoughForm.interior_apply, h₁]
    have hσL := mlieDerivForm_eq_interior_mextDeriv_add_apply (hσ.mdifferentiableAt (by simp))
      (hX.mdifferentiableAt (by simp))
    rw [← Pi.add_apply] at hσL
    rw [mpullback_apply_congr hσL, mpullback_add, Pi.add_apply, hιd,
      mpullback_mextDeriv_at hΦ (RoughForm.contMDiffAt_interior hX hσ),
      mextDeriv_congr_of_eventuallyEq hι, mlieDerivForm_eq_interior_mextDeriv_add_apply hη hY]

/-- **Naturality of the Lie derivative along related fields.** Let `Φ : M' → M` be a `C²` map,
`X` a `C¹` vector field on `M` and `Y` a differentiable vector field on `M'` with
`dΦ_x (Y x) = X (Φ x)` for every `x`. Then for every `C¹` form `σ` on `M`, of any degree,
`Φ^* (L_X σ) = L_Y (Φ^* σ)`. The differential of `Φ` need not be invertible. -/
theorem mpullback_mlieDerivForm_of_related {Φ : M' → M} (hΦ : ContMDiff I' I 2 Φ)
    {σ : RoughForm I M F k} (hσ : IsSmoothForm I 1 σ) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (X y : TangentBundle I M)))
    {Y : (x : M') → TangentSpace I' x}
    (hY : MDifferentiable I' I'.tangent (fun y ↦ (Y y : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I' I Φ x (Y x) = X (Φ x)) :
    mpullback I' I Φ (mlieDerivForm X σ) = mlieDerivForm Y (mpullback I' I Φ σ) :=
  funext fun x ↦ mpullback_mlieDerivForm_apply_of_eventually_related (hΦ x)
    (hσ.contMDiff (Φ x)) ((hσ.mpullback hΦ).contMDiff.mdifferentiable one_ne_zero x)
    (.of_forall fun _ ↦ rfl) (hX (Φ x)) (hY x) (.of_forall hXY)

end Related

/-! ### The bundled Lie derivative of smooth forms -/

namespace SmoothForm

open scoped ContDiff

variable [IsManifold I 2 M]

/-- The Lie derivative `φ ↦ L_X φ` along a smooth vector field `X`, as a real-linear map from
smooth `k`-forms to smooth `k`-forms. -/
def lieDeriv (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    SmoothForm I M F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨mlieDerivForm X φ.val, mlieDerivForm_mem_smoothBundleForms φ X.contMDiff⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦
    mlieDerivForm_add
      (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt φ.val
        (φ.mdifferentiableAt x))
      (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt ψ.val
        (ψ.mdifferentiableAt x))
  map_smul' c φ := Subtype.ext (mlieDerivForm_smul c φ.val)

/-- The rough form of `L_X φ` is the Lie derivative of the rough form of `φ`. -/
@[simp]
theorem coe_lieDeriv (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (φ : SmoothForm I M F k) :
    (lieDeriv X φ : RoughForm I M F k) = mlieDerivForm X φ.val :=
  (rfl)

/-- A smooth form has zero Lie derivative along `X` exactly when its rough form does. -/
theorem lieDeriv_eq_zero_iff (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (φ : SmoothForm I M F k) :
    lieDeriv X φ = 0 ↔ mlieDerivForm X φ.val = 0 := by
  rw [← Subtype.coe_inj, coe_lieDeriv, Submodule.coe_zero]

/-- The Lie derivative along the zero vector field is zero. -/
@[simp]
theorem lieDeriv_zero_field (φ : SmoothForm I M F k) :
    lieDeriv (0 : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) φ = 0 :=
  Subtype.ext <| by
    rw [coe_lieDeriv, ContMDiffSection.coe_zero, mlieDerivForm_zero_left, Submodule.coe_zero]

/-- The Lie derivative is additive in the vector field. -/
@[simp]
theorem lieDeriv_add_field (X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (φ : SmoothForm I M F k) :
    lieDeriv (X + Y) φ = lieDeriv X φ + lieDeriv Y φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [SmoothBundleForm.add_apply, coe_lieDeriv, coe_lieDeriv, coe_lieDeriv,
      ContMDiffSection.coe_add]
    exact mlieDerivForm_add_left φ.val (X.contMDiff.mdifferentiableAt (by simp))
      (Y.contMDiff.mdifferentiableAt (by simp))

/-- The Lie derivative commutes with constant multiples of the vector field. -/
@[simp]
theorem lieDeriv_smul_field (c : ℝ) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (φ : SmoothForm I M F k) :
    lieDeriv (c • X) φ = c • lieDeriv X φ :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, coe_lieDeriv, coe_lieDeriv, ContMDiffSection.coe_smul,
      mlieDerivForm_const_smul_left]

/-- Cartan's formula on functions: `L_X f = ι_X df`. -/
theorem lieDeriv_eq_interiorProduct_mextDerivₗ (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (f : SmoothForm I M F 0) :
    lieDeriv X f = interiorProduct X (mextDerivₗ I 0 f) :=
  Subtype.ext <| by
    rw [coe_lieDeriv, coe_interiorProduct, mextDerivₗ_apply]
    exact mlieDerivForm_eq_interior_mextDeriv _ _

/-- Cartan's formula `L_X = ι_X d + d ι_X` on smooth forms of positive degree. -/
theorem lieDeriv_eq_interiorProduct_add (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (φ : SmoothForm I M F (k + 1)) :
    lieDeriv X φ =
      interiorProduct X (mextDerivₗ I (k + 1) φ) + mextDerivₗ I k (interiorProduct X φ) :=
  Subtype.ext <| by
    rw [coe_lieDeriv, Submodule.coe_add, coe_interiorProduct, mextDerivₗ_apply,
      mextDerivₗ_apply, coe_interiorProduct]
    exact mlieDerivForm_eq_interior_mextDeriv_add (X.contMDiff.mdifferentiable (by simp))

end SmoothForm

end TauCeti

end
