/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Products with values in a normed algebra, and subtracting a constant

Mathlib's `MDifferentiableAt.smul` needs the scalar factor to take values in the base field. Here
`MDifferentiableWithinAt.smul_algebra` and its forms at a point, on a set and on the whole
manifold show that `a • g` is differentiable where `a` and `g` are, for `a` with values in a
normed `𝕜`-algebra `𝕜'` that acts on the normed space where `g` takes its values; an example is
`ℂ` acting on a complex normed space regarded as a real one. Read in charts, this is
`DifferentiableWithinAt.smul`. Tau Ceti proves the same fact at a point inside the proof of
`TauCeti.mvfderiv_smul_algebra`, and the proof here follows that step.

Mathlib's `mvfderiv_mul` is the product rule for scalar functions on a manifold. This file gives
the product rule for functions with values in a normed algebra that need not be commutative, such
as the algebra `V →L[𝕜] V` of continuous endomorphisms: `mvfderiv_fun_mul_apply'`. Mathlib states
this rule for `HasMFDerivAt` as `HasMFDerivAt.mul'`
(`Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean`); the lemma here is its form for
`mvfderiv`, applied to a tangent vector.

It is Tau Ceti's Leibniz rule `TauCeti.mvfderiv_smul_algebra`, for the algebra acting on itself by
left multiplication, evaluated at a tangent vector.

The file also states the chain rule for a map on a normed space precomposed with a continuous
linear map, `mfderiv_comp_continuousLinearMap`, and its form applied to a vector,
`mfderiv_comp_continuousLinearMap_apply`.
`ContinuousLinearEquiv.injective_mfderiv` says that the differential of a continuous linear
equivalence between normed spaces, which is the equivalence itself (Mathlib's
`ContinuousLinearEquiv.mfderiv_eq`), is injective.

`mvfderiv_eq_mfderiv` says that for a map into a normed space, `mvfderiv` is `mfderiv` into
the self model of the target, as continuous linear maps, and `mvfderiv_eq_mfderiv_apply` says the
same applied to a tangent vector. Tau Ceti's pointwise
`mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply` passes through the identification
`NormedSpace.fromTangentSpace` of the tangent spaces of `F` with `F`; this statement leaves that
identification implicit, and its proof removes it with `NormedSpace.fromTangentSpace_apply`.
In the same way, for a map between normed spaces, `mfderiv_eq_fderiv'` says that `mfderiv` between
the self models is `fderiv`, and `mfderiv_eq_fderiv_apply` says the same applied to a vector;
Mathlib's `mfderiv_eq_fderiv` writes the identifications `NormedSpace.fromTangentSpace` on both
sides of `fderiv`, and the proof goes through Tau Ceti's `TauCeti.mvfderiv_eq_fderiv_apply`.
`mfderivWithin_eq_fderivWithin'` and `mfderivWithin_eq_fderivWithin_apply` are the same statements
for derivatives within a set, read off Mathlib's `mfderivWithin_eq_fderivWithin`.
`mvfderiv_extChartAt_comp` says that the differential of a map into a manifold, read in an
extended chart at `y`, is its manifold differential followed by the tangent coordinates of the
chart at `y`: the chain rule and Mathlib's `TangentBundle.continuousLinearMapAt_trivializationAt`.

`mvfderiv_mul_eq_zero_of_mem_tsupport_imp` says that `f * g` has zero differential at `x` when
`g` vanishes to first order at `x` in case `x` lies in the closed support of `f`: by Mathlib's
product rule `mvfderiv_mul` on that support, and because `f * g` vanishes near `x` off it.

`mvfderiv_eq_of_hasMFDerivAt_sub_zero` says that two maps into a normed space whose difference
has derivative zero at `x` have the same differential there, with no differentiability asked of
either: one is differentiable at `x` exactly when the other is, by Mathlib's
`MDifferentiableAt.sub`, so either Mathlib's sum rule `mvfderiv_fun_add` applies or both
differentials are zero (`mvfderiv_zero_of_not_mdifferentiableAt`).

`mfderiv_apply_mem_ker_of_const_line` says that if `g ∘ f` is constant along the line through
`z` in the direction `w`, for a map `f` on a normed space and a map `g` differentiable at `f z`,
then `df_z w` lies in the kernel of `dg_(f z)`. It combines Tau Ceti's
`TauCeti.mfderiv_apply_eq_zero_of_const_line`, applied to `g ∘ f`, with the chain rule.

`MDifferentiableAt.range_fderiv_comp_eq_map` says that for maps `f` from a normed space to a
manifold and `Φ` from the manifold to a normed space, the range of the derivative of `Φ ∘ f` is the
image under `dΦ` of the range of `df`. It is Tau Ceti's chain rule
`TauCeti.fderiv_comp_apply_eq_mfderiv` combined with `LinearMap.range_comp`.

`mul_mvfderiv_sub_mul_mvfderiv_comp_of_rotation` says that if a map `g` rotates two scalar
functions `a`, `b` by constant coefficients `c`, `s` with `c ^ 2 + s ^ 2 = 1`, then the one-form
`a db - b da` is invariant under `g`. It follows from the chain rule `mvfderiv_comp_apply` and
Tau Ceti's `TauCeti.mvfderiv_const_smul_field` for constant multiples.

`SymplecticGeometry.mvfderiv_add_mul_sub_apply_pos` says that an interpolation `φ + u (ψ - φ)`
between two scalar functions that increase along a tangent vector `v` increases along `v` too,
when `0 ≤ u ≤ 1` at the point and the variation of the weight, `du(v) (ψ - φ)`, is nonnegative
there. It is the product and sum rules `mvfderiv_fun_mul` and `mvfderiv_fun_add`.

`SymplecticGeometry.mvfderiv_comp_ne_neg_smul` says that if the differential of a scalar
function `f` is not a negative multiple of that of `φ'` at `x`, the same holds for `g ∘ f` when
`g : ℝ → ℝ` has positive derivative at `f x`: by Tau Ceti's chain rule
`TauCeti.mvfderiv_scalar_comp`, its differential is the positive multiple `g' (f x)` of `df`.
-/

public section

open scoped Manifold

section SMulAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F] [IsBoundedSMul 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {a : M → 𝕜'} {g : M → F} {s : Set M} {x : M}

/-- The product of a function with values in a normed algebra `𝕜'` and a function with values in a
normed space on which `𝕜'` acts is differentiable within `s` at `x` if both factors are. This
generalizes `MDifferentiableWithinAt.smul` from scalars in the base field. -/
@[to_fun]
theorem MDifferentiableWithinAt.smul_algebra (ha : MDifferentiableWithinAt I 𝓘(𝕜, 𝕜') a s x)
    (hg : MDifferentiableWithinAt I 𝓘(𝕜, F) g s x) :
    MDifferentiableWithinAt I 𝓘(𝕜, F) (a • g) s x :=
  mdifferentiableWithinAt_iff.2 ⟨ha.continuousWithinAt.smul hg.continuousWithinAt,
    ha.differentiableWithinAt_writtenInExtChartAt.smul
      hg.differentiableWithinAt_writtenInExtChartAt⟩

/-- The product of a function with values in a normed algebra `𝕜'` and a function with values in a
normed space on which `𝕜'` acts is differentiable at `x` if both factors are. This generalizes
`MDifferentiableAt.smul` from scalars in the base field. -/
@[to_fun]
theorem MDifferentiableAt.smul_algebra (ha : MDifferentiableAt I 𝓘(𝕜, 𝕜') a x)
    (hg : MDifferentiableAt I 𝓘(𝕜, F) g x) : MDifferentiableAt I 𝓘(𝕜, F) (a • g) x := by
  rw [← mdifferentiableWithinAt_univ] at ha hg ⊢
  exact ha.smul_algebra hg

/-- The product of a function with values in a normed algebra `𝕜'` and a function with values in a
normed space on which `𝕜'` acts is differentiable on `s` if both factors are. -/
@[to_fun]
theorem MDifferentiableOn.smul_algebra (ha : MDifferentiableOn I 𝓘(𝕜, 𝕜') a s)
    (hg : MDifferentiableOn I 𝓘(𝕜, F) g s) : MDifferentiableOn I 𝓘(𝕜, F) (a • g) s :=
  fun y hy ↦ (ha y hy).smul_algebra (hg y hy)

/-- The product of a function with values in a normed algebra `𝕜'` and a function with values in a
normed space on which `𝕜'` acts is differentiable if both factors are. -/
@[to_fun]
theorem MDifferentiable.smul_algebra (ha : MDifferentiable I 𝓘(𝕜, 𝕜') a)
    (hg : MDifferentiable I 𝓘(𝕜, F) g) : MDifferentiable I 𝓘(𝕜, F) (a • g) :=
  fun y ↦ (ha y).smul_algebra (hg y)

end SMulAlgebra

section ToMFDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For a map `f` into a normed space `F`, its differential at `x` applied to a tangent vector `v`
is its manifold differential into `𝓘(𝕜, F)` applied to `v`, the tangent spaces of `F` being `F`
itself. Not `@[simp]`: for `M` a normed space, `mvfderiv_eq_fderiv` already rewrites the left-hand
side. -/
theorem mvfderiv_eq_mfderiv_apply (f : M → F) (x : M) (v : TangentSpace I x) :
    mvfderiv I f x v = mfderiv I 𝓘(𝕜, F) f x v :=
  (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x v).trans
    (NormedSpace.fromTangentSpace_apply _ _)

/-- For a map `f` into a normed space `F`, its differential at `x` read in `F` is its manifold
differential into `𝓘(𝕜, F)`, the tangent spaces of `F` being `F` itself. -/
theorem mvfderiv_eq_mfderiv (f : M → F) (x : M) :
    mvfderiv I f x = mfderiv I 𝓘(𝕜, F) f x :=
  ContinuousLinearMap.ext (mvfderiv_eq_mfderiv_apply f x)

/-- For a map `f` between normed spaces, its manifold differential at `x` between the self models,
applied to a vector `v`, is its Fréchet derivative applied to `v`, the tangent spaces of `E` and
`F` being `E` and `F` themselves. Not `@[simp]`: its right-hand side is a vector of `F` in a place
that expects one of the tangent space of `F` at `f x`. -/
theorem mfderiv_eq_fderiv_apply (f : E → F) (x : E) (v : TangentSpace 𝓘(𝕜, E) x) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x v = fderiv 𝕜 f x v :=
  (mvfderiv_eq_mfderiv_apply f x v).symm.trans (TauCeti.mvfderiv_eq_fderiv_apply f x v)

/-- For a map `f` between normed spaces, its manifold differential at `x` between the self models
is its Fréchet derivative, the tangent spaces of `E` and `F` being `E` and `F` themselves. Mathlib's
`mfderiv_eq_fderiv` states this through the identifications `NormedSpace.fromTangentSpace`. -/
theorem mfderiv_eq_fderiv' (f : E → F) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x = fderiv 𝕜 f x :=
  ContinuousLinearMap.ext (mfderiv_eq_fderiv_apply f x)

/-- For a map `f` between normed spaces, its manifold differential within `s` at `x` between the
self models, applied to a vector `v`, is its Fréchet derivative within `s` applied to `v`, the
tangent spaces of `E` and `F` being `E` and `F` themselves. Not `@[simp]`, for the reason given at
`mfderiv_eq_fderiv_apply`. -/
theorem mfderivWithin_eq_fderivWithin_apply (f : E → F) (s : Set E) (x : E)
    (v : TangentSpace 𝓘(𝕜, E) x) :
    mfderivWithin 𝓘(𝕜, E) 𝓘(𝕜, F) f s x v = fderivWithin 𝕜 f s x v := by
  rw [mfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_apply]

/-- For a map `f` between normed spaces, its manifold differential within `s` at `x` between the
self models is its Fréchet derivative within `s`, the tangent spaces of `E` and `F` being `E` and
`F` themselves. Mathlib's `mfderivWithin_eq_fderivWithin` states this through the identifications
`NormedSpace.fromTangentSpace`. -/
theorem mfderivWithin_eq_fderivWithin' (f : E → F) (s : Set E) (x : E) :
    mfderivWithin 𝓘(𝕜, E) 𝓘(𝕜, F) f s x = fderivWithin 𝕜 f s x :=
  ContinuousLinearMap.ext (mfderivWithin_eq_fderivWithin_apply f s x)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a map `f` into a manifold, differentiable at `x`, with `f x` in the source of the extended
chart at `y`, the differential of `f` read in that chart is the differential of `f` followed by
the tangent coordinates of the chart at `y`. -/
theorem mvfderiv_extChartAt_comp {f : M → M'} {x : M} {y : M'}
    (hf : MDifferentiableAt I I' f x) (hx : f x ∈ (extChartAt I' y).source) :
    mvfderiv I (extChartAt I' y ∘ f) x =
      (trivializationAt E' (TangentSpace I') y).continuousLinearMapAt 𝕜 (f x) ∘L
        mfderiv I I' f x := by
  have hx' : f x ∈ (chartAt H' y).source := by rwa [← extChartAt_source I']
  rw [mvfderiv_eq_mfderiv, mfderiv_comp x (mdifferentiableAt_extChartAt hx') hf,
    TangentBundle.continuousLinearMapAt_trivializationAt hx']
  -- The two sides differ only in the identification of `TangentSpace 𝓘(𝕜, E')` with `E'`.
  rfl

end ToMFDeriv

section MulTsupport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `g` vanishes with its differential at `x` whenever `x` lies in the closed support of `f`,
then the differential of `f * g` vanishes at `x`. -/
theorem mvfderiv_mul_eq_zero_of_mem_tsupport_imp {f g : M → 𝕜} {x : M}
    (hf : MDifferentiableAt I 𝓘(𝕜) f x) (hg : MDifferentiableAt I 𝓘(𝕜) g x)
    (h : x ∈ tsupport f → g x = 0 ∧ mvfderiv I g x = 0) : mvfderiv I (f * g) x = 0 := by
  by_cases hx : x ∈ tsupport f
  · rw [mvfderiv_mul hf hg, (h hx).1, (h hx).2, smul_zero, zero_smul, add_zero]
  · exact mvfderiv_of_notMem_tsupport fun h ↦ hx (tsupport_mul_subset_left h)

end MulTsupport

section SubZero

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If the difference of two maps `g` and `h` into a normed space has derivative zero at `x`,
then `g` and `h` have the same differential at `x`. Neither map need be differentiable there:
`g` is differentiable at `x` exactly when `h` is, and otherwise both differentials are zero. -/
theorem mvfderiv_eq_of_hasMFDerivAt_sub_zero {g h : M → F} {x : M}
    (hgh : HasMFDerivAt I 𝓘(𝕜, F) (fun y ↦ g y - h y) x 0) :
    mvfderiv I g x = mvfderiv I h x := by
  have h0 : mvfderiv I (fun y ↦ g y - h y) x = 0 :=
    TauCeti.mvfderiv_eq_zero_iff.2 hgh.mfderiv
  by_cases hh : MDifferentiableAt I 𝓘(𝕜, F) h x
  · have hg : (fun y ↦ (g y - h y) + h y) = g := funext fun y ↦ sub_add_cancel (g y) (h y)
    rw [← hg, mvfderiv_fun_add hgh.mdifferentiableAt hh, h0, zero_add]
  · have hg : ¬MDifferentiableAt I 𝓘(𝕜, F) g x := fun hg ↦ hh <| by
      have he : g - (fun y ↦ g y - h y) = h := funext fun y ↦ sub_sub_cancel (g y) (h y)
      exact he ▸ hg.sub hgh.mdifferentiableAt
    rw [mvfderiv_zero_of_not_mdifferentiableAt hg, mvfderiv_zero_of_not_mdifferentiableAt hh]

end SubZero

section ConstLine

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Let `f` be a map on a normed space and `g` a map differentiable at `f z`. If `g ∘ f` is
constant along the line through `z` in the direction `w`, then the derivative of `f` at `z` in
the direction `w` lies in the kernel of the derivative of `g` at `f z`. -/
theorem mfderiv_apply_mem_ker_of_const_line {f : V → M} {g : M → M'} {z w : V}
    (hg : MDifferentiableAt I J g (f z)) (hconst : ∀ r : 𝕜, g (f (z + r • w)) = g (f z)) :
    mfderiv 𝓘(𝕜, V) I f z w ∈ (mfderiv I J g (f z)).ker := by
  by_cases hf : MDifferentiableAt 𝓘(𝕜, V) I f z
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (LinearMap.ker _).zero_mem
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  -- Tau Ceti's lemma applies the derivative to `w` as a vector of `V`, and the chain rule to a
  -- tangent vector, so `rw` does not match them.
  exact (mfderiv_comp_apply z hg hf _).symm.trans
    (TauCeti.mfderiv_apply_eq_zero_of_const_line (f := g ∘ f) hconst)

end ConstLine

section CompContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The chain rule for a map `f` on a normed space precomposed with a continuous linear map `L`:
the differential of `f ∘ L` at `v` sends `w` to the differential of `f` at `L v` applied to
`L w`. -/
theorem mfderiv_comp_continuousLinearMap_apply {f : W → M} (L : V →L[𝕜] W) {v : V}
    (hf : MDifferentiableAt 𝓘(𝕜, W) I f (L v)) (w : V) :
    mfderiv 𝓘(𝕜, V) I (f ∘ L) v w = mfderiv 𝓘(𝕜, W) I f (L v) (L w) := by
  have h := mfderiv_comp_apply v hf L.mdifferentiableAt w
  rw [L.mfderiv_eq] at h
  -- `h` applies the differential of `f` to `L w` as a tangent vector at `L v`.
  exact h

/-- The chain rule for a map `f` on a normed space precomposed with a continuous linear map `L`:
the differential of `f ∘ L` at `v` is the differential of `f` at `L v` composed with `L`. -/
theorem mfderiv_comp_continuousLinearMap {f : W → M} (L : V →L[𝕜] W) {v : V}
    (hf : MDifferentiableAt 𝓘(𝕜, W) I f (L v)) :
    mfderiv 𝓘(𝕜, V) I (f ∘ L) v = (mfderiv 𝓘(𝕜, W) I f (L v)).comp L :=
  ContinuousLinearMap.ext (mfderiv_comp_continuousLinearMap_apply L hf)

/-- The differential of a continuous linear equivalence between normed spaces is injective at
every point. -/
theorem ContinuousLinearEquiv.injective_mfderiv (e : V ≃L[𝕜] W) (v : V) :
    Function.Injective (mfderiv 𝓘(𝕜, V) 𝓘(𝕜, W) e v) := by
  rw [e.mfderiv_eq]
  exact e.injective

end CompContinuousLinearMap

section RangeComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Let `f` be a map from a normed space `F` to a manifold, differentiable at `x`, and `Φ` a map
from the manifold to a normed space `F'`, differentiable at `f x`. The range of the derivative of
`Φ ∘ f` at `x` is the image under the derivative of `Φ` at `f x` of the range of the derivative of
`f` at `x`. -/
theorem MDifferentiableAt.range_fderiv_comp_eq_map {Φ : M → F'} {f : F → M} {x : F}
    (hΦ : MDifferentiableAt I 𝓘(𝕜, F') Φ (f x)) (hf : MDifferentiableAt 𝓘(𝕜, F) I f x) :
    LinearMap.range (fderiv 𝕜 (Φ ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv 𝓘(𝕜, F) I f x).toLinearMap).map
        (mfderiv I 𝓘(𝕜, F') Φ (f x)).toLinearMap := by
  rw [← LinearMap.range_comp]
  congr 1
  ext v
  exact TauCeti.fderiv_comp_apply_eq_mfderiv hΦ hf v

end RangeComp

section Rotation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Let `g : M → M` be differentiable at `x`, and let `a`, `b` be scalar functions such that
`a ∘ g = c a - s b` and `b ∘ g = c b + s a` for constants with `c ^ 2 + s ^ 2 = 1`, so that `g`
rotates `(a, b)`. If `a` and `b` are differentiable at `g x`, then the one-form
`a db - b da` at `g x`, applied to the image of `v` under the differential of `g`, equals its
value at `x` on `v`. -/
theorem mul_mvfderiv_sub_mul_mvfderiv_comp_of_rotation {g : M → M} {a b : M → 𝕜} {x : M}
    {c s : 𝕜} (hcs : c ^ 2 + s ^ 2 = 1) (hg : MDifferentiableAt I I g x)
    (ha' : MDifferentiableAt I 𝓘(𝕜) a (g x)) (hb' : MDifferentiableAt I 𝓘(𝕜) b (g x))
    (hag : ∀ y, a (g y) = c * a y - s * b y) (hbg : ∀ y, b (g y) = c * b y + s * a y)
    (v : TangentSpace I x) :
    a (g x) * mvfderiv I b (g x) (mfderiv I I g x v) -
        b (g x) * mvfderiv I a (g x) (mfderiv I I g x v) =
      a x * mvfderiv I b x v - b x * mvfderiv I a x v := by
  -- Inverting the rotation writes `a` and `b` through `a ∘ g` and `b ∘ g`, which are
  -- differentiable at `x`.
  have ha : MDifferentiableAt I 𝓘(𝕜) a x := by
    have : a = fun y ↦ c * a (g y) + s * b (g y) := funext fun y ↦ by
      rw [hag, hbg]; linear_combination (-a y) * hcs
    rw [this]
    exact (mdifferentiableAt_const.mul (ha'.comp x hg)).add
      (mdifferentiableAt_const.mul (hb'.comp x hg))
  have hb : MDifferentiableAt I 𝓘(𝕜) b x := by
    have : b = fun y ↦ c * b (g y) - s * a (g y) := funext fun y ↦ by
      rw [hag, hbg]; linear_combination (-b y) * hcs
    rw [this]
    exact (mdifferentiableAt_const.mul (hb'.comp x hg)).sub
      (mdifferentiableAt_const.mul (ha'.comp x hg))
  -- The chain rule along `g`, for a function whose composite with `g` is `r d + t e`.
  have hchain {f d e : M → 𝕜} {r t : 𝕜} (hf : MDifferentiableAt I 𝓘(𝕜) f (g x))
      (hd : MDifferentiableAt I 𝓘(𝕜) d x) (he : MDifferentiableAt I 𝓘(𝕜) e x)
      (hfg : ∀ y, f (g y) = r * d y + t * e y) :
      mvfderiv I f (g x) (mfderiv I I g x v) = r * mvfderiv I d x v + t * mvfderiv I e x v := by
    have hfg' : f ∘ g = r • d + t • e := funext hfg
    rw [← mvfderiv_comp_apply x hf hg, hfg', mvfderiv_add (hd.const_smul r) (he.const_smul t)]
    simp only [TauCeti.mvfderiv_const_smul_field, add_apply, smul_apply, smul_eq_mul]
  rw [hchain ha' ha hb (r := c) (t := -s) fun y ↦ by rw [hag]; ring, hchain hb' hb ha hbg,
    hag, hbg]
  linear_combination (a x * mvfderiv I b x v - b x * mvfderiv I a x v) * hcs

end Rotation

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedRing F] [NormedAlgebra 𝕜 F]

/-- The **product rule** for functions on a manifold with values in a normed algebra, which need
not be commutative: the derivative of `y ↦ p y * q y` along `v` is `p' v * q x + p x * q' v`. -/
theorem mvfderiv_fun_mul_apply' {p q : M → F} {x : M}
    (hp : MDifferentiableAt I 𝓘(𝕜, F) p x) (hq : MDifferentiableAt I 𝓘(𝕜, F) q x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ p y * q y) x v = mvfderiv I p x v * q x + p x * mvfderiv I q x v := by
  have h := congr($(TauCeti.mvfderiv_smul_algebra (𝕜' := F) hp hq) v)
  rw [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_eq_mul, add_comm] at h
  exact h
section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The function `φ + u (ψ - φ)` increases along a tangent vector `v` at `x` when `φ` and `ψ` do
and `0 ≤ u x ≤ 1`, provided `du_x(v) (ψ x - φ x) ≥ 0`: its derivative along `v` is
`(1 - u x) dφ_x(v) + u x dψ_x(v) + du_x(v) (ψ x - φ x)`. -/
theorem mvfderiv_add_mul_sub_apply_pos {φ ψ u : M → ℝ} {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hψ : MDifferentiableAt I 𝓘(ℝ) ψ x)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) {v : TangentSpace I x}
    (hφv : 0 < mvfderiv I φ x v) (hψv : 0 < mvfderiv I ψ x v) (hu0 : 0 ≤ u x)
    (hu1 : u x ≤ 1) (huv : 0 ≤ mvfderiv I u x v * (ψ x - φ x)) :
    0 < mvfderiv I (fun y ↦ φ y + u y * (ψ y - φ y)) x v := by
  have hq : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ψ y - φ y) x := hψ.sub hφ
  rw [mvfderiv_fun_add (g' := fun y ↦ u y * (ψ y - φ y)) hφ (hu.mul hq), mvfderiv_fun_mul hu hq,
    mvfderiv_fun_sub hψ hφ]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 hu1) hφv.le, mul_nonneg hu0 hψv.le]

end Interpolation

section NegSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If the differential of `f : M → ℝ` at `x` is not a negative multiple of that of `φ'`, then
neither is the differential of `g ∘ f`, for `f` differentiable at `x` and `g : ℝ → ℝ`
differentiable at `f x` with `g' (f x) > 0`. -/
theorem mvfderiv_comp_ne_neg_smul {f φ' : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g (f x))
    (hg' : 0 < deriv g (f x))
    (hfφ' : ∀ ν : ℝ, 0 < ν → mvfderiv I f x ≠ -ν • mvfderiv I φ' x) {μ : ℝ} (hμ : 0 < μ) :
    mvfderiv I (g ∘ f) x ≠ -μ • mvfderiv I φ' x := by
  rw [TauCeti.mvfderiv_scalar_comp hf hg]
  intro heq
  apply hfφ' (μ / deriv g (f x)) (div_pos hμ hg')
  apply smul_right_injective _ hg'.ne'
  simp only [heq, smul_smul]
  congr 1
  field_simp

end NegSMul

end SymplecticGeometry
