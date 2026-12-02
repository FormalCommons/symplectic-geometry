/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import SymplecticGeometry.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The `(1,0)`-part of a one-form

For an almost complex structure `j` on `M` and a complex vector bundle `V`, Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart` sends a `V`-valued one-form `η` at `x` to its
`(0,1)`-part `v ↦ ½ (η v + i • η (j v))`, the complex-antilinear part of `η`. This file adds the
complementary `(1,0)`-part `v ↦ ½ (η v - i • η (j v))`
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart`), the complex-linear part of `η`
(`TauCeti.SmoothAlmostComplexStructure.toLinearMap_oneZeroPart`), and the decomposition
`η = η^{1,0} + η^{0,1}`
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_add_zeroOnePart`), which follows from Tau
Ceti's `TauCeti.complexLinearPart_add_complexAntilinearPart`. The definition `oneZeroPart` and
the lemmas `oneZeroPart_apply` and `toLinearMap_oneZeroPart` are adapted from Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart`, `zeroOnePart_apply` and
`toLinearMap_zeroOnePart`, with the sign of the `i • η (j v)` term changed from `+` to `-`.

For a covariant derivative `D` on `V` and a section `s`, the one-form `η = D s x` gives
`∂ s(x) = j.oneZeroPart (D s x)` and `∂̄ s(x) = j.zeroOnePart (D s x)`, and the decomposition reads
`∂ s(x) + ∂̄ s(x) = D s(x)`. Nothing here depends on `D`, so the statements are about one-forms.

Both parts of a one-form with values in a product `V x × W x` are taken componentwise
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_prod`,
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_prod`).

As a map of the total space of the hom bundle of `V`-valued one-forms to itself, the
`(1,0)`-projection is smooth
(`TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpace_oneZeroPart`), as the difference of
the identity and Tau Ceti's smooth `(0,1)`-projection
`TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpace_zeroOnePart`.

For a metric on `T_x M` for which `j x` preserves norms, each part of a one-form has operator norm
at most that of the one-form (`TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_le`,
`TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_le`).

Both parts are also written as Tau Ceti's `TauCeti.complexLinearPart` and
`TauCeti.complexAntilinearPart` for the pointwise structures `j.almostComplexStructureAt x` and
`TauCeti.AlmostComplexStructure.ofComplexModule (V x)`, turned into continuous maps by
`LinearMap.toContinuousLinearMap`
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_eq_toContinuousLinearMap_complexLinearPart`,
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_eq_toContinuousLinearMap_complexAntilinearPart`).
For a Riemannian metric on `M` and normed fibres `W x`, the two parts are also the continuous
operators `TauCeti.complexLinearPartContinuousLinearMap` and
`TauCeti.complexAntilinearPartContinuousLinearMap` for `j.toEndomorphism x` and
`Complex.smulIEquiv (W x)`, evaluated at `η`
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_eq_complexLinearPartContinuousLinearMap`,
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_eq_complexAntilinearPartContinuousLinearMap`),
which is how the hypotheses of the zero set results of
`SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet` are stated. For a
function `f : M → F`, Tau Ceti's operators `∂ f` and `∂̄ f` are these operators evaluated at the
differential `mvfderiv I f x`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_eq_complexLinearPartContinuousLinearMap`,
`TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_complexAntilinearPartContinuousLinearMap`).

For a complex-valued one-form `η` and a vector `w` of the fibre, the two parts of the rank-one form
`η ⊗ w = η.smulRight w` are `v ↦ ½ (η v ∓ i η (j v)) • w`
(`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_smulRight_apply`,
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_smulRight_apply`). This is the computation inside
Tau Ceti's proof of `TauCeti.SmoothAlmostComplexStructure.zeroOnePart_smulRight_eq_zero_iff`. For
the differential `η = dg_x` of a complex function `g`, the two parts are `∂g_x ⊗ w` and
`∂̄g_x ⊗ w` (`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_mvfderiv_smulRight`,
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_mvfderiv_smulRight`). In terms of the real
one-forms `a = Re η + Im η ∘ j` and `b = Re η - Im η ∘ j`, the two parts of `η ⊗ w` are
`v ↦ ½ (a v - i a (j v)) • w` and `v ↦ ½ (b v + i b (j v)) • w`. If `j x` preserves the norms
of a metric on `T_x M`, their operator norms are `‖a‖ ‖w‖ / 2` and `‖b‖ ‖w‖ / 2`
(`TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_smulRight`,
`TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_smulRight`), since the real-linear map
`v ↦ a v - i a (j v)` has norm `‖a‖`
(`TauCeti.AlmostComplexStructure.norm_eq_of_forall_apply_eq_sub_I_mul`). These formulas come from
the proof of Lemma 12 of [Giroux2017].

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.oneZeroPart`: the `(1,0)`-part of a one-form.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.oneZeroPart_add_zeroOnePart`: `η^{1,0} + η^{0,1} = η`.
* `TauCeti.SmoothAlmostComplexStructure.zeroOnePart_oneZeroPart`: the `(1,0)`-part has no
  `(0,1)`-part.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpace_oneZeroPart`: the `(1,0)`-projection
  is smooth on the total space of the bundle of one-forms.
* `TauCeti.SmoothAlmostComplexStructure.norm_oneZeroPart_smulRight`,
  `TauCeti.SmoothAlmostComplexStructure.norm_zeroOnePart_smulRight`: the operator norms of the
  two parts of a rank-one form `η ⊗ w`.
* `TauCeti.SmoothAlmostComplexStructure.eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le`:
  if `‖η^{0,1}‖ ≤ κ ‖η^{1,0}‖`, then `η = 0` exactly when `η^{1,0} = 0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

variable (j : SmoothAlmostComplexStructure I M) {x : M}

/-- The `(1,0)`-part `η^{1,0} v = ½ (η v - i • η (j v))` of a `V`-valued one-form `η`. -/
noncomputable def oneZeroPart (η : TangentSpace I x →L[ℝ] V x) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (η - Complex.I • η.comp (j.toEndomorphism x))

theorem oneZeroPart_apply (η : TangentSpace I x →L[ℝ] V x) (v : TangentSpace I x) :
    j.oneZeroPart η v = (2⁻¹ : ℝ) • (η v - Complex.I • η (j x v)) :=
  (rfl)

/-- The `(1,0)`-part of a one-form is its complex-linear part `TauCeti.complexLinearPart` for `j`
and multiplication by `i`. -/
theorem toLinearMap_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    (j.oneZeroPart η).toLinearMap = complexLinearPart (j.toEndomorphism x).toLinearMap
      (DistribSMul.toLinearMap ℝ (V x) Complex.I) η.toLinearMap := by
  ext v
  simp [oneZeroPart_apply, complexLinearPart_apply]

/-- A one-form is the sum of its `(1,0)`-part and its `(0,1)`-part. -/
@[simp]
theorem oneZeroPart_add_zeroOnePart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart η + j.zeroOnePart η = η := by
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_add, toLinearMap_oneZeroPart,
    toLinearMap_zeroOnePart, complexLinearPart_add_complexAntilinearPart]

/-- The `(1,0)`-part of a one-form is what remains after removing its `(0,1)`-part. -/
theorem oneZeroPart_eq_sub_zeroOnePart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart η = η - j.zeroOnePart η :=
  eq_sub_of_add_eq (j.oneZeroPart_add_zeroOnePart η)

/-- The `(1,0)`-part of a one-form is complex linear for `j`. -/
theorem oneZeroPart_apply_almostComplexStructure (η : TangentSpace I x →L[ℝ] V x)
    (v : TangentSpace I x) :
    j.oneZeroPart η (j x v) = Complex.I • j.oneZeroPart η v := by
  simpa only [← toLinearMap_oneZeroPart, almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe, DistribSMul.toLinearMap_apply] using
    (isComplexLinear_complexLinearPart (j.almostComplexStructureAt x).square_neg
      Complex.toLinearMap_I_comp_toLinearMap_I η.toLinearMap).apply v

/-- The `(1,0)`-part of a one-form has zero `(0,1)`-part. -/
@[simp]
theorem zeroOnePart_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (j.oneZeroPart η) = 0 :=
  zeroOnePart_eq_zero_iff.2 (j.oneZeroPart_apply_almostComplexStructure η)

/-- The `(0,1)`-part of a one-form has zero `(1,0)`-part. -/
@[simp]
theorem oneZeroPart_zeroOnePart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (j.zeroOnePart η) = 0 := by
  rw [oneZeroPart_eq_sub_zeroOnePart, zeroOnePart_zeroOnePart, sub_self]

/-- The `(1,0)`-part of the `(1,0)`-part of a one-form is its `(1,0)`-part. -/
@[simp]
theorem oneZeroPart_oneZeroPart (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (j.oneZeroPart η) = j.oneZeroPart η := by
  rw [oneZeroPart_eq_sub_zeroOnePart (η := j.oneZeroPart η), zeroOnePart_oneZeroPart, sub_zero]

/-- A one-form has zero `(1,0)`-part exactly when it is a `(0,1)`-form. -/
theorem oneZeroPart_eq_zero_iff {η : TangentSpace I x →L[ℝ] V x} :
    j.oneZeroPart η = 0 ↔ j.IsZeroOneForm η := by
  rw [oneZeroPart_eq_sub_zeroOnePart, sub_eq_zero, eq_comm, zeroOnePart_eq_self_iff]

/-- A one-form is its own `(1,0)`-part exactly when it is complex linear for `j`:
`η (j v) = i • η v` for every tangent vector `v`. -/
theorem oneZeroPart_eq_self_iff {η : TangentSpace I x →L[ℝ] V x} :
    j.oneZeroPart η = η ↔ ∀ v, η (j x v) = Complex.I • η v := by
  rw [oneZeroPart_eq_sub_zeroOnePart, sub_eq_self, zeroOnePart_eq_zero_iff]

@[simp]
theorem oneZeroPart_add (η η' : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (η + η') = j.oneZeroPart η + j.oneZeroPart η' := by
  simp only [oneZeroPart_eq_sub_zeroOnePart, zeroOnePart_add]
  abel

@[simp]
theorem oneZeroPart_zero : j.oneZeroPart (0 : TangentSpace I x →L[ℝ] V x) = 0 := by
  simp [oneZeroPart_eq_sub_zeroOnePart]

/-- The `(1,0)`-projection commutes with finite sums. -/
theorem oneZeroPart_sum {κ : Type*} (s : Finset κ) (η : κ → TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (∑ i ∈ s, η i) = ∑ i ∈ s, j.oneZeroPart (η i) := by
  simp only [oneZeroPart_eq_sub_zeroOnePart, zeroOnePart_sum, Finset.sum_sub_distrib]

theorem oneZeroPart_smul (c : ℝ) (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (c • η) = c • j.oneZeroPart η := by
  simp only [oneZeroPart_eq_sub_zeroOnePart, zeroOnePart_smul, smul_sub]

theorem oneZeroPart_complex_smul (c : ℂ) (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart (c • η) = c • j.oneZeroPart η := by
  simp only [oneZeroPart_eq_sub_zeroOnePart, zeroOnePart_complex_smul, smul_sub]

/-! ### Rank-one one-forms -/

/-- The `(1,0)`-part of the rank-one form `η ⊗ w`, for a complex-valued one-form `η`, is
`v ↦ ½ (η v - i η (j v)) • w`. -/
theorem oneZeroPart_smulRight_apply (η : TangentSpace I x →L[ℝ] ℂ) (w : V x)
    (v : TangentSpace I x) :
    j.oneZeroPart (η.smulRight w) v = (2⁻¹ * (η v - Complex.I * η (j x v))) • w := by
  rw [oneZeroPart_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_smul, ← sub_smul]
  push_cast
  ring_nf

/-- The `(0,1)`-part of the rank-one form `η ⊗ w`, for a complex-valued one-form `η`, is
`v ↦ ½ (η v + i η (j v)) • w`. -/
theorem zeroOnePart_smulRight_apply (η : TangentSpace I x →L[ℝ] ℂ) (w : V x)
    (v : TangentSpace I x) :
    j.zeroOnePart (η.smulRight w) v = (2⁻¹ * (η v + Complex.I * η (j x v))) • w := by
  rw [zeroOnePart_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_smul, ← add_smul]
  push_cast
  ring_nf

/-- For a complex function `g`, the `(1,0)`-part of `dg_x ⊗ w` is `∂g_x ⊗ w`. -/
theorem oneZeroPart_mvfderiv_smulRight (g : M → ℂ) (w : V x) :
    j.oneZeroPart ((mvfderiv I g x).smulRight w) = (j.delFunction g x).smulRight w := by
  ext v
  rw [oneZeroPart_smulRight_apply, ContinuousLinearMap.smulRight_apply, j.delFunction_apply,
    Complex.real_smul, smul_eq_mul]
  simp

/-- For a complex function `g`, the `(0,1)`-part of `dg_x ⊗ w` is `∂̄g_x ⊗ w`. -/
theorem zeroOnePart_mvfderiv_smulRight (g : M → ℂ) (w : V x) :
    j.zeroOnePart ((mvfderiv I g x).smulRight w) = (j.dbarFunction g x).smulRight w := by
  ext v
  rw [zeroOnePart_smulRight_apply, ContinuousLinearMap.smulRight_apply, j.dbarFunction_apply,
    Complex.real_smul, smul_eq_mul]
  simp

/-- In terms of the real one-form `a = Re η + Im η ∘ j`, the `(1,0)`-part of `η ⊗ w` is
`v ↦ ½ (a v - i a (j v)) • w`. -/
theorem oneZeroPart_smulRight_apply_eq_re_add_im (η : TangentSpace I x →L[ℝ] ℂ) (w : V x)
    (v : TangentSpace I x) :
    j.oneZeroPart (η.smulRight w) v =
      (2⁻¹ * (((Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L j.toEndomorphism x) v : ℂ) -
        Complex.I * (Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L j.toEndomorphism x) (j x v)))
        • w := by
  rw [oneZeroPart_smulRight_apply]
  congr 2
  apply Complex.ext <;> simp [j.apply_apply]; ring

/-- In terms of the real one-form `b = Re η - Im η ∘ j`, the `(0,1)`-part of `η ⊗ w` is
`v ↦ ½ (b v + i b (j v)) • w`. -/
theorem zeroOnePart_smulRight_apply_eq_re_sub_im (η : TangentSpace I x →L[ℝ] ℂ) (w : V x)
    (v : TangentSpace I x) :
    j.zeroOnePart (η.smulRight w) v =
      (2⁻¹ * (((Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L j.toEndomorphism x) v : ℂ) +
        Complex.I * (Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L j.toEndomorphism x) (j x v)))
        • w := by
  rw [zeroOnePart_smulRight_apply]
  congr 2
  apply Complex.ext <;> simp [j.apply_apply] <;> ring

section Prod

variable {W : M → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)]

/-- The `(0,1)`-part of a one-form with values in `V x × W x` is the pair of the `(0,1)`-parts of
its components. -/
theorem zeroOnePart_prod (η : TangentSpace I x →L[ℝ] V x) (θ : TangentSpace I x →L[ℝ] W x) :
    j.zeroOnePart (V := fun y ↦ V y × W y) (η.prod θ) =
      (j.zeroOnePart η).prod (j.zeroOnePart θ) := by
  ext v <;> simp [zeroOnePart_apply]

/-- The `(1,0)`-part of a one-form with values in `V x × W x` is the pair of the `(1,0)`-parts of
its components. -/
theorem oneZeroPart_prod (η : TangentSpace I x →L[ℝ] V x) (θ : TangentSpace I x →L[ℝ] W x) :
    j.oneZeroPart (V := fun y ↦ V y × W y) (η.prod θ) =
      (j.oneZeroPart η).prod (j.oneZeroPart θ) := by
  ext v <;> simp [oneZeroPart_apply]

end Prod

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The `(1,0)`-part of a one-form is Tau Ceti's complex-linear part for the pointwise structures
`j.almostComplexStructureAt x` on the tangent space and multiplication by `i` on `V x`, made
continuous by `LinearMap.toContinuousLinearMap`. -/
theorem oneZeroPart_eq_toContinuousLinearMap_complexLinearPart
    (η : TangentSpace I x →L[ℝ] V x) :
    j.oneZeroPart η = LinearMap.toContinuousLinearMap (complexLinearPart
      (j.almostComplexStructureAt x).toLinearMap
      (AlmostComplexStructure.ofComplexModule (V x)).toLinearMap η.toLinearMap) := by
  ext v
  simp [oneZeroPart_apply, complexLinearPart_apply]

/-- The `(0,1)`-part of a one-form is Tau Ceti's complex-antilinear part for the pointwise
structures `j.almostComplexStructureAt x` on the tangent space and multiplication by `i` on
`V x`, made continuous by `LinearMap.toContinuousLinearMap`. -/
theorem zeroOnePart_eq_toContinuousLinearMap_complexAntilinearPart
    (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart η = LinearMap.toContinuousLinearMap (complexAntilinearPart
      (j.almostComplexStructureAt x).toLinearMap
      (AlmostComplexStructure.ofComplexModule (V x)).toLinearMap η.toLinearMap) := by
  ext v
  simp [zeroOnePart_apply, complexAntilinearPart_apply]

end FiniteDimensional

section Normed

open Bundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [∀ x, NormedSpace ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]

/-- For a Riemannian metric on `M` and normed fibres, the `(1,0)`-part of a one-form is the
operator `TauCeti.complexLinearPartContinuousLinearMap` for `j.toEndomorphism x` and
multiplication by `i`, evaluated at the one-form. -/
theorem oneZeroPart_eq_complexLinearPartContinuousLinearMap (η : TangentSpace I x →L[ℝ] W x) :
    j.oneZeroPart η = complexLinearPartContinuousLinearMap (j.toEndomorphism x)
      (Complex.smulIEquiv (W x) : W x →L[ℝ] W x) η := by
  ext v
  simp [oneZeroPart_apply, complexLinearPart_apply]

/-- For a Riemannian metric on `M` and normed fibres, the `(0,1)`-part of a one-form is the
operator `TauCeti.complexAntilinearPartContinuousLinearMap` for `j.toEndomorphism x` and
multiplication by `i`, evaluated at the one-form. -/
theorem zeroOnePart_eq_complexAntilinearPartContinuousLinearMap
    (η : TangentSpace I x →L[ℝ] W x) :
    j.zeroOnePart η = complexAntilinearPartContinuousLinearMap (j.toEndomorphism x)
      (Complex.smulIEquiv (W x) : W x →L[ℝ] W x) η := by
  ext v
  simp [zeroOnePart_apply, complexAntilinearPart_apply]

/-- For a Riemannian metric on `M`, the operator `∂` on functions `f : M → F` into a complex
normed space is the complex-linear part of the differential, the operator
`TauCeti.complexLinearPartContinuousLinearMap` for `j.toEndomorphism x` and multiplication by
`i` on `F`, evaluated at `mvfderiv I f x`. -/
theorem delFunction_eq_complexLinearPartContinuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : M → F) (x : M) :
    j.delFunction f x = complexLinearPartContinuousLinearMap (j.toEndomorphism x)
      (Complex.smulIEquiv F : F →L[ℝ] F) (mvfderiv I f x) := by
  ext v
  simp [delFunction_apply, complexLinearPart_apply, -mvfderiv_apply_eq_mfderiv_apply]

/-- For a Riemannian metric on `M`, the operator `∂bar` on functions `f : M → F` into a complex
normed space is the complex-antilinear part of the differential, the operator
`TauCeti.complexAntilinearPartContinuousLinearMap` for `j.toEndomorphism x` and multiplication
by `i` on `F`, evaluated at `mvfderiv I f x`. -/
theorem dbarFunction_eq_complexAntilinearPartContinuousLinearMap {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : M → F) (x : M) :
    j.dbarFunction f x = complexAntilinearPartContinuousLinearMap (j.toEndomorphism x)
      (Complex.smulIEquiv F : F →L[ℝ] F) (mvfderiv I f x) := by
  ext v
  simp [dbarFunction_apply, complexAntilinearPart_apply, -mvfderiv_apply_eq_mfderiv_apply]

/-- For a metric on `T_x M` for which `j x` preserves norms, the `(1,0)`-part of the rank-one form
`η ⊗ w` has operator norm `‖a‖ ‖w‖ / 2`, where `a = Re η + Im η ∘ j` is the real one-form of
`TauCeti.SmoothAlmostComplexStructure.oneZeroPart_smulRight_apply_eq_re_add_im`. -/
theorem norm_oneZeroPart_smulRight (hj : ∀ v : TangentSpace I x, ‖j x v‖ = ‖v‖)
    (η : TangentSpace I x →L[ℝ] ℂ) (w : W x) :
    ‖j.oneZeroPart (η.smulRight w)‖ =
      ‖Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L j.toEndomorphism x‖ * ‖w‖ / 2 := by
  set a := Complex.reCLM ∘L η + Complex.imCLM ∘L η ∘L j.toEndomorphism x
  set c := Complex.ofRealCLM ∘L a.smulRight (‖w‖ / 2)
  have hf := (j.almostComplexStructureAt x).norm_eq_of_forall_apply_eq_sub_I_mul
    (fun v ↦ by simpa only [almostComplexStructureAt_apply] using hj v) (a.smulRight (‖w‖ / 2))
    (c - Complex.I • (c ∘L j.toEndomorphism x)) (fun v ↦ by simp [c])
  rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (by positivity)] at hf
  rw [mul_div_assoc, ← hf]
  refine ContinuousLinearMap.opNorm_ext _ _ fun v ↦ ?_
  have hL : j.oneZeroPart (η.smulRight w) v = (2⁻¹ * ((a v : ℂ) - Complex.I * a (j x v))) • w :=
    oneZeroPart_smulRight_apply_eq_re_add_im j η w v
  have h : (c - Complex.I • (c ∘L j.toEndomorphism x)) v =
      (a v - Complex.I * a (j x v)) * (‖w‖ / 2 : ℝ) := by
    simp [c]
    ring
  rw [hL, h, norm_smul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  norm_num
  ring

/-- For a metric on `T_x M` for which `j x` preserves norms, the `(0,1)`-part of the rank-one form
`η ⊗ w` has operator norm `‖b‖ ‖w‖ / 2`, where `b = Re η - Im η ∘ j` is the real one-form of
`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_smulRight_apply_eq_re_sub_im`. -/
theorem norm_zeroOnePart_smulRight (hj : ∀ v : TangentSpace I x, ‖j x v‖ = ‖v‖)
    (η : TangentSpace I x →L[ℝ] ℂ) (w : W x) :
    ‖j.zeroOnePart (η.smulRight w)‖ =
      ‖Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L j.toEndomorphism x‖ * ‖w‖ / 2 := by
  have hb : Complex.reCLM ∘L η - Complex.imCLM ∘L η ∘L j.toEndomorphism x =
      Complex.reCLM ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L η +
        Complex.imCLM ∘L ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L η) ∘L j.toEndomorphism x := by
    ext v
    simp [sub_eq_add_neg]
  rw [hb, ← norm_oneZeroPart_smulRight j hj]
  refine ContinuousLinearMap.opNorm_ext _ _ fun v ↦ ?_
  rw [zeroOnePart_smulRight_apply, oneZeroPart_smulRight_apply, norm_smul, norm_smul,
    ← Complex.norm_conj (2⁻¹ * (η v + Complex.I * η (j x v)))]
  simp [sub_eq_add_neg]

/-- If the `(0,1)`-part of a one-form `η` has operator norm at most `κ` times that of its
`(1,0)`-part, then `η` vanishes exactly when its `(1,0)`-part does. -/
theorem eq_zero_iff_oneZeroPart_eq_zero_of_norm_zeroOnePart_le {κ : ℝ}
    {η : TangentSpace I x →L[ℝ] W x} (hκ : ‖j.zeroOnePart η‖ ≤ κ * ‖j.oneZeroPart η‖) :
    η = 0 ↔ j.oneZeroPart η = 0 := by
  refine ⟨fun h ↦ by rw [h, j.oneZeroPart_zero], fun h ↦ ?_⟩
  rw [h, ContinuousLinearMap.opNorm_zero, mul_zero] at hκ
  replace hκ := ContinuousLinearMap.opNorm_zero_iff _ |>.1 (le_antisymm hκ (norm_nonneg _))
  rw [← j.oneZeroPart_add_zeroOnePart η, h, hκ, add_zero]

/-- For a metric on `T_x M` for which `j x` preserves norms, the `(1,0)`-part of a one-form has
operator norm at most that of the one-form. -/
theorem norm_oneZeroPart_le (hj : ∀ v : TangentSpace I x, ‖j x v‖ = ‖v‖)
    (η : TangentSpace I x →L[ℝ] W x) : ‖j.oneZeroPart η‖ ≤ ‖η‖ := by
  rw [oneZeroPart_eq_complexLinearPartContinuousLinearMap]
  exact norm_complexLinearPartContinuousLinearMap_le (fun v ↦ (hj v).le)
    (fun w ↦ by simp [norm_smul]) η

/-- For a metric on `T_x M` for which `j x` preserves norms, the `(0,1)`-part of a one-form has
operator norm at most that of the one-form. -/
theorem norm_zeroOnePart_le (hj : ∀ v : TangentSpace I x, ‖j x v‖ = ‖v‖)
    (η : TangentSpace I x →L[ℝ] W x) : ‖j.zeroOnePart η‖ ≤ ‖η‖ := by
  rw [zeroOnePart_eq_complexAntilinearPartContinuousLinearMap]
  exact norm_complexAntilinearPartContinuousLinearMap_le (fun v ↦ (hj v).le)
    (fun w ↦ by simp [norm_smul]) η

end Normed

section Smooth

open Bundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- The `(1,0)`-projection is a `C^n` map, for `n ≤ ∞`, of the total space of the real hom bundle
of `V`-valued one-forms to itself. -/
theorem contMDiff_totalSpace_oneZeroPart {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] F)) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun p : TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x) ↦
        TotalSpace.mk' (E →L[ℝ] F)
          (E := fun x ↦ TangentSpace I x →L[ℝ] V x) p.proj (j.oneZeroPart p.snd)) := by
  have hid : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] F)) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun p : TotalSpace (E →L[ℝ] F) (fun x ↦ TangentSpace I x →L[ℝ] V x) ↦
        TotalSpace.mk' (E →L[ℝ] F)
          (E := fun x ↦ TangentSpace I x →L[ℝ] V x) p.proj p.snd) := contMDiff_id
  refine (hid.sub_sectionAlong (j.contMDiff_totalSpace_zeroOnePart hn)).congr fun p ↦ ?_
  rw [oneZeroPart_eq_sub_zeroOnePart]

end Smooth

end TauCeti.SmoothAlmostComplexStructure
