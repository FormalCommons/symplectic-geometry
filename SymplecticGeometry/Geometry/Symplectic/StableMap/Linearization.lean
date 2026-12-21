/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Linearization
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.FamilyVariation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Manifold.CauchyRiemann
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Homeomorph.Sigma

/-!
# The Cauchy–Riemann operator on the normalization of a nodal curve

Let `M` be a manifold with a smooth almost complex structure `J`, and let `C : ι → Type*` be a
family of complex curves, the components of the normalization `Σ i, C i` of a nodal curve, each
read as a real surface modelled on `𝓘(ℝ, ℂ)` and carrying the almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)` (multiplication by `i`), as in
Tau Ceti's `TauCeti.IsPrestableMap`.
For a map `u : (Σ i, C i) → M` and a point `z = ⟨i, x⟩` of the normalization,

`∂bar_J u (z) = (du + J ∘ du ∘ j) / 2`

is Tau Ceti's Cauchy–Riemann section `TauCeti.cauchyRiemannSection` of the restriction
`u ∘ Sigma.mk i` at `x` (`SymplecticGeometry.StableMap.delbar`): a real-linear map from the
tangent space of `C i` at `x` to the tangent space of `M` at `u z`. This file only packages
Tau Ceti's section along the components, and derives its properties from Tau Ceti's:

* `SymplecticGeometry.StableMap.delbar_apply_I_smul`: it is antilinear,
  `∂bar_J u (z) (i • v) = - J (∂bar_J u (z) v)`;
* `SymplecticGeometry.StableMap.delbar_eq_zero_iff`: at a point where the restriction to its
  component is differentiable, it vanishes exactly when that restriction is pseudoholomorphic
  there; `SymplecticGeometry.StableMap.forall_delbar_mk_eq_zero_iff` is the version on a component
  and `SymplecticGeometry.StableMap.forall_delbar_eq_zero_iff` the version on the whole
  normalization. Differentiability is needed, since `∂bar_J u` is `0` where the restriction is
  not differentiable (`SymplecticGeometry.StableMap.delbar_eq_zero_of_not_mdifferentiableAt`);
* `SymplecticGeometry.StableMap.delbar_congr_of_eventuallyEq`: at `⟨i, x⟩` it depends only on the
  germ at `x` of the restriction of the map to `C i`;
* `TauCeti.IsPrestableMap.delbar_eq_zero`: a prestable map has vanishing `∂bar_J`.

The half-normalized convention is that of McDuff–Salamon and of Tau Ceti; Pardon's operator in
the thickened equation is read through it (the factor `1/2` changes nothing there, since the
perturbations are arbitrary).

Tau Ceti's coordinate results in `TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann` are about
the zeros of `∂bar_J u` only, since they assume that the map is pseudoholomorphic. For its other
values,
`SymplecticGeometry.StableMap.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_delbar`
reads `∂bar_J u` in the extended charts at `x` and at `u z`: at the chart centre, Tau Ceti's
coordinate operator `TauCeti.cauchyRiemannOperator` (`du ∘ j - J ∘ du`) of the restriction is
`-2 J ∘ ∂bar_J u (z)`, so the local results of
`TauCeti.Geometry.Symplectic.JHolomorphic.Linearization` apply to it. It is the case of one
component of
`TauCeti.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection`, the same
statement for any map between almost complex manifolds.

## The derivative of a family of sections at a zero

To differentiate `∂bar_J` along a family of maps `u t`, one differentiates a family of sections
`s t z : T_z C →L[ℝ] T_{u t z} M` at `t = 0`, whose target fibre moves with `t`. At a zero,
`s 0 z = 0`, the derivative is defined without a connection. Here
`SymplecticGeometry.StableMap.sectionDeriv u s z` is Tau Ceti's
`TauCeti.sectionLinearization` of `t ↦ s t z`, a section along `t ↦ u t z` of Mathlib's bundle
of continuous linear maps from the trivial bundle with fibre `ℂ` to the tangent bundle, taken on
the unit tangent vector of `ℝ` at `0`. Its properties:

* `SymplecticGeometry.StableMap.sectionDeriv_eq_inverse_comp_deriv`: at a zero, it is the
  derivative at `0` of the reading `SymplecticGeometry.StableMap.sectionInChart y u s z` of the
  family in the extended chart of `M` at any `y`, followed by the inverse of the derivative of
  that chart at `u 0 z`; so it does not depend on the chart. This is Tau Ceti's
  `TauCeti.sectionLinearization_eq_symmL_comp`, read through the trivialization at `y`.
  In the chart at `u 0 z` itself, `SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`
  holds without the zero; along a constant family of maps it is the plain derivative of the
  sections (`SymplecticGeometry.StableMap.sectionDeriv_const`);
* `SymplecticGeometry.StableMap.sectionDeriv_add`, `SymplecticGeometry.StableMap.sectionDeriv_smul`
  and `SymplecticGeometry.StableMap.sectionDeriv_zero`: it is real-linear in the family, by the
  linearity of the linearization of a section of any vector bundle
  (`TauCeti.sectionLinearization_add`, `TauCeti.sectionLinearization_smul`, from
  `SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization`), since the reading of
  the family in a chart is its fibre coordinate in the preferred trivialization
  (`SymplecticGeometry.StableMap.trivializationAt_snd_eventuallyEq_sectionInChart`);
* `SymplecticGeometry.StableMap.isComplexAntilinear_sectionDeriv`: at a zero, if the `s t z` are
  antilinear for `J (u t z)`, then so is the derivative, for `J (u 0 z)`: the derivative of the
  factor `J (u t z)` drops out, by Tau Ceti's zero-value product rule
  `TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`.

This is the vertical differential of McDuff and Salamon, Appendix A.3, whose independence of the
trivialization at a zero is Tau Ceti's `TauCeti.sectionLinearization_eq_symmL_comp`.

## The derivative of `∂bar_J` along a family of maps

For a family `u t` of maps from the normalization, jointly `C²` near `(0, x)` on the component
`C i` of `z = ⟨i, x⟩`, the derivative of the family of sections `t ↦ ∂bar_J (u t) (z)` at
`t = 0` is computed in charts, whether or not `∂bar_J (u 0) (z)` vanishes:

* `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv`: read in the
  extended charts `ψ` of `C i` at `x` and `φ` of `M` at `u 0 z`, it is
  `SymplecticGeometry.normalizedCauchyRiemannDeriv` (from
  `SymplecticGeometry.Geometry.Symplectic.JHolomorphic.Linearization`) of the reading
  `φ ∘ u 0 ∘ ψ⁻¹` of `u 0`, in the direction of the reading `∂_t (φ ∘ u t ∘ ψ⁻¹)` of the
  variation at `t = 0`. To prove it, `∂bar_J (u t) (z)` is read for each `t` near `0` in the
  fixed chart `φ`, which is not centred at `u t z`: the derivative of `φ` carries `J` to the
  structure `J.inChart (u 0 z)` read in the chart (Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt_apply_eq_mfderiv`), and the
  derivative of the chart `ψ` of the complex curve `C i` is the identity at `x`. So the reading
  is `J_φ(v t) ∘ CR(v t) / 2` at the chart centre, for the reading `v t` of `u t`, and it is
  differentiable at `t = 0`
  (`SymplecticGeometry.StableMap.differentiableAt_sectionInChart_delbar`).
* `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_normalizedCauchyRiemannLinearization`:
  where `∂bar_J (u 0) (z) = 0`, it is Tau Ceti's half-normalized coordinate linearization
  `TauCeti.normalizedCauchyRiemannLinearization` of that reading, since the coordinate operator
  vanishes at the chart centre, by
  `SymplecticGeometry.StableMap.cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_delbar`.
* `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_of_eventuallyEq`: two such families that
  agree at `t = 0` near `x` on `C i`, and whose variations `∂_t u t ⟨i, y⟩` at `t = 0` agree
  there, give the same derivative of `∂bar_J` at `z`;
  `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_smul_add_smul`: it is real-linear in that
  variation, among families that agree at `t = 0` near `x`.

At a zero of `∂bar_J`, this is the linearized operator `D_u` of McDuff and Salamon, Section 3.1,
written in local coordinates; away from a zero it is the derivative of `∂bar_J` read in the
chart at `u 0 z` (`SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`).

## The thickened operator and its vertical linearization

The thickened Cauchy–Riemann operator is `(u, e) ↦ ∂bar_J u + η u e`, for a parameter `e` in a
real normed space `E` and a perturbation term `η`
(`SymplecticGeometry.StableMap.Perturbation`). This file does not see the thickening data, so `η`
is abstract: for each map `u` and point `z`, a real-linear map `e ↦ η u z e` whose values are
antilinear for `J (u z)`, which may depend on all of `u`, and which is differentiable along
smooth families (`SymplecticGeometry.StableMap.IsSmoothFamily`). Its derivative along the smooth
families through `(u₀, e₀)` is a real-linear function of the variation of `u`
(`SymplecticGeometry.StableMap.variation`) and of `∂_t e t` at `t = 0`; since `η u z` is linear
in `e`, that function depends on `e₀` as well as on `u₀`. The term `e Re (u z) conj`, on maps to
`ℂ`, is an example. The variation is Tau Ceti's variation field `TauCeti.familyVariationField`
of the family at `t = 0` (`SymplecticGeometry.StableMap.variation_def`): at each point, the
velocity `TauCeti.Manifold.curveVelocity` at `0` of the curve of values there
(`SymplecticGeometry.StableMap.variation_apply`). Reparametrizing a family as `t ↦ u (c * t)`
multiplies its variation by `c` (`SymplecticGeometry.StableMap.variation_comp_mul`, from Tau
Ceti's `TauCeti.Manifold.curveVelocity_comp_div`) and keeps a smooth family smooth
(`SymplecticGeometry.StableMap.IsSmoothFamily.comp_mul`). Each `u t` of a smooth family is smooth
on each component (`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_apply`), its value at
each point is smooth in `t` (`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_apply_left`),
and the restriction of a map smooth on each component to `C i` is the smooth map
`SymplecticGeometry.StableMap.componentMap`. On each component, the variation of a
smooth family is a smooth section of the tangent bundle of `M` along `u 0`
(`SymplecticGeometry.StableMap.IsSmoothFamily.contMDiff_variation`, from
`TauCeti.contMDiff_familyVariationField`).

* `SymplecticGeometry.StableMap.linearization`: the vertical linearization along a family
  `t ↦ (u t, e t)`, the derivative `sectionDeriv` of `t ↦ ∂bar_J (u t) + η (u t) (e t)`.
  Restricting to families that take equal values at the two points of each node is left to the
  domain on which regularity is asked;
* `SymplecticGeometry.StableMap.linearization_eq_add`: along a smooth family it is the derivative
  of `∂bar_J` plus that of `η`, by `sectionDeriv_add`, read in the chart at `u 0 z`, so that
  no zero is needed;
* `SymplecticGeometry.StableMap.linearization_eq_of_eq`: along smooth families it depends only on
  `u 0`, `e 0`, the variation of `u` and `∂_t e t` at `t = 0`;
  it is real-linear in the last two
  (`SymplecticGeometry.StableMap.linearization_eq_smul_add_smul`, in
  `SymplecticGeometry.Geometry.Symplectic.StableMap.PerturbationDeriv`);
* `SymplecticGeometry.StableMap.isComplexAntilinear_linearization`: at a zero of the thickened
  operator its values are antilinear (`isComplexAntilinear_sectionDeriv`).
* `SymplecticGeometry.StableMap.Perturbation.comp` and the sum of two perturbation terms: a term
  read on other parameters through a continuous linear map, and the pointwise sum, which makes
  the perturbation terms an additive commutative monoid, so that the terms of several thickening
  data become one term on the product of their parameter spaces.

## Regular points

`SymplecticGeometry.StableMap.IsRegularAt d η u₀ e₀`, for the nodes `d` of the curve: `u₀` is
smooth on each component, `(u₀, e₀)` is a zero of the thickened operator, and every smooth
section along `u₀` with antilinear values
is the vertical linearization along a smooth family through `(u₀, e₀)` whose maps agree at the
two points of each node. Its docstring says how smoothness of a section is read and why the
structure is fixed, so that for a family of structures the parameter is not varied.
`SymplecticGeometry.StableMap.isRegularAt_iff` unfolds it.
`SymplecticGeometry.StableMap.IsRegularAt.of_comp` carries a regular point along a continuous
linear map `g` of parameters: regular for `η.comp g` at `e₀` gives regular for `η` at `g e₀`.
Two cases follow: `SymplecticGeometry.StableMap.IsRegularAt.comp_fst_add_comp_snd`, where a
second term is added on new parameters set to `0`, and
`SymplecticGeometry.StableMap.IsRegularAt.sum_comp_proj`, where one term of a finite family is
regular and the parameters of the others are set to `0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5, the proofs of
  Lemmas 9.2.9 and 9.3.2.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 and Appendix A.3.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.Manifold

section Delbar

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]

variable (J : SmoothAlmostComplexStructure I M)

/-- The **Cauchy–Riemann operator** `∂bar_J u = (du + J ∘ du ∘ j) / 2` of a map `u` from the
normalization `Σ i, C i` of a nodal curve to a manifold with almost complex structure `J`, at the
point `z`: Tau Ceti's Cauchy–Riemann section of the restriction of `u` to the component of `z`,
for the almost complex structure of that component as a complex manifold. It is a real-linear map
from the tangent space of the component at `z` to the tangent space of `M` at `u z`. -/
def delbar (u : (Σ i, C i) → M) (z : Σ i, C i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z) :=
  cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)) J
    (fun x ↦ u ⟨z.1, x⟩) z.2

/-- The definition of the Cauchy–Riemann operator on the normalization. -/
theorem delbar_def (u : (Σ i, C i) → M) (z : Σ i, C i) :
    delbar J u z = cauchyRiemannSection (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1))
      J (fun x ↦ u ⟨z.1, x⟩) z.2 :=
  (rfl)

/-- The Cauchy–Riemann operator on a tangent vector at `⟨i, x⟩`:
`∂bar_J u (v) = (du v + J (du (i • v))) / 2`, the derivative being that of the restriction of `u`
to the component `C i`. -/
theorem delbar_apply (u : (Σ i, C i) → M) (i : ι) (x : C i) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    delbar J u ⟨i, x⟩ v = (2⁻¹ : ℝ) • (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x v +
      J (u ⟨i, x⟩) (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x (Complex.I • (show ℂ from v)))) := by
  rw [delbar_def, cauchyRiemannSection_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace]

/-- The Cauchy–Riemann operator anticommutes with the almost complex structures: it is
complex antilinear from the tangent space of the component, with multiplication by `i`, to the
tangent space of `M`, with `J`. -/
theorem isComplexAntilinear_delbar (u : (Σ i, C i) → M) (z : Σ i, C i) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt (u z)).toLinearMap (delbar J u z).toLinearMap := by
  rw [delbar_def]
  exact isComplexAntilinear_cauchyRiemannSection _ J (fun x ↦ u ⟨z.1, x⟩) z.2

/-- The Cauchy–Riemann operator is antilinear on a tangent vector:
`∂bar_J u (z) (i • v) = - J (∂bar_J u (z) v)`. -/
theorem delbar_apply_I_smul (u : (Σ i, C i) → M) (z : Σ i, C i)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    delbar J u z (Complex.I • (show ℂ from v)) = -J (u z) (delbar J u z v) := by
  rw [delbar_def,
    ← SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (E := ℂ) (M := C z.1)]
  exact cauchyRiemannSection_apply_almostComplexStructure _ J (fun x ↦ u ⟨z.1, x⟩) z.2 v

variable {J}

/-- At a point where the restriction of `u` to its component is not differentiable, the
Cauchy–Riemann operator is `0`, since Mathlib's `mfderiv` is `0` there. -/
theorem delbar_eq_zero_of_not_mdifferentiableAt {u : (Σ i, C i) → M} {i : ι} {x : C i}
    (hu : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x) :
    delbar J u ⟨i, x⟩ = 0 :=
  cauchyRiemannSection_eq_zero_of_not_mdifferentiableAt hu

/-- At a point `⟨i, x⟩` where the restriction of `u` to the component `C i` is differentiable,
the Cauchy–Riemann operator vanishes exactly when that restriction is pseudoholomorphic at `x`. -/
theorem delbar_eq_zero_iff {u : (Σ i, C i) → M} {i : ι} {x : C i}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x) :
    delbar J u ⟨i, x⟩ = 0 ↔
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
        (fun y ↦ u ⟨i, y⟩) x :=
  cauchyRiemannSection_eq_zero_iff hu

/-- If the restriction of `u` to the component `C i` is differentiable, the Cauchy–Riemann
operator vanishes at every point of `C i` exactly when that restriction is pseudoholomorphic. -/
theorem forall_delbar_mk_eq_zero_iff {u : (Σ i, C i) → M} {i : ι}
    (hu : MDifferentiable 𝓘(ℝ, ℂ) I fun y ↦ u ⟨i, y⟩) :
    (∀ x : C i, delbar J u ⟨i, x⟩ = 0) ↔
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
        fun y ↦ u ⟨i, y⟩ := by
  simp only [delbar_def]
  exact (isPseudoholomorphic_iff_forall_cauchyRiemannSection_eq_zero
    (j := SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) (J := J) hu).symm

/-- If `u` is differentiable on every component, its Cauchy–Riemann operator vanishes on the whole
normalization exactly when `u` is pseudoholomorphic on every component. -/
theorem forall_delbar_eq_zero_iff {u : (Σ i, C i) → M}
    (hu : ∀ i, MDifferentiable 𝓘(ℝ, ℂ) I fun y : C i ↦ u ⟨i, y⟩) :
    (∀ z, delbar J u z = 0) ↔
      ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
        fun y ↦ u ⟨i, y⟩ := by
  rw [Sigma.forall]
  exact forall_congr' fun i ↦ forall_delbar_mk_eq_zero_iff (hu i)

/-- The Cauchy–Riemann operator at `⟨i, x⟩` depends only on the germ at `x` of the restriction
of the map to the component `C i`. -/
theorem delbar_congr_of_eventuallyEq {u u' : (Σ i, C i) → M} {i : ι} {x : C i}
    (h : ∀ᶠ y in nhds x, u ⟨i, y⟩ = u' ⟨i, y⟩) :
    delbar J u ⟨i, x⟩ = delbar J u' ⟨i, x⟩ := by
  rw [delbar_def, delbar_def]
  exact Filter.EventuallyEq.cauchyRiemannSection_eq _ J h

/-- **The Cauchy–Riemann operator in charts.** At a point `⟨i, x⟩` where the restriction of `u`
to the component `C i` is differentiable, Tau Ceti's coordinate Cauchy–Riemann operator of that
restriction, written in the extended charts at `x` and at `u ⟨i, x⟩` and taken at the chart
centre, is `-2 J ∘ ∂bar_J u (⟨i, x⟩)`. The factor `-2 J` converts between the two
normalizations: `cauchyRiemannOperator` is `du ∘ j - J ∘ du`, while `∂bar_J u` is
`(du + J ∘ du ∘ j) / 2`. At the chart centre the derivatives of both charts are the identity, so
the two sides are maps between the same spaces. -/
theorem cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_delbar
    {u : (Σ i, C i) → M} {i : ι} {x : C i}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x) :
    cauchyRiemannOperator
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).inChart x
          (extChartAt 𝓘(ℝ, ℂ) x x))
        (J.inChart (u ⟨i, x⟩)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u ⟨i, y⟩)
        (extChartAt 𝓘(ℝ, ℂ) x x) =
      (-2 : ℝ) • (J.toEndomorphism (u ⟨i, x⟩)).comp (delbar J u ⟨i, x⟩) := by
  have h := cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_cauchyRiemannSection
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J hu
  rw [delbar_def]
  exact h

end Delbar

section SectionDeriv

open Bundle

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I 1 M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]

/-- A family `s t z : T_z C →L[ℝ] T_{u t z} M` of maps along a family `u t` of maps from the
normalization, read in the extended chart of `M` at `y`: at `t`, the map `s t z` followed by the
derivative of that chart at `u t z`, a map `ℂ →L[ℝ] E'` whose type no longer depends on `t`. -/
def sectionInChart (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    ℂ →L[ℝ] E' :=
  (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z)

omit [IsManifold I 1 M] in
/-- The definition of the reading of a family of sections in a chart. -/
theorem sectionInChart_def (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    sectionInChart y u s z t = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The chart reading of a family of sections on a vector: the image of `s t z v` under the
derivative of the extended chart at `y`. -/
theorem sectionInChart_apply (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    sectionInChart y u s z t v = mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z) (s t z v) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The chart reading of a sum of families is the sum of their chart readings. -/
theorem sectionInChart_add (y : M) (u : ℝ → (Σ i, C i) → M)
    (s s' : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ s t z + s' t z) z =
      fun t ↦ sectionInChart y u s z t + sectionInChart y u s' z t :=
  funext fun _ ↦ ContinuousLinearMap.comp_add _ _ _

omit [IsManifold I 1 M] in
/-- The chart reading of a real multiple of a family is that multiple of its chart reading. -/
theorem sectionInChart_smul (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (c : ℝ) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ c • s t z) z = fun t ↦ c • sectionInChart y u s z t := by
  funext t
  ext v
  exact map_smul (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)) c (s t z v)

omit [IsManifold I 1 M] in
/-- The chart reading of a finite sum of families is the sum of their chart readings. -/
theorem sectionInChart_sum {κ : Type*} (S : Finset κ) (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : κ → ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ ∑ k ∈ S, s k t z) z =
      fun t ↦ ∑ k ∈ S, sectionInChart y u (s k) z t :=
  funext fun _ ↦ map_sum (ContinuousLinearMap.compL ℝ ℂ E' E' (mfderiv I _ _ _)) _ S

/-- The **derivative at `t = 0` of a family of sections** `s t z : T_z C →L[ℝ] T_{u t z} M` over
the normalization, at the point `z`: a map `T_z C →L[ℝ] T_{u 0 z} M`. It is Tau Ceti's
linearization of `t ↦ s t z`, as a section along `t ↦ u t z` of the bundle of continuous linear
maps from the trivial bundle with fibre `ℂ` to the tangent bundle of `M`, on the unit tangent
vector of `ℝ` at `0`. At a zero, `s 0 z = 0`, it does not depend on the chart in which it is
computed (`sectionDeriv_eq_inverse_comp_deriv`). -/
def sectionDeriv (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z) :=
  sectionLinearization 𝓘(ℝ) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (fun t ↦ u t z) (fun t ↦ s t z) 0 (1 : ℝ)

/-- The definition of the derivative of a family of sections. -/
theorem sectionDeriv_def (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionDeriv u s z = sectionLinearization 𝓘(ℝ) (F := ℂ →L[ℝ] E')
      (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (fun t ↦ u t z) (fun t ↦ s t z) 0
        (1 : ℝ) :=
  (rfl)

variable {u : ℝ → (Σ i, C i) → M}
  {s s' : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)} {z : Σ i, C i}

/-- Near `t = 0`, the fibre coordinate of `t ↦ s t z` in the preferred trivialization at `y` of
the bundle of continuous linear maps from the trivial bundle with fibre `ℂ` to the tangent bundle
is the reading of the family in the extended chart of `M` at `y`, for a family along a family of
maps continuous at `0` with `u 0 z` in the chart at `y`. -/
theorem trivializationAt_snd_eventuallyEq_sectionInChart (y : M)
    (hy : u 0 z ∈ (chartAt H' y).source) (hu : ContinuousAt (fun t ↦ u t z) 0) :
    (fun t ↦ (trivializationAt (ℂ →L[ℝ] E') (fun x ↦ Trivial M ℂ x →L[ℝ] TangentSpace I x) y
      ⟨u t z, s t z⟩).2) =ᶠ[nhds 0] sectionInChart y u s z := by
  filter_upwards [hu.preimage_mem_nhds ((chartAt H' y).open_source.mem_nhds hy)] with t ht
  exact TangentBundle.trivializationAt_hom_trivial_snd (F := ℂ) y ht (s t z)

/-- **The derivative of a family of sections in a chart.** At a zero, `s 0 z = 0`, of a family
along a family of maps continuous at `0`, if the reading of the family in the extended chart of
`M` at `y` is differentiable at `0`, the derivative of the family is the derivative of that
reading at `0`, followed by the inverse of the derivative of the chart at `u 0 z`, for every `y`
whose chart contains `u 0 z`. In particular it does not depend on `y`. -/
theorem sectionDeriv_eq_inverse_comp_deriv (y : M) (hy : u 0 z ∈ (chartAt H' y).source)
    (hu : ContinuousAt (fun t ↦ u t z) 0) (hs : DifferentiableAt ℝ (sectionInChart y u s z) 0)
    (h0 : s 0 z = 0) :
    sectionDeriv u s z = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u 0 z)).inverse.comp
      (deriv (sectionInChart y u s z) 0 :) := by
  set e := trivializationAt (ℂ →L[ℝ] E') (fun x ↦ Trivial M ℂ x →L[ℝ] TangentSpace I x) y
  have he : u 0 z ∈ e.baseSet := by simpa [e] using hy
  have hev : (fun t ↦ (e ⟨u t z, s t z⟩).2) =ᶠ[nhds 0] sectionInChart y u s z :=
    trivializationAt_snd_eventuallyEq_sectionInChart y hy hu
  rw [sectionDeriv_def, sectionLinearization_eq_symmL_comp hu he
    (hs.mdifferentiableAt.congr_of_eventuallyEq hev) h0, hev.mvfderiv_eq]
  exact (congrArg (e.symmL ℝ (u 0 z)) (mvfderiv_apply_one_eq_deriv _ _)).trans
    (TangentBundle.symmL_trivializationAt_hom_trivial_apply y hy _)

/-- In the extended chart of `M` at `u 0 z`, whose derivative at `u 0 z` is the identity, the
derivative of a family of sections along a family of maps continuous at `0` is the derivative at
`0` of the reading of the family in that chart, both read as maps `ℂ →L[ℝ] E'`. This needs
neither a zero nor differentiability: it is the definition, read in this chart. -/
theorem sectionDeriv_eq_deriv_self (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionDeriv u s z = (deriv (sectionInChart (u 0 z) u s z) 0 :) := by
  have hx := mem_chart_source H' (u 0 z)
  have hev := trivializationAt_snd_eventuallyEq_sectionInChart (s := s) (u 0 z) hx hu
  rw [sectionDeriv_def, sectionLinearization_def (IM := 𝓘(ℝ, ℝ)) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (b := fun t ↦ u t z)
    (s := fun t ↦ s t z) (x := 0), hev.mvfderiv_eq]
  refine (congrArg (Trivialization.symmL ℝ _ (u 0 z)) (mvfderiv_apply_one_eq_deriv _ _)).trans ?_
  rw [TangentBundle.symmL_trivializationAt_hom_trivial_apply _ hx]
  -- The derivative of the chart at its centre is the identity, and so is its inverse.
  have hinv (w : E') : (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u 0 z)).inverse w = w := by
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).inverse_apply_eq.2 ?_
    rw [mfderiv_extChartAt_self]
    exact (ContinuousLinearMap.id_apply w).symm
  ext w
  exact (ContinuousLinearMap.comp_apply _ _ _).trans (hinv _)

/-- Along a constant family of maps `t ↦ u₀`, the derivative of a family of sections `s t` along
`u₀` is the derivative at `0` of `t ↦ s t z`, read as a map `ℝ → ℂ →L[ℝ] E'`. -/
theorem sectionDeriv_const (u₀ : (Σ i, C i) → M)
    (s : ∀ (_ : ℝ) z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z)) (z : Σ i, C i) :
    sectionDeriv (fun _ ↦ u₀) s z = (deriv (F := ℂ →L[ℝ] E') (fun t ↦ s t z) 0 :) := by
  -- In the chart at `u₀ z`, whose derivative there is the identity, the reading is `s · z`.
  have hread : sectionInChart (u₀ z) (fun _ : ℝ ↦ u₀) s z = fun t ↦ s t z := by
    funext t
    rw [sectionInChart_def, mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_comp _
  rw [sectionDeriv_eq_deriv_self continuousAt_const, hread]

/-- The derivative of a sum of families of sections is the sum of their derivatives, for families
along a family of maps continuous at `0` whose readings in the chart at `u 0 z` are
differentiable at `0`. -/
theorem sectionDeriv_add (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0)
    (hs' : DifferentiableAt ℝ (sectionInChart (u 0 z) u s' z) 0) :
    sectionDeriv u (fun t z ↦ s t z + s' t z) z = sectionDeriv u s z + sectionDeriv u s' z := by
  have hx := mem_chart_source H' (u 0 z)
  have h := sectionLinearization_add (I := 𝓘(ℝ)) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) hu
    (hs.mdifferentiableAt.congr_of_eventuallyEq
      (trivializationAt_snd_eventuallyEq_sectionInChart (u 0 z) hx hu))
    (hs'.mdifferentiableAt.congr_of_eventuallyEq
      (trivializationAt_snd_eventuallyEq_sectionInChart (u 0 z) hx hu))
  -- The fibres `TangentSpace 𝓘(ℝ, ℂ) z.2` of `s` and `Trivial M ℂ (u t z)` of the bundle are both
  -- `ℂ`, so `h` applies to `sectionDeriv` only up to that identification.
  exact (congrArg (fun L ↦ L (1 : ℝ)) h).trans (IsAddApply.add_apply _ _ _)

/-- The derivative of a real multiple of a family of sections is that multiple of its
derivative, for a family along a family of maps continuous at `0`. -/
theorem sectionDeriv_smul (hu : ContinuousAt (fun t ↦ u t z) 0) (c : ℝ) :
    sectionDeriv u (fun t z ↦ c • s t z) z = c • sectionDeriv u s z := by
  -- As in `sectionDeriv_add`, the fibres of `s` and of the bundle agree only up to unfolding.
  exact (congrArg (fun L ↦ L (1 : ℝ)) (sectionLinearization_smul (I := 𝓘(ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y)
    (s := fun t ↦ s t z) hu c)).trans (IsSMulApply.smul_apply _ _ _)

/-- The zero family of sections, along a family of maps continuous at `0`, has derivative `0`. -/
@[simp]
theorem sectionDeriv_zero (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionDeriv (I := I) u (fun _ _ ↦ 0) z = 0 :=
  congrArg (fun L ↦ L (1 : ℝ)) (sectionLinearization_zero (IM := 𝓘(ℝ, ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (x := 0) hu)

/-- **The derivative of a family of antilinear sections is antilinear.** Let `s` be a family of
sections, with a zero at `t = 0`, along a family of maps continuous at `0`. If, for `t` near `0`,
each `s t z` is complex antilinear from `j` to `J (u t z)`, then its derivative is complex
antilinear from `j` to `J (u 0 z)`. The variation of `J (u t z)` contributes nothing, since
`s 0 z = 0`. -/
theorem isComplexAntilinear_sectionDeriv [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M)
    {j : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2}
    (hu : ContinuousAt (fun t ↦ u t z) 0) (h0 : s 0 z = 0)
    (hj : ∀ᶠ t in nhds 0,
      IsComplexAntilinear j (J.almostComplexStructureAt (u t z)).toLinearMap (s t z).toLinearMap) :
    IsComplexAntilinear j (J.almostComplexStructureAt (u 0 z)).toLinearMap
      (sectionDeriv u s z).toLinearMap := by
  set A := sectionInChart (u 0 z) u s z with hA
  by_cases hs : DifferentiableAt ℝ A 0
  swap
  · rw [sectionDeriv_eq_deriv_self hu, ← hA, deriv_zero_of_not_differentiableAt hs,
      ContinuousLinearMap.toLinearMap_zero]
    exact isComplexAntilinear_zero
  -- `Jc t` is `J (u t z)` read in the extended chart at `u 0 z`.
  set Jc : ℝ → E' →L[ℝ] E' := fun t ↦ J.inChart (u 0 z) (extChartAt I (u 0 z) (u t z))
  have hsrc : ∀ᶠ t in nhds 0, u t z ∈ (extChartAt I (u 0 z)).source :=
    hu.preimage_mem_nhds ((isOpen_extChartAt_source (u 0 z)).mem_nhds (mem_extChartAt_source _))
  have hJc : ContinuousAt Jc 0 := by
    have hc : ContinuousAt (fun t ↦ extChartAt I (u 0 z) (u t z)) 0 :=
      (continuousAt_extChartAt (u 0 z)).comp (f := fun t ↦ u t z) hu
    rw [← continuousWithinAt_univ]
    refine ((J.contDiffOn_inChart (u 0 z)).continuousOn _
      (mem_extChartAt_target (u 0 z))).comp_of_preimage_mem_nhdsWithin_of_eq
        hc.continuousWithinAt ?_ rfl
    rw [nhdsWithin_univ]
    filter_upwards [hsrc] with t ht using (extChartAt I (u 0 z)).map_source ht
  -- Near `0`, the antilinearity of `s t z` reads `A t (j v) = -Jc t (A t v)` in the chart.
  have hkey : ∀ᶠ t in nhds 0, ∀ v, A t (j v) = -(Jc t (A t v)) := by
    filter_upwards [hj, hsrc] with t ht hb v
    have h := ht.apply v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
    simp only [ContinuousLinearMap.coe_coe] at h
    -- The inverse chart derivative undoes the chart derivative.
    have hc : mfderivWithin 𝓘(ℝ, E') I (extChartAt I (u 0 z)).symm (Set.range I)
        (extChartAt I (u 0 z) (u t z))
          (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u t z) (s t z v)) = s t z v := by
      have := congrArg (fun L ↦ L (s t z v))
        (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hb)
      -- `this` is the claim up to `ContinuousLinearMap.comp_apply` and
      -- `ContinuousLinearMap.id_apply`, which neither `rw` nor `simp` can use here: the two sides
      -- are vectors of tangent spaces at `u t z` and at its image under the chart and its inverse.
      exact this
    refine (sectionInChart_apply _ _ _ _ _ _).trans
      ((congrArg _ h).trans ((map_neg _ _).trans (congrArg Neg.neg ?_)))
    refine Eq.symm ((J.inChart_extChartAt_apply_eq_mfderiv _ hb _).trans ?_)
    exact congrArg (fun w ↦ mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u t z) (J (u t z) w))
      ((congrArg _ (sectionInChart_apply _ _ _ _ _ _)).trans hc)
  have hA0 : A 0 = 0 := by
    rw [hA, sectionInChart_def, h0]
    exact ContinuousLinearMap.comp_zero _
  have hJc0 : Jc 0 = J.toEndomorphism (u 0 z) := J.inChart_extChartAt_self (u 0 z)
  have hderiv (v : TangentSpace 𝓘(ℝ, ℂ) z.2) : deriv A 0 (j v) = -(J (u 0 z) (deriv A 0 v)) := by
    have happ (w : ℂ) : deriv (fun t ↦ A t w) 0 = deriv A 0 w := by
      rw [deriv_clm_apply hs (differentiableAt_const w), deriv_const, map_zero, add_zero]
    have hg : DifferentiableAt ℝ (fun t ↦ A t v) 0 := hs.clm_apply (differentiableAt_const _)
    have hfg : (fun t ↦ (-Jc t) (A t v)) =ᶠ[nhds 0] fun t ↦ A t (j v) := by
      filter_upwards [hkey] with t ht
      exact (ht v).symm
    have h := congrArg (fun L ↦ L (1 : ℝ)) (mvfderiv_eq_comp_of_eventuallyEq_clm_apply hfg
      hJc.neg hg.mdifferentiableAt ((congrArg (fun L : ℂ →L[ℝ] E' ↦ L v) hA0).trans (zero_apply v)))
    simp only [mvfderiv_apply_one_eq_deriv] at h
    refine (happ (j v)).symm.trans (h.trans ((congrArg (-Jc 0)
      (mvfderiv_apply_one_eq_deriv _ _)).trans ?_))
    exact (congrArg (fun w ↦ -(Jc 0 w)) (happ v)).trans
      (congrArg (fun L : E' →L[ℝ] E' ↦ -(L (deriv A 0 v))) hJc0)
  rw [sectionDeriv_eq_deriv_self hu, ← hA]
  refine isComplexAntilinear_of_apply fun v ↦ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact hderiv v

end SectionDeriv

section DelbarDeriv

open Filter
open scoped Topology

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] {u : ℝ → (Σ i, C i) → M} {i : ι} {x : C i}

/-- At a time `t` where the restriction of `u t` to `C i` is differentiable at `x` and
`u t ⟨i, x⟩` lies in the chart of `M` at `u 0 ⟨i, x⟩`, the reading of `∂bar_J (u t)` at `⟨i, x⟩`
in that chart is `(dv + J_φ(v) ∘ dv ∘ i) / 2` at the chart centre, for the reading `v` of `u t`
in the charts at `x` and at `u 0 ⟨i, x⟩` and the structure `J_φ` read in the second chart. -/
private theorem sectionInChart_delbar_apply (J : SmoothAlmostComplexStructure I M) {t : ℝ}
    (hs : u t ⟨i, x⟩ ∈ (extChartAt I (u 0 ⟨i, x⟩)).source)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u t ⟨i, y⟩) x) (w : TangentSpace 𝓘(ℝ, ℂ) x) :
    sectionInChart (u 0 ⟨i, x⟩) u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ t w =
      (2⁻¹ : ℝ) • (fderiv ℝ (extChartAt I (u 0 ⟨i, x⟩) ∘ (fun y ↦ u t ⟨i, y⟩) ∘
          (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x) w +
        J.inChart (u 0 ⟨i, x⟩) (extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩))
          (fderiv ℝ (extChartAt I (u 0 ⟨i, x⟩) ∘ (fun y ↦ u t ⟨i, y⟩) ∘
            (extChartAt 𝓘(ℝ, ℂ) x).symm) (extChartAt 𝓘(ℝ, ℂ) x x)
              ((Complex.I • ContinuousLinearMap.id ℝ ℂ) w))) := by
  -- The derivative of `u t` on `C i` at `x`, read in the charts at `x` and at `u 0 ⟨i, x⟩`.
  have h1 (a : TangentSpace 𝓘(ℝ, ℂ) x) :
      mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u t ⟨i, x⟩)
        (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u t ⟨i, y⟩) x a) =
      fderiv ℝ (extChartAt I (u 0 ⟨i, x⟩) ∘ (fun y ↦ u t ⟨i, y⟩) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        (extChartAt 𝓘(ℝ, ℂ) x x) a := by
    have hs' : u t ⟨i, x⟩ ∈ (chartAt H' (u 0 ⟨i, x⟩)).source := by rwa [← extChartAt_source I]
    have h := mfderiv_comp x (mdifferentiableAt_extChartAt hs') hd
    rw [((mdifferentiableAt_extChartAt hs').comp x hd).mfderiv_eq_fderiv_extChartAt_conj rfl,
      extChartAt_model_space_eq_id] at h
    exact congr($h a).symm
  -- The derivative of the chart intertwines `J` with the structure read in the chart.
  have hJ (a : TangentSpace I (u t ⟨i, x⟩)) :
      mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u t ⟨i, x⟩) (J (u t ⟨i, x⟩) a) =
        J.inChart (u 0 ⟨i, x⟩) (extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩))
          (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u t ⟨i, x⟩) a) := by
    have hc := congr($(mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hs) a)
    exact (congrArg (fun b ↦ mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u t ⟨i, x⟩)
      (J (u t ⟨i, x⟩) b)) hc.symm).trans (J.inChart_extChartAt_apply_eq_mfderiv _ hs _).symm
  refine (sectionInChart_apply (u 0 ⟨i, x⟩) u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ t w).trans ?_
  -- `TangentSpace 𝓘(ℝ, ℂ) x` is `ℂ` by definition; `show` gives `w` that type, so that
  -- multiplication by `Complex.I` applies to it.
  rw [delbar_apply J (u t) i x w, map_smul, map_add, hJ, h1,
    show (Complex.I • ContinuousLinearMap.id ℝ ℂ) w = Complex.I • (show ℂ from w) from
      smul_apply ..]
  -- `rw [h1]` misses the second occurrence, whose argument `Complex.I • w` is typed as `ℂ`
  -- rather than as a tangent space; `congr` matches it up to that definitional equality.
  congr 3
  exact h1 _

omit [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] in
/-- The reading `(t, w) ↦ φ (u t ⟨i, ψ⁻¹ w⟩)` of a family of maps in the extended charts `ψ` of
`C i` at `x` and `φ` of `M` at `u 0 ⟨i, x⟩` is jointly `C²` near `(0, ψ x)` when the family is
jointly `C²` near `(0, x)` on `C i`. -/
theorem contDiffAt_uncurry_extChartAt [I.Boundaryless]
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x)) :
    ContDiffAt ℝ 2 (Function.uncurry fun t w ↦
      extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩))
      (0, extChartAt 𝓘(ℝ, ℂ) x x) := by
  have h := ((contMDiffAt_extChartAt (x := u 0 ⟨i, x⟩)).comp (0, x)
    hu).contDiffAt_comp_prod_extChartAt_symm
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    Function.comp_apply] at h
  -- `h` is the claim with `Function.uncurry` unfolded.
  exact h

/-- Near `t = 0`, the reading of `∂bar_J (u t)` at `⟨i, x⟩` in the chart `φ` of `M` at
`u 0 ⟨i, x⟩` is `J_φ(v t) ∘ CR(v t) / 2` at the chart centre, for the reading `v t` of `u t` in
the charts `ψ` at `x` and `φ`, the structure `J_φ` read in `φ`, and Tau Ceti's coordinate
Cauchy–Riemann operator `CR` for multiplication by `i`. -/
theorem sectionInChart_delbar_eventuallyEq [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x)) :
    sectionInChart (u 0 ⟨i, x⟩) u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =ᶠ[𝓝 0] fun t ↦
      (2⁻¹ : ℝ) • (J.inChart (u 0 ⟨i, x⟩) (extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩))).comp
        (cauchyRiemannOperator (Complex.I • ContinuousLinearMap.id ℝ ℂ)
          (J.inChart (u 0 ⟨i, x⟩))
          (fun w ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩))
          (extChartAt 𝓘(ℝ, ℂ) x x)) := by
  set φ := extChartAt I (u 0 ⟨i, x⟩)
  set ψ := extChartAt 𝓘(ℝ, ℂ) x
  set Jc := J.inChart (u 0 ⟨i, x⟩)
  set v : ℝ → ℂ → E' := fun t w ↦ φ (u t ⟨i, ψ.symm w⟩) with hv
  have hux (t : ℝ) : v t (ψ x) = φ (u t ⟨i, x⟩) := by simp only [hv, ψ, extChartAt_to_inv]
  have hcont : ContinuousAt (fun t ↦ u t ⟨i, x⟩) 0 :=
    (ContMDiffAt.curry_left (f := fun t y ↦ u t ⟨i, y⟩) hu).continuousAt
  have hsrc : ∀ᶠ t in 𝓝 0, u t ⟨i, x⟩ ∈ φ.source :=
    hcont.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u t ⟨i, y⟩) x := by
    have ht : Tendsto (fun t : ℝ ↦ (t, x)) (𝓝 0) (𝓝 (0, x)) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [ht.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by decide)).1 hu)]
      with t ht
    exact (ContMDiffAt.curry_right (f := fun t y ↦ u t ⟨i, y⟩) ht).mdifferentiableAt (by decide)
  filter_upwards [hsrc, hdiff] with t hs hd
  -- The right side is `J_φ(v t) ∘ CR(v t) / 2` with `v` unfolded.
  change _ = (2⁻¹ : ℝ) • (Jc (φ (u t ⟨i, x⟩))).comp
    (cauchyRiemannOperator (Complex.I • ContinuousLinearMap.id ℝ ℂ) Jc (v t) (ψ x))
  have hs' (w : E') : Jc (v t (ψ x)) (Jc (v t (ψ x)) w) = -w := by
    rw [hux]
    exact J.inChart_inChart _ (φ.map_source hs) w
  ext w
  have hkey : sectionInChart (u 0 ⟨i, x⟩) u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ t w =
      (2⁻¹ : ℝ) • (fderiv ℝ (v t) (ψ x) w + Jc (v t (ψ x))
        (fderiv ℝ (v t) (ψ x) ((Complex.I • ContinuousLinearMap.id ℝ ℂ) w))) := by
    rw [hux]
    exact sectionInChart_delbar_apply J hs hd w
  rw [hkey, ← hux]
  simp [cauchyRiemannOperator_apply, hs', add_comm]

/-- The reading of `t ↦ ∂bar_J (u t)` at `⟨i, x⟩` in the extended chart of `M` at
`u 0 ⟨i, x⟩` is differentiable at `t = 0`, for a family `u t` of maps from the normalization that
is jointly `C²` near `(0, x)` on the component `C i`. -/
theorem differentiableAt_sectionInChart_delbar [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x)) :
    DifferentiableAt ℝ (sectionInChart (u 0 ⟨i, x⟩) u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩) 0 := by
  set ψ := extChartAt 𝓘(ℝ, ℂ) x
  set Jc := J.inChart (u 0 ⟨i, x⟩)
  set v : ℝ → ℂ → E' := fun t w ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, ψ.symm w⟩)
  have hv2 : ContDiffAt ℝ 2 (Function.uncurry v) (0, ψ x) := contDiffAt_uncurry_extChartAt hu
  -- The base point `v 0 (ψ x)` is the reading of `u 0` at the chart centre by definition.
  have hJ0 : DifferentiableAt ℝ Jc (v 0 (ψ x)) :=
    J.differentiableAt_inChart_writtenInExtChartAt (fun y ↦ u 0 ⟨i, y⟩) x
  have hvx : DifferentiableAt ℝ (fun t ↦ v t (ψ x)) 0 :=
    DifferentiableAt.comp (g := Function.uncurry v) (f := fun t : ℝ ↦ (t, ψ x)) 0
      (hv2.differentiableAt (by norm_num))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (ψ x)).differentiableAt
  have hcr := differentiableAt_cauchyRiemannOperator (Complex.I • ContinuousLinearMap.id ℝ ℂ)
    (fun _ ↦ Jc) v 0 (ψ x) hv2 (hJ0.comp (0, v 0 (ψ x)) differentiableAt_snd)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (sectionInChart_delbar_eventuallyEq J hu)
  have hux (t : ℝ) : v t (ψ x) = extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩) := by
    simp only [v, ψ, extChartAt_to_inv]
  simp_rw [← hux]
  exact ((hJ0.comp 0 hvx).clm_comp hcr).const_smul (2⁻¹ : ℝ)

/-- **The derivative of `∂bar_J` along a family of maps, in charts.** Let `u t` be a family of
maps from the normalization to `M`, jointly `C²` near `(0, x)` on the component `C i`. Then the
derivative at `t = 0` of `∂bar_J (u t)` at `⟨i, x⟩` (`sectionDeriv`) is
`normalizedCauchyRiemannDeriv`, read in the extended charts `ψ` of `C i` at `x` and `φ` of `M`
at `u 0 ⟨i, x⟩`: that of the reading of `u 0`, for multiplication by `i` on `ℂ` and the
structure `J` read in the chart, in the direction of the reading `w ↦ ∂_t (φ ∘ u t ∘ ψ⁻¹) w` at
`t = 0` of the variation, and taken at the chart centre. `∂bar_J (u 0)` need not vanish at
`⟨i, x⟩`. -/
theorem sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x)) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      normalizedCauchyRiemannDeriv (Complex.I • ContinuousLinearMap.id ℝ ℂ)
        (J.inChart (u 0 ⟨i, x⟩)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩)
        (fun w ↦ deriv (fun t ↦
          extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩)) 0)
        (extChartAt 𝓘(ℝ, ℂ) x x) := by
  set ψ := extChartAt 𝓘(ℝ, ℂ) x
  set Jc := J.inChart (u 0 ⟨i, x⟩)
  set v : ℝ → ℂ → E' := fun t w ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, ψ.symm w⟩)
  have hux (t : ℝ) : v t (ψ x) = extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, x⟩) := by
    simp only [v, ψ, extChartAt_to_inv]
  have hcont : ContinuousAt (fun t ↦ u t ⟨i, x⟩) 0 :=
    (ContMDiffAt.curry_left (f := fun t y ↦ u t ⟨i, y⟩) hu).continuousAt
  -- The base point `v 0 (ψ x)` is the reading of `u 0` at the chart centre by definition.
  have hJ0 : DifferentiableAt ℝ Jc (v 0 (ψ x)) :=
    J.differentiableAt_inChart_writtenInExtChartAt (fun y ↦ u 0 ⟨i, y⟩) x
  have h := fderiv_inv_two_smul_comp_cauchyRiemannOperator (Complex.I • ContinuousLinearMap.id ℝ ℂ)
    Jc v 0 (ψ x) (contDiffAt_uncurry_extChartAt hu) hJ0 1
  simp only [fderiv_apply_one_eq_deriv, hux] at h
  rw [sectionDeriv_eq_deriv_self hcont, (sectionInChart_delbar_eventuallyEq J hu).deriv_eq, h]
  -- `v 0` is `writtenInExtChartAt 𝓘(ℝ, ℂ) I x (fun y ↦ u 0 ⟨i, y⟩)` by definition.
  rfl

/-- **The derivative of `∂bar_J` along a family of maps at a zero, in charts.** Let `u t` be a
family of maps from the normalization to `M`, jointly `C²` near `(0, x)` on the component `C i`,
such that `∂bar_J (u 0)` vanishes at `⟨i, x⟩`. Then the derivative at `t = 0` of `∂bar_J (u t)`
at `⟨i, x⟩` (`sectionDeriv`) is Tau Ceti's half-normalized coordinate linearization
`normalizedCauchyRiemannLinearization`, read in the extended charts of `C i` at `x` and of `M` at
`u 0 ⟨i, x⟩`: that of the reading of `u 0`, for multiplication by `i` on `ℂ` and the structure
`J` read in the chart, applied to the reading `w ↦ ∂_t (φ ∘ u t ∘ ψ⁻¹) w` at `t = 0` of the
variation, and taken at the chart centre. Near the chart centre, the reading of the variation is
the variation `∂_t u t ⟨i, y⟩` carried by the derivative of the chart `φ`
(`ContMDiffAt.eventually_deriv_extChartAt_apply_eq`). -/
theorem sectionDeriv_delbar_eq_normalizedCauchyRiemannLinearization [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x))
    (h0 : delbar J (u 0) ⟨i, x⟩ = 0) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      normalizedCauchyRiemannLinearization (Complex.I • ContinuousLinearMap.id ℝ ℂ)
        (J.inChart (u 0 ⟨i, x⟩)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩)
        (fun w ↦ deriv (fun t ↦
          extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩)) 0)
        (extChartAt 𝓘(ℝ, ℂ) x x) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun y ↦ u 0 ⟨i, y⟩) x :=
    (ContMDiffAt.curry_right (f := fun t y ↦ u t ⟨i, y⟩) hu).mdifferentiableAt (by decide)
  -- The coordinate Cauchy–Riemann operator of `u 0` vanishes at the chart centre.
  have hhol := cauchyRiemannOperator_writtenInExtChartAt_eq_neg_two_smul_delbar (J := J) hd
  rw [SmoothAlmostComplexStructure.inChart_ofComplexManifold (mem_extChartAt_target x), h0,
    ContinuousLinearMap.comp_zero, smul_zero] at hhol
  rw [sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu,
    normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization hhol]

/-- **The derivative of `∂bar_J` is linear in the variation.** Let `u`, `u₁` and `u₂` be families
of maps from the normalization to `M`, jointly `C²` near `(0, x)` on the component `C i`. If, for
`y` near `x` in `C i`, the three agree at `t = 0` and the variation `∂_t u t ⟨i, y⟩` at `t = 0` is
`a` times that of `u₁` plus `b` times that of `u₂`, then the derivative at `t = 0` of
`∂bar_J (u t)` at `⟨i, x⟩` is `a` times that of `∂bar_J (u₁ t)` plus `b` times that of
`∂bar_J (u₂ t)`. `∂bar_J (u 0)` need not vanish at `⟨i, x⟩`. -/
theorem sectionDeriv_delbar_eq_smul_add_smul [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M) {u₁ u₂ : ℝ → (Σ i, C i) → M} (a b : ℝ)
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x))
    (hu₁ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u₁ p.1 ⟨i, p.2⟩) (0, x))
    (hu₂ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u₂ p.1 ⟨i, p.2⟩) (0, x))
    (heq : ∀ᶠ y in 𝓝 x, u₁ 0 ⟨i, y⟩ = u 0 ⟨i, y⟩ ∧ u₂ 0 ⟨i, y⟩ = u 0 ⟨i, y⟩ ∧
      curveVelocity I (fun t ↦ u t ⟨i, y⟩) 0 =
        HAdd.hAdd (α := TangentSpace I (u 0 ⟨i, y⟩)) (β := TangentSpace I (u 0 ⟨i, y⟩))
          (a • curveVelocity I (fun t ↦ u₁ t ⟨i, y⟩) 0)
          (b • curveVelocity I (fun t ↦ u₂ t ⟨i, y⟩) 0)) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u 0 ⟨i, x⟩))
        (β := TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u 0 ⟨i, x⟩))
        (a • sectionDeriv u₁ (fun t z ↦ delbar J (u₁ t) z) ⟨i, x⟩)
        (b • sectionDeriv u₂ (fun t z ↦ delbar J (u₂ t) z) ⟨i, x⟩) := by
  set ψ := extChartAt 𝓘(ℝ, ℂ) x
  have hψ : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ψ, extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  -- The reading `w ↦ ∂_t (φ ∘ u' t ∘ ψ⁻¹) w` of the variation of a family `u'` jointly `C²` near
  -- `(0, x)`, in the chart `φ` at `u' 0 ⟨i, x⟩`, is differentiable at `ψ x`.
  have hdir {u' : ℝ → (Σ i, C i) → M}
      (hu' : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u' p.1 ⟨i, p.2⟩) (0, x)) :
      DifferentiableAt ℝ (fun w ↦ deriv (fun t ↦
        extChartAt I (u' 0 ⟨i, x⟩) (u' t ⟨i, ψ.symm w⟩)) 0) (ψ x) :=
    (contDiffAt_uncurry_extChartAt hu').differentiableAt_timeFDeriv.congr_of_eventuallyEq
      (contDiffAt_uncurry_extChartAt hu' |>.of_le
        one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv
  -- Near `ψ x`, that reading is the variation carried by the derivative of the chart at `u 0`.
  have hread {u' : ℝ → (Σ i, C i) → M}
      (hu' : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u' p.1 ⟨i, p.2⟩) (0, x))
      (h0 : ∀ᶠ y in 𝓝 x, u' 0 ⟨i, y⟩ = u 0 ⟨i, y⟩) :
      ∀ᶠ w in 𝓝 (ψ x), deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u' t ⟨i, ψ.symm w⟩)) 0 =
        mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 ⟨i, x⟩)) (u 0 ⟨i, ψ.symm w⟩)
          (curveVelocity I (fun t ↦ u' t ⟨i, ψ.symm w⟩) 0) := by
    have hs : u' 0 ⟨i, x⟩ ∈ (extChartAt I (u 0 ⟨i, x⟩)).source := by
      rw [h0.self_of_nhds]
      exact mem_extChartAt_source _
    filter_upwards [hψ.eventually (ContMDiffAt.eventually_deriv_extChartAt_apply_eq
      (f := fun t y ↦ u' t ⟨i, y⟩) (hu'.of_le one_le_two) hs), hψ.eventually h0] with w h1 h2
    rw [curveVelocity_apply, h1, h2]
  -- The reading of `u' 0` in charts agrees near `ψ x` with that of `u 0`.
  have hW {u' : ℝ → (Σ i, C i) → M} (h0 : ∀ᶠ y in 𝓝 x, u' 0 ⟨i, y⟩ = u 0 ⟨i, y⟩) :
      (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u' 0 ⟨i, y⟩)
        =ᶠ[𝓝 (ψ x)] writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩ := by
    filter_upwards [hψ.eventually h0] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, h0.self_of_nhds]
    exact congrArg (extChartAt I (u 0 ⟨i, x⟩)) hw
  have h₁ := heq.mono fun _ h ↦ h.1
  have h₂ := heq.mono fun _ h ↦ h.2.1
  have hd₁ := hdir hu₁
  have hd₂ := hdir hu₂
  rw [h₁.self_of_nhds] at hd₁
  rw [h₂.self_of_nhds] at hd₂
  rw [sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu,
    sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu₁,
    sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu₂, h₁.self_of_nhds, h₂.self_of_nhds,
    (hW h₁).normalizedCauchyRiemannDeriv_eq_of_map, (hW h₂).normalizedCauchyRiemannDeriv_eq_of_map]
  -- The direction of `u` is `a` times that of `u₁` plus `b` times that of `u₂` near `ψ x`.
  have hξ : (fun w ↦ deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, ψ.symm w⟩)) 0)
      =ᶠ[𝓝 (ψ x)] a • (fun w ↦ deriv (fun t ↦
          extChartAt I (u 0 ⟨i, x⟩) (u₁ t ⟨i, ψ.symm w⟩)) 0) +
        b • fun w ↦ deriv (fun t ↦ extChartAt I (u 0 ⟨i, x⟩) (u₂ t ⟨i, ψ.symm w⟩)) 0 := by
    filter_upwards [hread hu (.of_forall fun _ ↦ rfl), hread hu₁ h₁, hread hu₂ h₂,
      hψ.eventually heq] with w h h1 h2 h3
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h, h1, h2, h3.2.2]
    -- The chart derivative is a map between tangent spaces that are `E'` by definition.
    have key (L : E' →L[ℝ] E') (X Y : E') : L (a • X + b • Y) = a • L X + b • L Y := by
      rw [map_add, map_smul, map_smul]
    exact key _ _ _
  rw [hξ.normalizedCauchyRiemannDeriv_eq, normalizedCauchyRiemannDeriv_add _ _ _ _ _ _
    (hd₁.const_smul a) (hd₂.const_smul b), normalizedCauchyRiemannDeriv_smul,
    normalizedCauchyRiemannDeriv_smul]
  -- The two sides differ only in the name `ψ` of the chart and in the tangent spaces at
  -- `u₁ 0 ⟨i, x⟩` and `u 0 ⟨i, x⟩` in which the sum is taken, which are `E'` by definition.
  rfl


/-- **The derivative of `∂bar_J` depends only on the variation.** Let `u` and `u'` be families of
maps from the normalization to `M`, jointly `C²` near `(0, x)` on the component `C i`. If, for
`y` near `x` in `C i`, they agree at `t = 0` and their variations `∂_t u t ⟨i, y⟩` and
`∂_t u' t ⟨i, y⟩` at `t = 0` agree, then the derivatives at `t = 0` of `∂bar_J (u t)` and
`∂bar_J (u' t)` at `⟨i, x⟩` agree. `∂bar_J (u 0)` need not vanish at `⟨i, x⟩`. -/
theorem sectionDeriv_delbar_eq_of_eventuallyEq [I.Boundaryless]
    (J : SmoothAlmostComplexStructure I M) {u' : ℝ → (Σ i, C i) → M}
    (hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) (0, x))
    (hu' : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I 2 (fun p : ℝ × C i ↦ u' p.1 ⟨i, p.2⟩) (0, x))
    (heq : ∀ᶠ y in 𝓝 x, u 0 ⟨i, y⟩ = u' 0 ⟨i, y⟩ ∧
      curveVelocity I (fun t ↦ u t ⟨i, y⟩) 0 =
        curveVelocity I (fun t ↦ u' t ⟨i, y⟩) 0) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      sectionDeriv u' (fun t z ↦ delbar J (u' t) z) ⟨i, x⟩ := by
  -- This is the case `a = 1`, `b = 0` of `sectionDeriv_delbar_eq_smul_add_smul`. The sums there
  -- are taken in the tangent spaces at `u 0` and `u' 0`, which are `E'` by definition, so
  -- `add_zero` is applied by `exact` rather than by `rw`.
  have h := sectionDeriv_delbar_eq_smul_add_smul J 1 0 hu' hu hu
    (heq.mono fun _ h ↦ ⟨h.1, h.1, by rw [one_smul, zero_smul, h.2]; exact (add_zero _).symm⟩)
  rw [h, one_smul, zero_smul]
  exact (add_zero _).symm

end DelbarDeriv

section Thickened

open Filter
open scoped Topology

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (I) in
/-- A family `t ↦ u t` of maps from the normalization `Σ i, C i` to `M` is **smooth** when it is
jointly smooth on each component: `(t, y) ↦ u t ⟨i, y⟩` is smooth on `ℝ × C i` for every `i`. -/
def IsSmoothFamily (u : ℝ → (Σ i, C i) → M) : Prop :=
  ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I ∞ fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩

/-- The definition of a smooth family: it is jointly smooth on each component. -/
theorem isSmoothFamily_iff {u : ℝ → (Σ i, C i) → M} :
    IsSmoothFamily I u ↔ ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I ∞ fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩ :=
  Iff.rfl

/-- The constant family at a map that is smooth on each component is smooth. -/
theorem isSmoothFamily_const {u₀ : (Σ i, C i) → M}
    (h : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) :
    IsSmoothFamily I fun _ : ℝ ↦ u₀ :=
  fun i ↦ (h i).comp contMDiff_snd

/-- The restriction of a map `u₀` on the normalization to the component `C i`, as a smooth map,
for `u₀` smooth on each component (`hu₀`). -/
def componentMap {u₀ : (Σ i, C i) → M} (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩)
    (i : ι) : C^∞⟮𝓘(ℝ, ℂ), C i; I, M⟯ :=
  ⟨fun y ↦ u₀ ⟨i, y⟩, hu₀ i⟩

/-- The restriction of `u₀` to `C i`, at a point `y`, is `u₀ ⟨i, y⟩`. -/
@[simp]
theorem componentMap_apply {u₀ : (Σ i, C i) → M}
    (hu₀ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) (i : ι) (y : C i) :
    componentMap hu₀ i y = u₀ ⟨i, y⟩ :=
  (rfl)

/-- A smooth family is jointly `Cⁿ` on each component `C i`, at every point of `ℝ × C i`. -/
theorem IsSmoothFamily.contMDiffAt {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u)
    {n : ℕ∞} (i : ι) (p : ℝ × C i) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) I n (fun p : ℝ × C i ↦ u p.1 ⟨i, p.2⟩) p :=
  (hu i p).of_le (WithTop.coe_le_coe.2 le_top)

/-- Each map `u t` of a smooth family is smooth on each component `C i`. -/
theorem IsSmoothFamily.contMDiff_apply {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u)
    (t : ℝ) (i : ι) : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u t ⟨i, y⟩ :=
  ContMDiff.curry_right (f := fun t (y : C i) ↦ u t ⟨i, y⟩) (hu i)

/-- Along a smooth family, the value at each point of the normalization is smooth in `t`. -/
theorem IsSmoothFamily.contMDiff_apply_left {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u)
    (z : Σ i, C i) : ContMDiff 𝓘(ℝ) I ∞ fun t ↦ u t z :=
  ContMDiff.curry_left (f := fun t (y : C z.1) ↦ u t ⟨z.1, y⟩) (hu z.1)

/-- Along a smooth family, the value at each point of the normalization is continuous in `t`. -/
theorem IsSmoothFamily.continuous {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u)
    (z : Σ i, C i) : Continuous fun t ↦ u t z :=
  (hu.contMDiff_apply_left z).continuous

/-- A smooth family is jointly continuous in the time and the point of the normalization. -/
theorem IsSmoothFamily.continuous_uncurry {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u) :
    Continuous (Function.uncurry u) :=
  continuous_prod_sigma fun i ↦ (hu i).continuous

/-- Along a smooth family, for `t` near `0` the value at `z` lies in the source of the extended
chart of `M` at `u 0 z`. -/
theorem IsSmoothFamily.eventually_mem_extChartAt_source {u : ℝ → (Σ i, C i) → M}
    (hu : IsSmoothFamily I u) (z : Σ i, C i) :
    ∀ᶠ t in 𝓝 0, u t z ∈ (extChartAt I (u 0 z)).source :=
  (hu.continuous z).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (u 0 z))

variable (I) in
/-- The **variation** `∂_t u t z` at `t = 0` of a family of maps from the normalization: the
derivative of `t ↦ u t z` at `0` on the unit vector, a tangent vector of `M` at `u 0 z`. It is
Tau Ceti's variation field `TauCeti.familyVariationField` of the family at `t = 0`. -/
def variation (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i) : TangentSpace I (u 0 z) :=
  familyVariationField I u 0 z

omit [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)] in
/-- The variation of a family of maps is Tau Ceti's variation field of the family at `t = 0`. -/
theorem variation_def (u : ℝ → (Σ i, C i) → M) :
    variation I u = familyVariationField I u 0 :=
  (rfl)

omit [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)] in
/-- The variation of a family of maps at a point is the velocity at `0` of the curve of its
values there. -/
theorem variation_apply (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i) :
    variation I u z = curveVelocity I (fun t ↦ u t z) 0 := by
  rw [variation_def, familyVariationField_apply]

/-- Reparametrizing a smooth family linearly in time, `t ↦ u (c * t)`, gives a smooth family. -/
theorem IsSmoothFamily.comp_mul {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u) (c : ℝ) :
    IsSmoothFamily I fun t ↦ u (c * t) := fun i ↦
  (hu i).comp ((((contDiff_const (c := c)).mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd)

omit [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)] in
/-- The variation of the reparametrized family `t ↦ u (c * t)` is `c` times that of `u`. -/
theorem variation_comp_mul (u : ℝ → (Σ i, C i) → M) (c : ℝ) (z : Σ i, C i) :
    variation I (fun t ↦ u (c * t)) z = c • variation I u z := by
  -- Reparametrizing by `t ↦ t / c⁻¹` scales velocities by `c⁻¹⁻¹ = c` with no differentiability
  -- hypothesis, also when `c = 0`; the parameters `0 / c⁻¹` and `0` agree.
  have h := curveVelocity_comp_div I (fun t ↦ u t z) c⁻¹ 0
  have hf : (fun s ↦ u (s / c⁻¹) z) = fun t ↦ u (c * t) z :=
    funext fun s ↦ by rw [div_inv_eq_mul, mul_comm]
  rw [hf, inv_inv, zero_div] at h
  rw [variation_apply, variation_apply, h]

/-- **The variation of a smooth family is a smooth section.** On each component `C i`, the
variation of a smooth family, as a vector field along `u 0`, is a smooth map into the tangent
bundle of `M`: it is the partial derivative in `t` of the jointly smooth map
`(t, y) ↦ u t ⟨i, y⟩` at `t = 0`. -/
theorem IsSmoothFamily.contMDiff_variation [IsManifold I 1 M] [∀ i, IsManifold 𝓘(ℝ, ℂ) 1 (C i)]
    {u : ℝ → (Σ i, C i) → M} (hu : IsSmoothFamily I u) (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) I.tangent ∞ fun y : C i ↦
      (⟨u 0 ⟨i, y⟩, variation I u ⟨i, y⟩⟩ : TangentBundle I M) := by
  simpa only [variation_apply, familyVariationField_apply] using
    contMDiff_familyVariationField (Φ := fun t (y : C i) ↦ u t ⟨i, y⟩) (isSmoothFamily_iff.1 hu i)
      le_rfl 0

variable [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]

variable (J : SmoothAlmostComplexStructure I M) (C E) in
/-- A **perturbation term** of the Cauchy–Riemann equation on the normalization `Σ i, C i`, with
parameters in the real normed space `E`: for each map `u : (Σ i, C i) → M` and point `z`, a map
`η u z`, real-linear in the parameter `e : E`, whose values `η u z e : T_z C →L[ℝ] T_{u z} M` are
complex antilinear for `J (u z)`. It may depend on all of `u`. Along smooth families
`t ↦ (u t, e t)` it is differentiable: in the extended chart of `M` at `u 0 z`, the reading of
`t ↦ η (u t) z (e t)` is differentiable at `0`, and for each map `u₀`, parameter `e₀` and point
`z` there is a real-linear map `L` such that the derivative (`sectionDeriv`) of
`t ↦ η (u t) z (e t)` is `L (ξ, ė)` along every smooth family with `u 0 = u₀` and `e 0 = e₀`, for
the variation `ξ = ∂_t u t` and `ė = ∂_t e t` at `t = 0`. Since `η u z` is linear in `e` and may
depend on `u`, `L` depends on `e₀` as well as on `u₀`. -/
@[ext]
structure Perturbation where
  /-- The perturbation term `η u z e` at the map `u`, the point `z` and the parameter `e`. -/
  toFun (u : (Σ i, C i) → M) (z : Σ i, C i) :
    E →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u z)
  /-- The values of the perturbation term are complex antilinear for `J (u z)`. -/
  isComplexAntilinear (u : (Σ i, C i) → M) (z : Σ i, C i) (e : E) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt (u z)).toLinearMap (toFun u z e).toLinearMap
  /-- Along a smooth family, the chart reading of the perturbation term is differentiable. -/
  differentiableAt_sectionInChart (u : ℝ → (Σ i, C i) → M) (e : ℝ → E) (z : Σ i, C i) :
    IsSmoothFamily I u → ContDiff ℝ ∞ e →
      DifferentiableAt ℝ (sectionInChart (u 0 z) u (fun t w ↦ toFun (u t) w (e t)) z) 0
  /-- Along the smooth families through `(u₀, e₀)`, the derivative of the perturbation term at
  `z` is a real-linear function of the variation of the map and of `∂_t e t` at `t = 0`. -/
  exists_linearMap_sectionDeriv_eq (u₀ : (Σ i, C i) → M) (e₀ : E) (z : Σ i, C i) :
    ∃ L : ((∀ w, TangentSpace I (u₀ w)) × E) →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
      ∀ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), IsSmoothFamily I u → ContDiff ℝ ∞ e →
        u 0 = u₀ → e 0 = e₀ →
          sectionDeriv u (fun t w ↦ toFun (u t) w (e t)) z = L (variation I u, deriv e 0)

namespace Perturbation

variable {J : SmoothAlmostComplexStructure I M}

/-- The zero perturbation term. -/
instance : Zero (Perturbation C E J) where
  zero :=
    { toFun := fun _ _ ↦ 0
      isComplexAntilinear := fun _ _ _ ↦ by
        rw [zero_apply, ContinuousLinearMap.toLinearMap_zero]
        exact isComplexAntilinear_zero
      differentiableAt_sectionInChart := fun u e z _ _ ↦
        (differentiableAt_const (0 : ℂ →L[ℝ] E')).congr_of_eventuallyEq
          (.of_forall fun t ↦ by
            rw [sectionInChart_def, zero_apply]
            exact ContinuousLinearMap.comp_zero _)
      exists_linearMap_sectionDeriv_eq := fun _ _ z ↦ ⟨0, fun u e hu _ _ _ ↦ by
        simp only [zero_apply, LinearMap.zero_apply]
        exact sectionDeriv_zero (hu.continuous z).continuousAt⟩ }

/-- The zero perturbation term vanishes. -/
@[simp]
theorem toFun_zero (u : (Σ i, C i) → M) (z : Σ i, C i) :
    (0 : Perturbation C E J).toFun u z = 0 :=
  (rfl)

/-- The sum of two perturbation terms with the same parameters:
`(η + η') u z e = η u z e + η' u z e`.
The thickened equation of several thickening data sums their terms, after each is read on the
product of all the parameter spaces (`Perturbation.comp`). -/
instance : Add (Perturbation C E J) where
  add η η' :=
    { toFun := fun u z ↦ η.toFun u z + η'.toFun u z
      isComplexAntilinear := fun u z e ↦ by
        rw [add_apply, ContinuousLinearMap.toLinearMap_add]
        exact (η.isComplexAntilinear u z e).add (η'.isComplexAntilinear u z e)
      differentiableAt_sectionInChart := fun u e z hu he ↦ by
        simp only [add_apply]
        rw [sectionInChart_add]
        exact (η.differentiableAt_sectionInChart u e z hu he).add
          (η'.differentiableAt_sectionInChart u e z hu he)
      exists_linearMap_sectionDeriv_eq := fun u₀ e₀ z ↦ by
        obtain ⟨L, hL⟩ := η.exists_linearMap_sectionDeriv_eq u₀ e₀ z
        obtain ⟨L', hL'⟩ := η'.exists_linearMap_sectionDeriv_eq u₀ e₀ z
        refine ⟨L + L', fun u e hu he h0 he0 ↦ ?_⟩
        subst h0 he0
        simp only [add_apply]
        rw [sectionDeriv_add (hu.continuous z).continuousAt
          (η.differentiableAt_sectionInChart u e z hu he)
          (η'.differentiableAt_sectionInChart u e z hu he), hL u e hu he rfl rfl,
          hL' u e hu he rfl rfl, LinearMap.add_apply] }

/-- The sum of two perturbation terms is the pointwise sum. -/
@[simp]
theorem toFun_add (η η' : Perturbation C E J) (u : (Σ i, C i) → M) (z : Σ i, C i) :
    (η + η').toFun u z = η.toFun u z + η'.toFun u z :=
  (rfl)

/-- The perturbation terms with parameters in `E` form an additive commutative monoid under the
pointwise sum, so that finite sums of terms can be written. -/
instance : AddCommMonoid (Perturbation C E J) where
  add_assoc η η' η'' := by ext1; funext u z; simp [add_assoc]
  zero_add η := by ext1; funext u z; simp
  add_zero η := by ext1; funext u z; simp
  add_comm η η' := by ext1; funext u z; simp [add_comm]
  nsmul := nsmulRec

/-- A finite sum of perturbation terms is the pointwise sum. -/
@[simp]
theorem toFun_sum {κ : Type*} (s : Finset κ) (η : κ → Perturbation C E J) (u : (Σ i, C i) → M)
    (z : Σ i, C i) : (∑ k ∈ s, η k).toFun u z = ∑ k ∈ s, (η k).toFun u z :=
  map_sum (AddMonoidHom.mk' (fun η : Perturbation C E J ↦ η.toFun u z) fun _ _ ↦ rfl) η s

/-- A perturbation term read on other parameters: for a continuous linear map `f : E₁ →L[ℝ] E`,
the term `(η.comp f) u z e = η u z (f e)`. With the projections of a product of parameter
spaces, it reads the term of one thickening datum on the parameters of several. -/
def comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (η : Perturbation C E J)
    (f : E₁ →L[ℝ] E) : Perturbation C E₁ J where
  toFun u z := (η.toFun u z).comp f
  isComplexAntilinear u z e := by
    rw [ContinuousLinearMap.comp_apply]
    exact η.isComplexAntilinear u z (f e)
  differentiableAt_sectionInChart u e z hu he := by
    simp only [ContinuousLinearMap.comp_apply]
    exact η.differentiableAt_sectionInChart u (fun t ↦ f (e t)) z hu (f.contDiff.comp he)
  exists_linearMap_sectionDeriv_eq u₀ e₀ z := by
    obtain ⟨L, hL⟩ := η.exists_linearMap_sectionDeriv_eq u₀ (f e₀) z
    refine ⟨L ∘ₗ LinearMap.prodMap LinearMap.id f.toLinearMap, fun u e hu he h0 he0 ↦ ?_⟩
    have hd : deriv (fun t ↦ f (e t)) 0 = f (deriv e 0) :=
      (f.hasFDerivAt.comp_hasDerivAt 0 (he.differentiable (by simp) 0).hasDerivAt).deriv
    simp only [ContinuousLinearMap.comp_apply]
    rw [hL u (fun t ↦ f (e t)) hu (f.contDiff.comp he) h0 (by rw [he0]), hd,
      LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe]

/-- A perturbation term read on other parameters is the term at the image of the parameter. -/
@[simp]
theorem toFun_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (η : Perturbation C E J) (f : E₁ →L[ℝ] E) (u : (Σ i, C i) → M) (z : Σ i, C i) :
    (η.comp f).toFun u z = (η.toFun u z).comp f :=
  (rfl)

/-- Reading a sum of perturbation terms on other parameters reads each term. -/
@[simp]
theorem add_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (η η' : Perturbation C E J) (f : E₁ →L[ℝ] E) : (η + η').comp f = η.comp f + η'.comp f := by
  ext1; funext u z; simp [ContinuousLinearMap.add_comp]

/-- The zero perturbation term read on other parameters is zero. -/
@[simp]
theorem zero_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (f : E₁ →L[ℝ] E) :
    (0 : Perturbation C E J).comp f = 0 := by
  ext1; funext u z; simp

/-- Reading a perturbation term through the identity of its parameter space changes nothing. -/
@[simp]
theorem comp_id (η : Perturbation C E J) : η.comp (.id ℝ E) = η := by
  ext1; funext u z; simp

/-- A finite sum of perturbation terms read on other parameters is the sum of the terms read
there. -/
@[simp]
theorem sum_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {κ : Type*}
    (s : Finset κ) (η : κ → Perturbation C E J) (f : E₁ →L[ℝ] E) :
    (∑ k ∈ s, η k).comp f = ∑ k ∈ s, (η k).comp f := by
  ext1; funext u z; simp [ContinuousLinearMap.finsetSum_comp]

/-- A perturbation term read through the zero map of parameters is zero. -/
@[simp]
theorem comp_zero {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (η : Perturbation C E J) : η.comp (0 : E₁ →L[ℝ] E) = 0 := by
  ext1; funext u z; simp

/-- Reading a perturbation term through `f` and then through `g` reads it through `f ∘L g`. -/
@[simp]
theorem comp_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (η : Perturbation C E J) (f : E₁ →L[ℝ] E)
    (g : E₂ →L[ℝ] E₁) : (η.comp f).comp g = η.comp (f.comp g) := by
  ext1; funext u z; simp [ContinuousLinearMap.comp_assoc]

/-- **The derivative of a perturbation term depends only on the first-order data.** Along two
smooth families `t ↦ (u t, e t)` and `t ↦ (u' t, e' t)` with `u 0 = u' 0`, `e 0 = e' 0`, the
same variation of the map at every point and the same `∂_t e t` at `t = 0`, the derivatives of
`t ↦ η (u t) z (e t)` and `t ↦ η (u' t) z (e' t)` agree. -/
theorem sectionDeriv_eq_of_eq (η : Perturbation C E J) {u u' : ℝ → (Σ i, C i) → M}
    {e e' : ℝ → E} (hu : IsSmoothFamily I u) (hu' : IsSmoothFamily I u') (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e') (h0 : u 0 = u' 0) (he0 : e 0 = e' 0)
    (hξ : ∀ z, variation I u z = variation I u' z) (hė : deriv e 0 = deriv e' 0)
    (z : Σ i, C i) :
    sectionDeriv u (fun t w ↦ η.toFun (u t) w (e t)) z =
      sectionDeriv u' (fun t w ↦ η.toFun (u' t) w (e' t)) z := by
  obtain ⟨L, hL⟩ := η.exists_linearMap_sectionDeriv_eq (u 0) (e 0) z
  have hv : variation I u = variation I u' := funext hξ
  rw [hL u e hu he rfl rfl, hL u' e' hu' he' h0.symm he0.symm, hv, hė]

/-- A perturbation term that depends on the map and on the parameter: on maps to `ℂ`, with its
standard complex structure, and parameters `e : ℝ`, the term `η u z e = e Re (u z) conj`. Its
derivative along a smooth family is `(Re (u 0 z) ė + e 0 Re (ξ z)) conj`, which depends on `e 0`
as well as on `u 0`. -/
example : ∃ η : Perturbation C ℝ (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ),
    ∀ u z e, η.toFun u z e = (e * (u z).re) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  -- The reading of `t ↦ η (u t) z (e t)` in the chart of `ℂ`, which is the identity.
  have hread (u : ℝ → (Σ i, C i) → ℂ) (e : ℝ → ℝ) (z : Σ i, C i) :
      sectionInChart (I := 𝓘(ℝ, ℂ)) (u 0 z) u (fun t w ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight ((u t w).re • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
          (e t)) z =
        fun t ↦ (e t * (u t z).re) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext t
    ext v
    refine (sectionInChart_apply _ _ _ _ _ v).trans ?_
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id, mul_smul]
    rfl
  have hderiv (u : ℝ → (Σ i, C i) → ℂ) (e : ℝ → ℝ) (z : Σ i, C i) (hu : IsSmoothFamily 𝓘(ℝ, ℂ) u)
      (he : ContDiff ℝ ∞ e) :
      HasDerivAt (fun t ↦ (e t * (u t z).re) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
        (((u 0 z).re * deriv e 0 + e 0 * (variation 𝓘(ℝ, ℂ) u z).re) •
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 := by
    have huz : ContDiff ℝ ∞ fun t ↦ u t z :=
      contMDiff_iff_contDiff.1 (hu.contMDiff_apply_left z)
    have h1 := (huz.differentiable (by simp) 0).hasDerivAt
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := ((he.differentiable (by simp) 0).hasDerivAt.mul h2).smul_const
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    -- The model-space tangent identifications are the identity by definition.
    have hvar : variation 𝓘(ℝ, ℂ) u z = deriv (fun t ↦ u t z) 0 :=
      (variation_apply _ _).trans TauCeti.Manifold.curveVelocity_eq_deriv
    rw [hvar]
    simpa [add_comm, mul_comm] using h3
  have hanti (a e : ℝ) (v : ℂ) :
      (ContinuousLinearMap.id ℝ ℝ).smulRight (a • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) e
          (Complex.I • v) =
        -(Complex.I • (ContinuousLinearMap.id ℝ ℝ).smulRight
          (a • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) e v) := by
    simp [Complex.real_smul]
    ring
  refine ⟨{
    toFun := fun u w ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((u w).re • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    -- Both almost complex structures are multiplication by `i`.
    isComplexAntilinear := fun u z e ↦ isComplexAntilinear_of_apply fun v ↦ by
      simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
        ContinuousLinearMap.coe_coe]
      exact
        (congrArg _ (SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace z.2 v)).trans
          ((hanti _ e v).trans (congrArg Neg.neg
            (SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (u z) _).symm))
    differentiableAt_sectionInChart := fun u e z hu he ↦
      (congrArg (DifferentiableAt ℝ · 0) (hread u e z)).mpr (hderiv u e z hu he).differentiableAt
    exists_linearMap_sectionDeriv_eq := fun u₀ e₀ z ↦ ⟨
      LinearMap.smulRight ((u₀ z).re • LinearMap.snd ℝ (∀ w, TangentSpace 𝓘(ℝ, ℂ) (u₀ w)) ℝ +
        e₀ • (Complex.reLm ∘ₗ LinearMap.proj z ∘ₗ LinearMap.fst ℝ _ ℝ))
        (Complex.conjCLE : ℂ →L[ℝ] ℂ),
      fun u e hu he h0 he0 ↦ by
        subst h0 he0
        exact (sectionDeriv_eq_deriv_self (hu.continuous z).continuousAt).trans
          ((congrArg (deriv · 0) (hread u e z)).trans (hderiv u e z hu he).deriv)⟩ },
    fun u z e ↦ (mul_smul e (u z).re _).symm⟩

end Perturbation

variable {J : SmoothAlmostComplexStructure I M}

/-- The **vertical linearization** of the thickened Cauchy–Riemann operator
`(u, e) ↦ ∂bar_J u + η u e` along a family `t ↦ (u t, e t)`, at the point `z` of the
normalization: the derivative at `t = 0` (`sectionDeriv`) of the family of sections
`t ↦ ∂bar_J (u t) (z) + η (u t) z (e t)`, a map `T_z C →L[ℝ] T_{u 0 z} M`. Along a smooth family
it depends only on `u 0`, `e 0`, the variation `∂_t u t` and `∂_t e t` at `t = 0`
(`linearization_eq_of_eq`), linearly in the last two (`linearization_eq_smul_add_smul`, in a
later file); at a zero of the thickened operator its values are antilinear
(`isComplexAntilinear_linearization`). -/
def linearization (η : Perturbation C E J) (u : ℝ → (Σ i, C i) → M) (e : ℝ → E)
    (z : Σ i, C i) : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z) :=
  sectionDeriv u (fun t w ↦ delbar J (u t) w + η.toFun (u t) w (e t)) z

/-- The definition of the vertical linearization. -/
theorem linearization_def (η : Perturbation C E J) (u : ℝ → (Σ i, C i) → M) (e : ℝ → E)
    (z : Σ i, C i) :
    linearization η u e z = sectionDeriv u (fun t w ↦ delbar J (u t) w + η.toFun (u t) w (e t)) z :=
  (rfl)

variable {u u' u₁ u₂ : ℝ → (Σ i, C i) → M} {e e' e₁ e₂ : ℝ → E}

/-- Along a smooth family, the vertical linearization is the derivative of `∂bar_J` plus that of
the perturbation term. No zero of `∂bar_J` or of the thickened operator is needed. -/
theorem linearization_eq_add [I.Boundaryless] (η : Perturbation C E J) (hu : IsSmoothFamily I u)
    (he : ContDiff ℝ ∞ e) (z : Σ i, C i) :
    linearization η u e z = sectionDeriv u (fun t w ↦ delbar J (u t) w) z +
      sectionDeriv u (fun t w ↦ η.toFun (u t) w (e t)) z := by
  obtain ⟨i, x⟩ := z
  rw [linearization_def, sectionDeriv_add (s := fun t w ↦ delbar J (u t) w)
    (s' := fun t w ↦ η.toFun (u t) w (e t)) (hu.continuous _).continuousAt
    (differentiableAt_sectionInChart_delbar J (hu.contMDiffAt i (0, x)))
    (η.differentiableAt_sectionInChart u e _ hu he)]

/-- **The vertical linearization depends only on the first-order data.** Two smooth families
`t ↦ (u t, e t)` and `t ↦ (u' t, e' t)` with `u 0 = u' 0`, `e 0 = e' 0`, the same variation
`∂_t u t` at `t = 0` at every point of the normalization, and the same `∂_t e t` at `t = 0`, have
the same vertical linearization. This holds at every point, not only at a zero of the thickened
operator. -/
theorem linearization_eq_of_eq [I.Boundaryless] (η : Perturbation C E J)
    (hu : IsSmoothFamily I u) (hu' : IsSmoothFamily I u') (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e') (h0 : u 0 = u' 0) (he0 : e 0 = e' 0)
    (hξ : ∀ z, variation I u z = variation I u' z) (hė : deriv e 0 = deriv e' 0) (z : Σ i, C i) :
    linearization η u e z = linearization η u' e' z := by
  rw [linearization_eq_add η hu he, linearization_eq_add η hu' he']
  obtain ⟨i, x⟩ := z
  congr 1
  · exact sectionDeriv_delbar_eq_of_eventuallyEq J (hu.contMDiffAt i (0, x))
      (hu'.contMDiffAt i (0, x)) (.of_forall fun y ↦
        ⟨congrFun h0 _,
          (variation_apply _ _).symm.trans ((hξ _).trans (variation_apply _ _))⟩)
  · exact η.sectionDeriv_eq_of_eq hu hu' he he' h0 he0 hξ hė _

/-- **The vertical linearization at a zero is antilinear.** If the thickened operator
`∂bar_J (u 0) + η (u 0) (e 0)` vanishes at `z`, and `t ↦ u t z` is continuous at `0`, the
vertical linearization at `z` is complex antilinear from the complex structure of the component
of `z` to `J (u 0 z)`. -/
theorem isComplexAntilinear_linearization (η : Perturbation C E J) {z : Σ i, C i}
    (hu : ContinuousAt (fun t ↦ u t z) 0) (h0 : delbar J (u 0) z + η.toFun (u 0) z (e 0) = 0) :
    IsComplexAntilinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
        z.2).toLinearMap
      (J.almostComplexStructureAt (u 0 z)).toLinearMap (linearization η u e z).toLinearMap :=
  isComplexAntilinear_sectionDeriv J hu h0 (.of_forall fun t ↦ by
    rw [ContinuousLinearMap.toLinearMap_add]
    exact (isComplexAntilinear_delbar J (u t) z).add (η.isComplexAntilinear (u t) z (e t)))


section Regular

variable {Flag : Type*}

/-- A point `(u₀, e₀)` of the thickened Cauchy–Riemann operator `(u, e) ↦ ∂bar_J u + η u e` on
the nodal curve with nodes `d` is **regular** when `u₀` is smooth on each component, `(u₀, e₀)`
is a zero of the operator and its vertical linearization is onto: every smooth section
`s z : T_z C →L[ℝ] T_{u₀ z} M` along `u₀` whose values are antilinear, for the complex
structure of the component of `z` and `J (u₀ z)`, is the vertical linearization
`linearization η u e` along a smooth family `t ↦ (u t, e t)` through
`(u₀, e₀)` whose maps take equal values at the two points of each node.

*Domain and codomain.* This is Pardon's surjectivity of the vertical linearization on smooth
sections, for a fixed domain curve. When `M` has no boundary, the linearization along a smooth
family depends only on its first-order data, linearly (`linearization_eq_of_eq`,
`linearization_eq_smul_add_smul`): on `u₀`, `e₀`, the variation `ξ = ∂_t u t` at `t = 0`, a
vector field along `u₀` on the normalization that agrees at the two points of each node, and
`∂_t e t` at `t = 0`. So the domain is read through families, and no connection is chosen. The
smoothness of a section `s` along `u₀` is the smoothness, on each component `C i`, of the map
of total spaces `v ↦ (u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd)` from the
tangent bundle of `C i` to that of `M`. A fibrewise linear map of vector bundles is smooth
exactly when it is a smooth section of the bundle of linear maps between them (in local
trivializations both say that the matrix entries are smooth), so this is the usual smoothness
of a section of `Hom(TC, u₀*TM)` when `u₀` is smooth on `C i`
(`Bundle.Pullback.contMDiff_hom_section_iff_totalSpace`, for the tangent bundles). The
smoothness of `u₀` is assumed separately, as in Pardon's
definition: without it, the condition on sections would hold vacuously at a map that is not
smooth, since no section along such a map is smooth in this sense.

*The parameter direction.* The structure `J` is fixed. For a family `Jfam : P → _` of
structures, regularity of a point with parameter `p` is `IsRegularAt` for `J := Jfam p`: the
variation of `p` is not part of the domain. This asks for more than the surjectivity of the
linearization in `(p, u, e)`, but it is what the construction needs: Pardon's covering argument
(the proof of his Lemma 9.2.9) chooses the obstruction space to cover the cokernel at a fixed
structure, so it gives this stronger condition; at a regular point the operator with the
parameter is onto as well, so over `P = unitInterval` the zero set near it has one more
dimension; and at the ends `p = 0, 1` the regular points are those of the atlases for
`Jfam 0` and `Jfam 1`, so the atlas over the path restricts to theirs on the boundary, as the
proof of Pardon's Lemma 9.3.2 asks, with transversality along the boundary included. -/
def IsRegularAt (d : NodalGluing.FlagPairData ι Flag C) (η : Perturbation C E J)
    (u₀ : (Σ i, C i) → M) (e₀ : E) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) ∧
  (∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0) ∧
    ∀ s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
      (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
        (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
      (∀ z, IsComplexAntilinear
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u₀ z)).toLinearMap (s z).toLinearMap) →
      ∃ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), u 0 = u₀ ∧ e 0 = e₀ ∧ IsSmoothFamily I u ∧
        ContDiff ℝ ∞ e ∧ (∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) ∧
        ∀ z, linearization η u e z = s z

/-- The characterization of a regular point: a zero of the thickened operator, smooth on each
component, at which every smooth antilinear section along the map is the vertical linearization
along a smooth family through the point that respects the nodes. -/
theorem isRegularAt_iff {d : NodalGluing.FlagPairData ι Flag C} {η : Perturbation C E J}
    {u₀ : (Σ i, C i) → M} {e₀ : E} :
    IsRegularAt d η u₀ e₀ ↔ (∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun y : C i ↦ u₀ ⟨i, y⟩) ∧
      (∀ z, delbar J u₀ z + η.toFun u₀ z e₀ = 0) ∧
      ∀ s : ∀ z : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z),
        (∀ i, ContMDiff 𝓘(ℝ, ℂ).tangent I.tangent ∞ fun v : TangentBundle 𝓘(ℝ, ℂ) (C i) ↦
          (⟨u₀ ⟨i, v.proj⟩, s ⟨i, v.proj⟩ v.snd⟩ : TangentBundle I M)) →
        (∀ z, IsComplexAntilinear
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C z.1)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt (u₀ z)).toLinearMap (s z).toLinearMap) →
        ∃ (u : ℝ → (Σ i, C i) → M) (e : ℝ → E), u 0 = u₀ ∧ e 0 = e₀ ∧ IsSmoothFamily I u ∧
          ContDiff ℝ ∞ e ∧
          (∀ t f, u t (NodalGluing.fstPoint d f) = u t (NodalGluing.sndPoint d f)) ∧
          ∀ z, linearization η u e z = s z :=
  Iff.rfl

/-- **Regularity transfers along a linear map of parameters.** If `(u₀, e₀)` is a regular point
for the perturbation term `η` read on `E₁` through a continuous linear map `g : E₁ →L[ℝ] E`, then
`(u₀, g e₀)` is a regular point for `η`: a family `t ↦ (u t, e t)` for the first gives the family
`t ↦ (u t, g (e t))` for the second, with the same vertical linearization. -/
theorem IsRegularAt.of_comp {d : NodalGluing.FlagPairData ι Flag C} {η : Perturbation C E J}
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {g : E₁ →L[ℝ] E}
    {u₀ : (Σ i, C i) → M} {e₀ : E₁} (h : IsRegularAt d (η.comp g) u₀ e₀) :
    IsRegularAt d η u₀ (g e₀) := by
  obtain ⟨hsmooth, h0, hs⟩ := h
  refine ⟨hsmooth, h0, fun s hsm hsa ↦ ?_⟩
  obtain ⟨u, e, hu0, he0, hu, he, hnode, hlin⟩ := hs s hsm hsa
  refine ⟨u, fun t ↦ g (e t), hu0, congrArg g he0, hu, g.contDiff.comp he, hnode, fun z ↦ ?_⟩
  rw [← hlin z, linearization_def, linearization_def]
  simp only [Perturbation.toFun_comp, ContinuousLinearMap.comp_apply]

/-- **Regularity survives more parameters at zero.** If `(u₀, e₀)` is a regular point for the
perturbation term `η` with parameters in `E`, and `η'` is another term with parameters in `E₁`,
then `(u₀, (e₀, 0))` is a regular point for their sum on `E × E₁`: the families of the first,
with the second parameter kept at `0`, still reach every section. This is the first
transversality axiom of an implicit atlas, for the data in a larger index set whose new
obstruction vectors vanish. -/
theorem IsRegularAt.comp_fst_add_comp_snd {d : NodalGluing.FlagPairData ι Flag C}
    {η : Perturbation C E J} {u₀ : (Σ i, C i) → M} {e₀ : E} (h : IsRegularAt d η u₀ e₀)
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (η' : Perturbation C E₁ J) :
    IsRegularAt d (η.comp (.fst ℝ E E₁) + η'.comp (.snd ℝ E E₁)) u₀ (e₀, 0) := by
  have hη : (η.comp (.fst ℝ E E₁) + η'.comp (.snd ℝ E E₁)).comp (.inl ℝ E E₁) = η := by
    simp
  rw [← hη] at h
  exact h.of_comp

/-- **Regularity of one term of a finite family.** If `(u₀, e₀)` is a regular point for the
term `η k` of a finite family of perturbation terms, then `(u₀, Pi.single k e₀)` is a regular
point for the sum `∑ l, (η l).comp (proj l)` of the family on the product of the parameter
spaces: the parameters of the other terms are kept at `0`. -/
theorem IsRegularAt.sum_comp_proj {d : NodalGluing.FlagPairData ι Flag C} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ l, NormedAddCommGroup (F l)]
    [∀ l, NormedSpace ℝ (F l)] {η : ∀ l, Perturbation C (F l) J} {k : κ} {u₀ : (Σ i, C i) → M}
    {e₀ : F k} (h : IsRegularAt d (η k) u₀ e₀) :
    IsRegularAt d (∑ l, (η l).comp (.proj l)) u₀ (Pi.single k e₀) := by
  have hη : (∑ l, (η l).comp (.proj l)).comp (.single ℝ F k) = η k := by
    rw [Perturbation.sum_comp, Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp
  rw [← hη] at h
  exact h.of_comp

end Regular

end Thickened

end StableMap

end SymplecticGeometry

namespace TauCeti.IsPrestableMap

open SymplecticGeometry.StableMap

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {J : SmoothAlmostComplexStructure I M}
  {ι Flag : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] {d : NodalGluing.FlagPairData ι Flag C} {u : (Σ i, C i) → M}

/-- The Cauchy–Riemann operator of a prestable map vanishes on the whole normalization. -/
theorem delbar_eq_zero (hu : IsPrestableMap J d u) (z : Σ i, C i) : delbar J u z = 0 :=
  (isPseudoholomorphic_iff.1 (hu.isPseudoholomorphic z.1) z.2).cauchyRiemannSection_eq_zero

end TauCeti.IsPrestableMap

end
