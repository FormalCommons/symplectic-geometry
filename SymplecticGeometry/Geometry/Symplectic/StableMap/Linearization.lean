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
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
  holds without the zero;
* `SymplecticGeometry.StableMap.sectionDeriv_add`, `SymplecticGeometry.StableMap.sectionDeriv_smul`
  and `SymplecticGeometry.StableMap.sectionDeriv_zero`: it is real-linear in the family;
* `SymplecticGeometry.StableMap.isComplexAntilinear_sectionDeriv`: at a zero, if the `s t z` are
  antilinear for `J (u t z)`, then so is the derivative, for `J (u 0 z)`: the derivative of the
  factor `J (u t z)` drops out, by Tau Ceti's zero-value product rule
  `TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`.

This is the vertical differential of McDuff and Salamon, Appendix A.3, whose independence of the
trivialization at a zero is Tau Ceti's `TauCeti.sectionLinearization_eq_symmL_comp`.

## The derivative of the half-normalized Cauchy–Riemann expression in coordinates

For maps `u : U → V` between normed spaces, `j : U →L[ℝ] U` and a field `J` of endomorphisms of
`V`, `SymplecticGeometry.normalizedCauchyRiemannDeriv j J u ξ x` is the derivative of
`u ↦ J(u x) ∘ CR(u) x / 2` in the direction `ξ`, where `CR` is Tau Ceti's coordinate
Cauchy–Riemann operator `TauCeti.cauchyRiemannOperator`. Besides Tau Ceti's linearization
`TauCeti.cauchyRiemannLinearization` of `CR`, it has a term from the derivative of `J(u x)`,
which vanishes where `CR(u) x = 0`; there it is Tau Ceti's
`TauCeti.normalizedCauchyRiemannLinearization`
(`SymplecticGeometry.normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization`). It is
real-linear in differentiable directions (`SymplecticGeometry.normalizedCauchyRiemannDeriv_add`,
`SymplecticGeometry.normalizedCauchyRiemannDeriv_smul`), and
`SymplecticGeometry.fderiv_inv_two_smul_comp_cauchyRiemannOperator` shows that it is the
derivative along a jointly `C²` family of maps, from Tau Ceti's
`TauCeti.fderiv_cauchyRiemannOperator_apply` and the product rule. It drops the zero of Tau
Ceti's `TauCeti.fderiv_normalizedCauchyRiemannOperator_apply`.

## The derivative of `∂bar_J` along a family of maps

For a family `u t` of maps from the normalization, jointly `C²` near `(0, x)` on the component
`C i` of `z = ⟨i, x⟩`, the derivative of the family of sections `t ↦ ∂bar_J (u t) (z)` at
`t = 0` is computed in charts, whether or not `∂bar_J (u 0) (z)` vanishes:

* `SymplecticGeometry.StableMap.sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv`: read in the
  extended charts `ψ` of `C i` at `x` and `φ` of `M` at `u 0 z`, it is
  `SymplecticGeometry.normalizedCauchyRiemannDeriv` of the reading `φ ∘ u 0 ∘ ψ⁻¹` of `u 0`, in
  the direction of the reading `∂_t (φ ∘ u t ∘ ψ⁻¹)` of the variation at `t = 0`. To prove it,
  `∂bar_J (u t) (z)` is read for each `t` near `0` in the fixed chart `φ`, which is not centred
  at `u t z`: the derivative of `φ` carries `J` to the structure `J.inChart (u 0 z)` read in the
  chart (Tau Ceti's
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
  there, give the same derivative of `∂bar_J` at `z`.

At a zero of `∂bar_J`, this is the linearized operator `D_u` of McDuff and Salamon, Section 3.1,
written in local coordinates; away from a zero it is the derivative of `∂bar_J` read in the
chart at `u 0 z` (`SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.3.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 and Appendix A.3.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace SymplecticGeometry

section NormalizedCauchyRiemannDeriv

open TauCeti ContinuousLinearMap Filter
open scoped Topology

variable {P U V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The formula for the derivative of the half-normalized Cauchy–Riemann expression
`J(u) ∘ (du ∘ j - J(u) ∘ du) / 2` at a map `u : U → V` in the direction `ξ : U → V`, taken at
`x`, for a field `J` of endomorphisms of `V` (`fderiv_inv_two_smul_comp_cauchyRiemannOperator`):
`(dJ(u x)(ξ x) ∘ (du ∘ j - J(u x) ∘ du) + J(u x) ∘ D_u ξ) / 2`, where `D_u` is Tau Ceti's
`TauCeti.cauchyRiemannLinearization`. At a zero of the Cauchy–Riemann defect the first term
vanishes and this is Tau Ceti's `TauCeti.normalizedCauchyRiemannLinearization`
(`normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization`). -/
def normalizedCauchyRiemannDeriv (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) :
    U →L[ℝ] V :=
  (2⁻¹ : ℝ) • ((fderiv ℝ J (u x) (ξ x)).comp (cauchyRiemannOperator j J u x) +
    (J (u x)).comp (cauchyRiemannLinearization j J u ξ x))

/-- The definition of `normalizedCauchyRiemannDeriv`. -/
theorem normalizedCauchyRiemannDeriv_def (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x : U) :
    normalizedCauchyRiemannDeriv j J u ξ x =
      (2⁻¹ : ℝ) • ((fderiv ℝ J (u x) (ξ x)).comp (cauchyRiemannOperator j J u x) +
        (J (u x)).comp (cauchyRiemannLinearization j J u ξ x)) :=
  (rfl)

/-- Evaluation of `normalizedCauchyRiemannDeriv` on a vector. -/
theorem normalizedCauchyRiemannDeriv_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x v : U) :
    normalizedCauchyRiemannDeriv j J u ξ x v =
      (2⁻¹ : ℝ) • (fderiv ℝ J (u x) (ξ x) (cauchyRiemannOperator j J u x v) +
        J (u x) (cauchyRiemannLinearization j J u ξ x v)) := by
  rw [normalizedCauchyRiemannDeriv_def, smul_apply, add_apply, comp_apply, comp_apply]

/-- At a zero of the Cauchy–Riemann defect, `normalizedCauchyRiemannDeriv` is Tau Ceti's
half-normalized linearization. -/
theorem normalizedCauchyRiemannDeriv_eq_normalizedCauchyRiemannLinearization {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u : U → V} {x : U} (h : cauchyRiemannOperator j J u x = 0)
    (ξ : U → V) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannLinearization j J u ξ x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannLinearization_def, h, comp_zero,
    zero_add]

/-- `normalizedCauchyRiemannDeriv` is additive in differentiable directions. -/
theorem normalizedCauchyRiemannDeriv_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ η : U → V)
    (x : U) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x) :
    normalizedCauchyRiemannDeriv j J u (ξ + η) x =
      normalizedCauchyRiemannDeriv j J u ξ x + normalizedCauchyRiemannDeriv j J u η x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    normalizedCauchyRiemannDeriv_def, cauchyRiemannLinearization_add j J u ξ η x hξ hη,
    Pi.add_apply, map_add, add_comp, comp_add, ← smul_add]
  abel_nf

/-- `normalizedCauchyRiemannDeriv` respects real multiples of the direction. -/
theorem normalizedCauchyRiemannDeriv_smul (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V)
    (x : U) (c : ℝ) :
    normalizedCauchyRiemannDeriv j J u (c • ξ) x = c • normalizedCauchyRiemannDeriv j J u ξ x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    cauchyRiemannLinearization_smul, Pi.smul_apply, map_smul, smul_comp, comp_smul, ← smul_add,
    smul_comm]

/-- `normalizedCauchyRiemannDeriv` at `x` depends only on the germ of the direction at `x`. -/
theorem _root_.Filter.EventuallyEq.normalizedCauchyRiemannDeriv_eq {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u ξ η : U → V} {x : U} (h : ξ =ᶠ[𝓝 x] η) :
    normalizedCauchyRiemannDeriv j J u ξ x = normalizedCauchyRiemannDeriv j J u η x := by
  rw [normalizedCauchyRiemannDeriv_def, normalizedCauchyRiemannDeriv_def,
    h.cauchyRiemannLinearization_eq, h.self_of_nhds]

/-- **The derivative of the half-normalized Cauchy–Riemann expression along a family of maps.**
For a family `u q` of maps `U → V`, jointly `C²` near `(p, x)`, and a field `J` of endomorphisms
differentiable at `u p x`, the derivative at `p` in the direction `h` of
`q ↦ J(u q x) ∘ (d(u q) ∘ j - J(u q x) ∘ d(u q)) / 2`, taken at `x`, is
`normalizedCauchyRiemannDeriv` of `u p` in the direction `y ↦ ∂_h u q y` at `q = p`. Unlike
Tau Ceti's `TauCeti.fderiv_normalizedCauchyRiemannOperator_apply`, the defect of `u p` need not
vanish at `x`, and `J` need not square to `-1`. -/
theorem fderiv_inv_two_smul_comp_cauchyRiemannOperator (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u : P → U → V) (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ J (u p x)) (h : P) :
    fderiv ℝ (fun q ↦ (2⁻¹ : ℝ) • (J (u q x)).comp (cauchyRiemannOperator j J (u q) x)) p h =
      normalizedCauchyRiemannDeriv j J (u p) (fun y ↦ fderiv ℝ (u · y) p h) x := by
  have hup : DifferentiableAt ℝ (u · x) p := by
    exact (hu.differentiableAt (by norm_num)).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x).differentiableAt
  have hJp : DifferentiableAt ℝ (Function.uncurry fun _ : P ↦ J) (p, u p x) :=
    hJ.comp (p, u p x) differentiableAt_snd
  have hcr := differentiableAt_cauchyRiemannOperator j (fun _ : P ↦ J) u p x hu hJp
  have hJu : DifferentiableAt ℝ (fun q ↦ J (u q x)) p := hJ.comp p hup
  rw [fderiv_fun_const_smul (hJu.clm_comp hcr), fderiv_clm_comp hJu hcr]
  ext v
  have hd := fderiv_cauchyRiemannOperator_apply j (fun _ : P ↦ J) u p x hu hJp h v
  simp only [fderiv_fun_const, zero_apply, sub_zero] at hd
  have hc : fderiv ℝ (fun q ↦ J (u q x)) p = (fderiv ℝ J (u p x)).comp (fderiv ℝ (u · x) p) :=
    fderiv_comp p hJ hup
  simp only [smul_apply, add_apply, comp_apply, compL_apply, flip_apply,
    normalizedCauchyRiemannDeriv_apply, hc, hd]
  rw [add_comm]

end NormalizedCauchyRiemannDeriv

namespace StableMap

open TauCeti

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
  rw [delbar_def, delbar_def, cauchyRiemannSection_def, cauchyRiemannSection_def,
    Filter.EventuallyEq.mfderiv_eq h]
  congr
  exact h.self_of_nhds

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
      fun t ↦ sectionInChart y u s z t + sectionInChart y u s' z t := by
  funext t
  exact ContinuousLinearMap.comp_add _ _ _

omit [IsManifold I 1 M] in
/-- The chart reading of a real multiple of a family is that multiple of its chart reading. -/
theorem sectionInChart_smul (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (c : ℝ) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ c • s t z) z = fun t ↦ c • sectionInChart y u s z t := by
  funext t
  ext v
  exact map_smul (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)) c (s t z v)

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
  have hev : (fun t ↦ (e ⟨u t z, s t z⟩).2) =ᶠ[nhds 0] sectionInChart y u s z := by
    filter_upwards [hu.preimage_mem_nhds ((chartAt H' y).open_source.mem_nhds hy)] with t ht
    exact TangentBundle.trivializationAt_hom_trivial_snd (F := ℂ) y ht (s t z)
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
  have hev : (fun t ↦ (trivializationAt (ℂ →L[ℝ] E')
      (fun x ↦ Trivial M ℂ x →L[ℝ] TangentSpace I x) (u 0 z) ⟨u t z, s t z⟩).2)
      =ᶠ[nhds 0] sectionInChart (u 0 z) u s z := by
    filter_upwards [hu.preimage_mem_nhds ((chartAt H' (u 0 z)).open_source.mem_nhds hx)]
      with t ht
    exact TangentBundle.trivializationAt_hom_trivial_snd (F := ℂ) _ ht (s t z)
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

/-- The derivative of a sum of families of sections is the sum of their derivatives, for families
along a family of maps continuous at `0` whose readings in the chart at `u 0 z` are
differentiable at `0`. -/
theorem sectionDeriv_add (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0)
    (hs' : DifferentiableAt ℝ (sectionInChart (u 0 z) u s' z) 0) :
    sectionDeriv u (fun t z ↦ s t z + s' t z) z = sectionDeriv u s z + sectionDeriv u s' z := by
  rw [sectionDeriv_eq_deriv_self hu, sectionDeriv_eq_deriv_self (s := s) hu,
    sectionDeriv_eq_deriv_self (s := s') hu, sectionInChart_add]
  exact deriv_add hs hs'

/-- The derivative of a real multiple of a family of sections is that multiple of its
derivative, for a family along a family of maps continuous at `0`. -/
theorem sectionDeriv_smul (hu : ContinuousAt (fun t ↦ u t z) 0) (c : ℝ) :
    sectionDeriv u (fun t z ↦ c • s t z) z = c • sectionDeriv u s z := by
  rw [sectionDeriv_eq_deriv_self hu, sectionDeriv_eq_deriv_self (s := s) hu, sectionInChart_smul]
  exact deriv_fun_const_smul_field c (sectionInChart (u 0 z) u s z)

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
      mfderiv 𝓘(ℝ) I (fun t ↦ u t ⟨i, y⟩) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ) I (fun t ↦ u' t ⟨i, y⟩) 0 (1 : ℝ)) :
    sectionDeriv u (fun t z ↦ delbar J (u t) z) ⟨i, x⟩ =
      sectionDeriv u' (fun t z ↦ delbar J (u' t) z) ⟨i, x⟩ := by
  have hx0 : u 0 ⟨i, x⟩ = u' 0 ⟨i, x⟩ := heq.self_of_nhds.1
  have hψ : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using
      (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  have hw : (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u 0 ⟨i, y⟩)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u' 0 ⟨i, y⟩ := by
    filter_upwards [hψ.eventually heq] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, hw.1, hx0]
  have hξ : (fun w ↦ deriv (fun t ↦
        extChartAt I (u 0 ⟨i, x⟩) (u t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩)) 0)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x x)] fun w ↦ deriv (fun t ↦
        extChartAt I (u' 0 ⟨i, x⟩) (u' t ⟨i, (extChartAt 𝓘(ℝ, ℂ) x).symm w⟩)) 0 := by
    filter_upwards [hψ.eventually (ContMDiffAt.eventually_deriv_extChartAt_apply_eq
        (f := fun t y ↦ u t ⟨i, y⟩) (hu.of_le one_le_two) (mem_extChartAt_source _)),
      hψ.eventually (ContMDiffAt.eventually_deriv_extChartAt_apply_eq
        (f := fun t y ↦ u' t ⟨i, y⟩) (hu'.of_le one_le_two) (mem_extChartAt_source _)),
      hψ.eventually heq] with w h1 h2 h3
    rw [h1, h2, h3.2, ← hx0, h3.1]
  rw [sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu,
    sectionDeriv_delbar_eq_normalizedCauchyRiemannDeriv J hu', hξ.normalizedCauchyRiemannDeriv_eq]
  ext v
  simp only [normalizedCauchyRiemannDeriv_apply, cauchyRiemannOperator_apply,
    cauchyRiemannLinearization_apply, hw.fderiv_eq, hw.self_of_nhds]
  rw [hx0]

end DelbarDeriv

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
