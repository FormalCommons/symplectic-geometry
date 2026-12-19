/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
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

namespace StableMap

open TauCeti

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

end StableMap

end SymplecticGeometry

namespace TangentBundle

open Bundle

variable {F E' H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I 1 M]

/-- The trivialization at `y` of the bundle of continuous linear maps from a trivial bundle to the
tangent bundle sends a map `φ : F →L[ℝ] T_x M` over a point `x` of the chart at `y` to its
composite with the derivative of the extended chart at `y`. -/
theorem trivializationAt_hom_trivial_snd (y : M) {x : M} (hx : x ∈ (chartAt H' y).source)
    (φ : F →L[ℝ] TangentSpace I x) :
    (trivializationAt (F →L[ℝ] E') (fun x ↦ Trivial M F x →L[ℝ] TangentSpace I x) y
      ⟨x, φ⟩).2 = ((mfderiv I 𝓘(ℝ, E') (extChartAt I y) x).comp φ : F →L[ℝ] E') := by
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    continuousLinearMapAt_trivializationAt hx]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.symmL_trivialization]
  -- What is left is `ContinuousLinearMap.comp_id`, up to the identification of `Trivial M F x`
  -- and `T_{extChartAt I y x} E'` with `F` and `E'`, which `simp` does not see.
  rfl

/-- The inverse trivialization at `y` of the bundle of continuous linear maps from a trivial
bundle to the tangent bundle, over a point `x` of the chart at `y`, composes with the inverse of
the derivative of the extended chart at `y`. -/
theorem symmL_trivializationAt_hom_trivial_apply (y : M) {x : M}
    (hx : x ∈ (chartAt H' y).source) (φ : F →L[ℝ] E') :
    (trivializationAt (F →L[ℝ] E') (fun x ↦ Trivial M F x →L[ℝ] TangentSpace I x) y).symmL
      ℝ x φ = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) x).inverse.comp φ := by
  set e := trivializationAt (F →L[ℝ] E') (fun x ↦ Trivial M F x →L[ℝ] TangentSpace I x) y
  have hb : x ∈ e.baseSet := by simpa [e] using hx
  have h : e.continuousLinearMapAt ℝ x
      ((mfderiv I 𝓘(ℝ, E') (extChartAt I y) x).inverse.comp φ) = φ := by
    rw [e.continuousLinearMapAt_apply_of_mem ℝ hb, trivializationAt_hom_trivial_snd y hx]
    ext v
    exact (isInvertible_mfderiv_extChartAt (by simpa using hx)).self_apply_inverse _
  conv_lhs => rw [← h]
  exact e.symmL_continuousLinearMapAt hb _

end TangentBundle

namespace SymplecticGeometry

namespace StableMap

open Bundle TauCeti

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]

/-- A family `s t z : T_z C →L[ℝ] T_{u t z} M` of maps along a family `u t` of maps from the
normalization, read in the extended chart of `M` at `y`: at `t`, the map `s t z` followed by the
derivative of that chart at `u t z`, a map `ℂ →L[ℝ] E'` whose type no longer depends on `t`. -/
def sectionInChart (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    ℂ →L[ℝ] E' :=
  (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z)

omit [IsManifold I ∞ M] in
/-- The definition of the reading of a family of sections in a chart. -/
theorem sectionInChart_def (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    sectionInChart y u s z t = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z) :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- The chart reading of a sum of families is the sum of their chart readings. -/
theorem sectionInChart_add (y : M) (u : ℝ → (Σ i, C i) → M)
    (s s' : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ s t z + s' t z) z =
      fun t ↦ sectionInChart y u s z t + sectionInChart y u s' z t := by
  funext t
  exact ContinuousLinearMap.comp_add _ _ _

omit [IsManifold I ∞ M] in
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
`0` of the reading of the family in that chart. This needs neither a zero nor differentiability:
it is the definition, read in this chart. -/
theorem sectionDeriv_eq_deriv_self (hu : ContinuousAt (fun t ↦ u t z) 0)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    sectionDeriv u s z v = deriv (sectionInChart (u 0 z) u s z) 0 v := by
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
  have hinv (w : E') : (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u 0 z)).inverse w = w := by
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).inverse_apply_eq.2 ?_
    rw [mfderiv_extChartAt_self]
    exact (ContinuousLinearMap.id_apply w).symm
  have h := congrArg (fun L ↦ L v) ((congrArg _ (mvfderiv_apply_one_eq_deriv _ _)).trans
    (TangentBundle.symmL_trivializationAt_hom_trivial_apply (I := I) _ hx
      (deriv (sectionInChart (u 0 z) u s z) 0)))
  exact @Eq.trans (TangentSpace I (u 0 z)) _ _ _ h (hinv _)

/-- The derivative of a sum of families of sections is the sum of their derivatives, for families
along a family of maps continuous at `0` whose readings in the chart at `u 0 z` are
differentiable at `0`. -/
theorem sectionDeriv_add (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0)
    (hs' : DifferentiableAt ℝ (sectionInChart (u 0 z) u s' z) 0) :
    sectionDeriv u (fun t z ↦ s t z + s' t z) z = sectionDeriv u s z + sectionDeriv u s' z := by
  have h : deriv (sectionInChart (u 0 z) u (fun t z ↦ s t z + s' t z) z) 0 =
      deriv (sectionInChart (u 0 z) u s z) 0 + deriv (sectionInChart (u 0 z) u s' z) 0 := by
    rw [sectionInChart_add]
    exact deriv_add hs hs'
  ext v
  exact @Eq.trans (TangentSpace I (u 0 z)) _ _ _ (sectionDeriv_eq_deriv_self hu v)
    ((congrArg (fun L : ℂ →L[ℝ] E' ↦ L v) h).trans (congrArg₂ (· + ·)
      (sectionDeriv_eq_deriv_self hu v).symm (sectionDeriv_eq_deriv_self hu v).symm))

/-- The derivative of a real multiple of a family of sections is that multiple of its
derivative, for a family along a family of maps continuous at `0` whose reading in the chart at
`u 0 z` is differentiable at `0`. -/
theorem sectionDeriv_smul (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0) (c : ℝ) :
    sectionDeriv u (fun t z ↦ c • s t z) z = c • sectionDeriv u s z := by
  have h : deriv (sectionInChart (u 0 z) u (fun t z ↦ c • s t z) z) 0 =
      c • deriv (sectionInChart (u 0 z) u s z) 0 := by
    rw [sectionInChart_smul]
    exact deriv_const_smul c hs
  ext v
  exact @Eq.trans (TangentSpace I (u 0 z)) _ _ _ (sectionDeriv_eq_deriv_self hu v)
    ((congrArg (fun L : ℂ →L[ℝ] E' ↦ L v) h).trans
      (congrArg (c • ·) (sectionDeriv_eq_deriv_self hu v).symm))

/-- The zero family of sections, along a family of maps continuous at `0`, has derivative `0`. -/
@[simp]
theorem sectionDeriv_zero (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionDeriv (I := I) u (fun _ _ ↦ 0) z = 0 :=
  congrArg (fun L ↦ L (1 : ℝ)) (sectionLinearization_zero (IM := 𝓘(ℝ, ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (x := 0) hu)

/-- **The derivative of a family of antilinear sections is antilinear.** Let `s` be a family of
sections, with a zero at `t = 0`, along a family of maps continuous at `0`, whose reading in the
chart at `u 0 z` is differentiable at `0`. If, for `t` near `0`, each `s t z` is complex
antilinear from `j` to `J (u t z)`, then its derivative is complex antilinear from `j` to
`J (u 0 z)`. The variation of `J (u t z)` contributes nothing, since `s 0 z = 0`. -/
theorem isComplexAntilinear_sectionDeriv (J : SmoothAlmostComplexStructure I M)
    {j : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2}
    (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0) (h0 : s 0 z = 0)
    (hj : ∀ᶠ t in nhds 0,
      IsComplexAntilinear j (J.almostComplexStructureAt (u t z)).toLinearMap (s t z).toLinearMap) :
    IsComplexAntilinear j (J.almostComplexStructureAt (u 0 z)).toLinearMap
      (sectionDeriv u s z).toLinearMap := by
  -- `Jc t` is `J (u t z)` read in the trivialization of the tangent bundle at `u 0 z`.
  obtain ⟨Jc, hJc_def⟩ : ∃ Jc : ℝ → E' →L[ℝ] E', Jc = fun t ↦
      ContinuousLinearMap.inCoordinates E' (TangentSpace I) E' (TangentSpace I) (u 0 z) (u t z)
        (u 0 z) (u t z) (J.toEndomorphism (u t z)) := ⟨_, rfl⟩
  have hJc : ContinuousAt Jc 0 := by
    rw [hJc_def]
    exact ((continuousAt_hom_bundle (RingHom.id ℝ) (fun t ↦ TotalSpace.mk' (E' →L[ℝ] E') (u t z)
      (J.toEndomorphism (u t z)))).1
      (J.toEndomorphism.contMDiff.continuous.continuousAt.comp hu)).2
  have hx₀ := mem_chart_source H' (u 0 z)
  -- Near `0`, the antilinearity of `s t z` reads `A t (j v) = -Jc t (A t v)` in the chart.
  have hkey : ∀ᶠ t in nhds 0, ∀ v, sectionInChart (u 0 z) u s z t (j v) =
      -(Jc t (sectionInChart (u 0 z) u s z t v)) := by
    filter_upwards [hj, hu.preimage_mem_nhds ((chartAt H' (u 0 z)).open_source.mem_nhds hx₀)]
      with t ht hb v
    have hb' : u t z ∈ (trivializationAt E' (TangentSpace I) (u 0 z)).baseSet := by simpa using hb
    have h := ht.apply v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
    simp only [ContinuousLinearMap.coe_coe] at h
    have e1 := (trivializationAt E' (TangentSpace I) (u 0 z)).symmL_continuousLinearMapAt (R := ℝ)
      hb' (s t z v)
    rw [hJc_def, sectionInChart_def, ← TangentBundle.continuousLinearMapAt_trivializationAt hb]
    -- `ContinuousLinearMap.inCoordinates` is by definition this composite, which Mathlib states
    -- by no lemma.
    change _ = -((trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u t z)
      (J.toEndomorphism (u t z) ((trivializationAt E' (TangentSpace I) (u 0 z)).symmL ℝ (u t z)
        ((trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u t z)
          (s t z v)))))
    rw [e1, ← map_neg, ← h]
    -- `ContinuousLinearMap.comp_apply`, which `rw` cannot use here: it sees `s t z` as a map
    -- into `T_{u t z} M` and the chart derivative as a map out of a fibre written differently.
    rfl
  have hA0 : sectionInChart (u 0 z) u s z 0 = 0 := by
    rw [sectionInChart_def, h0]
    exact ContinuousLinearMap.comp_zero _
  have hJc0 (w : E') : Jc 0 w = J (u 0 z) w := by
    simp only [hJc_def, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_trivializationAt hx₀,
      TangentBundle.symmL_trivializationAt hx₀, mfderiv_extChartAt_self,
      mfderivWithin_range_extChartAt_symm]
    -- Both chart derivatives are identities of `E'`, read as tangent spaces.
    rfl
  have hderiv (v : TangentSpace 𝓘(ℝ, ℂ) z.2) : deriv (sectionInChart (u 0 z) u s z) 0 (j v) =
      -(J (u 0 z) (deriv (sectionInChart (u 0 z) u s z) 0 v)) := by
    have happ (w : ℂ) : deriv (fun t ↦ sectionInChart (u 0 z) u s z t w) 0 =
        deriv (sectionInChart (u 0 z) u s z) 0 w := by
      rw [deriv_clm_apply hs (differentiableAt_const w), deriv_const, map_zero, add_zero]
    have hg : DifferentiableAt ℝ (fun t ↦ sectionInChart (u 0 z) u s z t v) 0 :=
      hs.clm_apply (differentiableAt_const _)
    have hfg : (fun t ↦ (-Jc t) (sectionInChart (u 0 z) u s z t v)) =ᶠ[nhds 0]
        fun t ↦ sectionInChart (u 0 z) u s z t (j v) := by
      filter_upwards [hkey] with t ht
      exact (ht v).symm
    have h := congrArg (fun L ↦ L (1 : ℝ)) (mvfderiv_eq_comp_of_eventuallyEq_clm_apply hfg
      hJc.neg hg.mdifferentiableAt ((congrArg (fun L : ℂ →L[ℝ] E' ↦ L v) hA0).trans (zero_apply v)))
    simp only [mvfderiv_apply_one_eq_deriv] at h
    refine (happ (j v)).symm.trans (h.trans ((congrArg (-Jc 0)
      (mvfderiv_apply_one_eq_deriv _ _)).trans ?_))
    exact (congrArg (fun w ↦ -(Jc 0 w)) (happ v)).trans (congrArg Neg.neg (hJc0 _))
  refine isComplexAntilinear_of_apply fun v ↦ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]
  exact @Eq.trans (TangentSpace I (u 0 z)) _ _ _ (sectionDeriv_eq_deriv_self hu (j v))
    ((hderiv v).trans (congrArg (fun w ↦ -(J (u 0 z) w)) (sectionDeriv_eq_deriv_self hu v).symm))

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
