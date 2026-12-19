/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap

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
`TauCeti.Geometry.Symplectic.JHolomorphic.Linearization` apply to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.3.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1.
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
  have hop : cauchyRiemannOperator
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).inChart x
          (extChartAt 𝓘(ℝ, ℂ) x x))
        (J.inChart (u ⟨i, x⟩)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x fun y ↦ u ⟨i, y⟩)
        (extChartAt 𝓘(ℝ, ℂ) x x) =
      (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x).comp
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)).toEndomorphism x) -
        (J.toEndomorphism (u ⟨i, x⟩)).comp (mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ u ⟨i, y⟩) x) := by
    ext v
    rw [cauchyRiemannOperator_apply, hu.fderiv_writtenInExtChartAt,
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), J.inChart_extChartAt_self,
      SmoothAlmostComplexStructure.inChart_extChartAt_self]
    -- `ext` reads `v` in the model space `ℂ`, while the right side is typed on the tangent spaces,
    -- which are definitionally `ℂ` and `E'`; so `sub_apply` and `comp_apply` do not match.
    rfl
  rw [hop, delbar_def, cauchyRiemannSection_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, J.square_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp]
  -- reduces the projections `⟨i, x⟩.1` and `⟨i, x⟩.2` that `delbar_def` leaves
  dsimp only
  rw [smul_smul, show (-2 : ℝ) * 2⁻¹ = -1 by norm_num, neg_one_smul, neg_add, neg_neg,
    sub_eq_neg_add]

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
