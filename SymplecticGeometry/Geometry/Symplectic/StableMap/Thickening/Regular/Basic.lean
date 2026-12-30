/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart

/-!
# The regular locus of the thickened spaces: the pullback perturbation term and the frozen term

This file begins the regular locus of the thickened spaces of stable maps ([Pardon2016],
Definition 9.2.5). It builds the perturbation term of a thickening datum along an isomorphism to a
fibre of its chart, and from these the frozen perturbation term of a thickened map. The
derivative in the marks of the pullback along an unfolding, which serves the mark term
(`Thickening/Regular/MarkTerm/Basic.lean`) and the derivative of the moving term
(`Thickening/Regular/MovingPullback/Deriv.lean`), is stated for any relative form of a chart in
`Thickening/PullbackIsoDeriv.lean` (`SymplecticGeometry.CurveChart.pullbackIsoDeriv`).

* `SymplecticGeometry.StableMap.Datum.pullbackPerturbation J α φ`: for a thickening datum `α`
  and an isomorphism `φ` from a marked curve to a fibre of its chart, the perturbation term with
  parameters in the obstruction space `α.E` whose value at a map `u`, a point `z` and a vector
  `e` is the antilinear part, for the complex structure of the curve and for `J` at `u z`, of
  `α.chart.pullback (α.perturbation e).val φ u z` (`SymplecticGeometry.CurveChart.pullback`). The
  pullback is only known to be differentiable in the point of the curve, so the term is built from
  `SymplecticGeometry.StableMap.Perturbation.ofPointwise`, which asks smoothness in `u z` alone
  (`SymplecticGeometry.StableMap.Datum.isPointwiseTerm_complexAntilinearPart_pullback`); since
  these terms are linear in `e`, it is
  `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear` of them.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation x`: for a thickened map `x`, the sum
  over the data `α` of the terms of `α` along the fixed isomorphisms `(x.presentation α).φ`, each
  read on the `α`-th factor of the parameters `(α : A) → α.val.E`, for the structure `Jfam x.p`. It
  is linear in the parameters, as every perturbation term is, and by the thickened equation
  `∂bar_{J_p} x.u` plus its value at `(x.u, x.e)` vanishes
  (`SymplecticGeometry.StableMap.ThickenedMap.delbar_add_frozenPerturbation_eq_zero`). At a point
  `z` it depends on the map `u` only through `u z`
  (`SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_toFun_eq_const`).


The pointwise terms rest on the smoothness in the target point of the antilinear part of the
pullback of a smooth relative form
(`CurveChart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback`),
applied to the perturbation `(α.perturbation e).val`, which is a smooth relative form
(`SymplecticGeometry.CurveChart.perturbationForms_le_smoothRelativeForms`).


## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.1, Definitions 9.2.1, 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] {d : FlagPairData ι Flag X}
  (J : SmoothAlmostComplexStructure I M) (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

/-- At each point `z` and target point `y`, the antilinear part, for the complex structure of the
component of `z` and for `J y`, of the pullback of the perturbation of `e` along `φ` for the
constant map with value `y` is a pointwise term. -/
theorem isPointwiseTerm_complexAntilinearPart_pullback (e : α.E) :
    Perturbation.IsPointwiseTerm J fun (z : Σ i, X i) (y : M) ↦
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap
        (α.chart.pullback (α.perturbation e).val φ (fun _ ↦ y) z) :
          ℂ →ₗ[ℝ] TangentSpace I y) where
  isComplexAntilinear z y :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    (α.chart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback J
      (α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property) φ z
        y₀).of_le (by simp)

/-- The pointwise terms of `Datum.pullbackPerturbation`, written with the continuous operator
`complexAntilinearPartContinuousLinearMap`, are the antilinear parts of the pullbacks. -/
private theorem complexAntilinearPartContinuousLinearMap_perturbationPullbackₗ_apply
    (z : Σ i, X i) (y : M) (e : α.E) :
    ((complexAntilinearPartContinuousLinearMap (V := ℂ) (W := F)
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).toEndomorphism z.2)
        (J.toEndomorphism y)).toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      α.chart.perturbationPullbackₗ α.perturbation φ (fun _ ↦ y) z) e =
    LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap
        (α.chart.pullback (α.perturbation e).val φ (fun _ ↦ y) z)) := by
  refine (J.complexAntilinearPartContinuousLinearMap_toEndomorphism_apply _ z.2 y _).trans ?_
  congr 2
  -- `exact` sees through `LinearMap.comp_apply` and `LinearMap.toContinuousLinearMap`, which
  -- `rw` and `simp` do not rewrite here: the composite is typed with `ℂ →ₗ[ℝ] F` in place of
  -- the tangent spaces.
  exact α.chart.perturbationPullbackₗ_apply α.perturbation φ _ z e

/-- **The perturbation term of a datum along an isomorphism** `φ` from a marked curve to a fibre
of its chart, with parameters in the obstruction space `α.E`: its value at a map `u`, a point `z`
and a vector `e` is the antilinear part, for the complex structure of the component of `z` and for
`J` at `u z`, of the pullback of the perturbation of `e` along `φ`
(`Datum.pullbackPerturbation_toFun_apply`). It is the perturbation term of the pointwise terms of
`Datum.isPointwiseTerm_complexAntilinearPart_pullback`, which are linear in `e`
(`Perturbation.ofPointwiseLinear`), as the composite of `CurveChart.perturbationPullbackₗ` for the
perturbation at the constant map and the antilinear part
(`TauCeti.complexAntilinearPartContinuousLinearMap`). -/
def pullbackPerturbation : Perturbation X α.E J :=
  Perturbation.ofPointwiseLinear (T := fun z y ↦
    (complexAntilinearPartContinuousLinearMap (V := ℂ) (W := F)
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).toEndomorphism z.2)
        (J.toEndomorphism y)).toLinearMap ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      α.chart.perturbationPullbackₗ α.perturbation φ (fun _ ↦ y) z)
    fun e ↦ by
      convert α.isPointwiseTerm_complexAntilinearPart_pullback J φ e using 3 with z y
      exact α.complexAntilinearPartContinuousLinearMap_perturbationPullbackₗ_apply J φ z y e

/-- The value of the perturbation term of a datum along `φ`: the antilinear part, for the complex
structure of the component of `z` and for `J (u z)`, of the pullback of the perturbation of `e`
along `φ`. -/
@[simp]
theorem pullbackPerturbation_toFun_apply (u : (Σ i, X i) → M) (z : Σ i, X i) (e : α.E) :
    (α.pullbackPerturbation J φ).toFun u z e = LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt (u z)).toLinearMap
        (α.chart.pullback (α.perturbation e).val φ u z)) := by
  rw [pullbackPerturbation, Perturbation.ofPointwiseLinear_toFun_apply,
    α.chart.pullback_eq_pullback_const (α.perturbation e).val φ u z]
  exact α.complexAntilinearPartContinuousLinearMap_perturbationPullbackₗ_apply J φ z (u z) e

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- **The frozen perturbation term** of a thickened map `x`, for the structure `Jfam x.p` on the
normalization of its curve, with parameters `(α : A) → α.val.E`: the sum over the data `α` of the
perturbation terms of `α` along the fixed isomorphisms `(x.presentation α).φ`, each read on the
`α`-th parameter. Its value at a map `u`, a point `z` and parameters `e` is the sum over `α` of the
antilinear parts, for `Jfam x.p` at `u z`, of the pullbacks of the perturbations of `e α` along
`(x.presentation α).φ` (`ThickenedMap.frozenPerturbation_toFun_apply`), so it depends on `u` only
through `u z`. -/
def frozenPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (α.val.pullbackPerturbation (Jfam x.p) (x.presentation α).φ).comp
      (ContinuousLinearMap.proj α)

/-- The value of the frozen perturbation term of a thickened map `x`: the sum over the data `α`
of the antilinear parts, for the complex structure of the curve and for `Jfam x.p` at `u z`, of
the pullbacks of the perturbations of `e α` along `(x.presentation α).φ`. -/
@[simp]
theorem frozenPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun u z e = ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e α)).val (x.presentation α).φ u z)) := by
  simp [frozenPerturbation, sum_apply]

/-- The value of the frozen perturbation term of a thickened map `x` at the vector of parameters
that is `e` at the datum `α` and zero at the other data: the antilinear part, for the complex
structure of the curve and for `Jfam x.p` at `u z`, of the pullback of the perturbation of `e`
along `(x.presentation α).φ`. -/
theorem frozenPerturbation_toFun_single [DecidableEq A] (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) (α : A) (e : α.val.E) :
    x.frozenPerturbation.toFun u z (Pi.single (M := fun a : A ↦ a.val.E) α e) =
      LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
          (α.val.chart.pullback (α.val.perturbation e).val (x.presentation α).φ u z)) := by
  rw [frozenPerturbation_toFun_apply, Finset.sum_eq_single α]
  · rw [Pi.single_eq_same (M := fun a : A ↦ a.val.E)]
  · intro a _ ha
    rw [Pi.single_eq_of_ne (M := fun a : A ↦ a.val.E) ha, map_zero, ZeroMemClass.coe_zero,
      CurveChart.pullback_zero, map_zero, map_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The frozen perturbation term at `z` depends on the map `u` only through its value `u z`: it is
the term at the constant map with that value. -/
theorem frozenPerturbation_toFun_eq_const (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i) :
    x.frozenPerturbation.toFun u z = x.frozenPerturbation.toFun (fun _ ↦ u z) z := by
  ext e : 1
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [α.val.chart.pullback_eq_pullback_const (α.val.perturbation (e α)).val (x.presentation α).φ u
      z]

/-- **The thickened equation through the frozen term**: at the map and the vectors of a thickened
map `x`, `∂bar_{J_p} x.u` plus the frozen perturbation term vanishes at every point. -/
theorem delbar_add_frozenPerturbation_eq_zero (z : Σ i, x.curve.X i) :
    delbar (Jfam x.p) x.u z + x.frozenPerturbation.toFun x.u z x.e = 0 := by
  refine ContinuousLinearMap.coe_injective ?_
  rw [frozenPerturbation_toFun_apply, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_zero]
  simpa using x.delbar_add_sum_eq_zero z

end ThickenedMap

end StableMap

end SymplecticGeometry

end
