/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford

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
* `SymplecticGeometry.StableMap.Datum.pullback_trans_eq_of_fibreHomeomorph`: the pullback of
  the perturbation along an isomorphism followed by an arrow between fibres of the chart that is
  the identity on its total space is the pullback along the isomorphism alone. The moving term
  (`Thickening/Regular/MovingPullback/Basic.lean`) uses it.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation x`: for a thickened map `x`, the
  sum over the data `α` of the terms of `α` along the fixed isomorphisms `x.φ α`, each read on
  the `α`-th factor of the parameters `(α : A) → α.val.E`, for the structure `Jfam x.p`. It is
  linear in the parameters, as every perturbation term is, and by the thickened equation
  `∂bar_{J_p} x.u` plus its value at `(x.u, x.e)` vanishes
  (`SymplecticGeometry.StableMap.ThickenedMap.delbar_add_frozenPerturbation_eq_zero`). At a
  point `z` it depends on the map `u` only through `u z`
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

/-- **The perturbation term of a datum along an isomorphism** `φ` from a marked curve to a fibre
of its chart, with parameters in the obstruction space `α.E`: its value at a map `u`, a point `z`
and a vector `e` is the antilinear part, for the complex structure of the component of `z` and for
`J` at `u z`, of the pullback of the perturbation of `e` along `φ`
(`Datum.pullbackPerturbation_toFun_apply`). It is the perturbation term of the pointwise terms of
`Datum.isPointwiseTerm_complexAntilinearPart_pullback`, which are linear in `e`
(`Perturbation.ofPointwiseLinear`), as the composite of the perturbation, `CurveChart.pullbackₗ` at
the constant map and the antilinear part. -/
def pullbackPerturbation : Perturbation X α.E J :=
  Perturbation.ofPointwiseLinear (T := fun z y ↦
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap ∘ₗ α.chart.pullbackₗ φ (fun _ ↦ y) z ∘ₗ
          (α.chart.perturbationForms I M).subtype ∘ₗ α.perturbation)
    fun e ↦ by
      simpa only [LinearMap.comp_apply, CurveChart.pullbackₗ_apply, Submodule.subtype_apply,
        LinearEquiv.coe_toLinearMap] using
        α.isPointwiseTerm_complexAntilinearPart_pullback J φ e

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
  rw [pullbackPerturbation, Perturbation.ofPointwiseLinear_toFun_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, CurveChart.pullbackₗ_apply,
    LinearEquiv.coe_toLinearMap]
  rw [← α.chart.pullback_eq_pullback_const (α.perturbation e).val φ u z]

omit [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] in
/-- **The pullback along an arrow followed by an identity of the total space.** If `ψ` acts as
`φ`, and `f` is an arrow from the curve over `b`, with any marking, to the curve over `b'` that
sends each point to itself in the total space of the chart, then the pullback along `ψ` followed
by `f` is the pullback along `φ`: such an arrow lies over `b' = b` and acts as the identity. -/
theorem pullback_trans_eq_of_fibreHomeomorph (e : α.E) {m m' : Marking d (Fin n ⊕ Fin α.r)}
    {b b' : α.chart.B} {m₁ : Marking (α.chart.fibre b).data (Fin n ⊕ Fin α.r)}
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m m₁) (f : AuxiliaryIso 𝓘(ℂ) ∞ m₁ (α.chart.fibre b').marking)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking) (hψ : ∀ z, ψ z = φ z)
    (hf : ∀ z, (α.chart.fibreHomeomorph b' (Quotient.mk _ (f z)) : α.chart.X) =
      α.chart.fibreHomeomorph b (Quotient.mk _ z))
    (u : (Σ i, X i) → M) :
    α.chart.pullback (α.perturbation e).val (ψ.trans f) u =
      α.chart.pullback (α.perturbation e).val φ u := by
  obtain rfl : b' = b := α.chart.eq_of_fibreHomeomorph _ hf
  have hf' := α.chart.toIso_eq_refl_of_fibreHomeomorph f hf
  refine α.chart.pullback_congr (α.perturbation e).val (funext fun z ↦ ?_) u
  rw [AuxiliaryIso.trans_apply, ← AuxiliaryIso.coe_toIso f, hf', Iso.refl_apply, hψ]

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} (x : ThickenedMap Jfam β A)

/-- **The frozen perturbation term** of a thickened map `x`, for the structure `Jfam x.p` on the
normalization of its curve, with parameters `(α : A) → α.val.E`: the sum over the data `α` of the
perturbation terms of `α` along the fixed isomorphisms `x.φ α`, each read on the `α`-th
parameter. Its value at a map `u`, a point `z` and parameters `e` is the sum over `α` of the
antilinear parts, for `Jfam x.p` at `u z`, of the pullbacks of the perturbations of `e α` along
`x.φ α` (`ThickenedMap.frozenPerturbation_toFun_apply`), so it depends on `u` only through
`u z`. -/
def frozenPerturbation : Perturbation x.curve.X ((α : A) → α.val.E) (Jfam x.p) :=
  ∑ α : A, (α.val.pullbackPerturbation (Jfam x.p) (x.φ α)).comp (ContinuousLinearMap.proj α)

/-- The value of the frozen perturbation term of a thickened map `x`: the sum over the data `α`
of the antilinear parts, for the complex structure of the curve and for `Jfam x.p` at `u z`, of
the pullbacks of the perturbations of `e α` along `x.φ α`. -/
@[simp]
theorem frozenPerturbation_toFun_apply (u : (Σ i, x.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun u z e = ∑ α : A, LinearMap.toContinuousLinearMap
      (complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e α)).val (x.φ α) u z)) := by
  simp [frozenPerturbation, sum_apply]

/-- The value of the frozen perturbation term of a thickened map `x` at the vector of parameters
that is `e` at the datum `α` and zero at the other data: the antilinear part, for the complex
structure of the curve and for `Jfam x.p` at `u z`, of the pullback of the perturbation of `e`
along `x.φ α`. -/
theorem frozenPerturbation_toFun_single [DecidableEq A] (u : (Σ i, x.curve.X i) → M)
    (z : Σ i, x.curve.X i) (α : A) (e : α.val.E) :
    x.frozenPerturbation.toFun u z (Pi.single (M := fun a : A ↦ a.val.E) α e) =
      LinearMap.toContinuousLinearMap
        (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ
            (x.curve.X z.1)).almostComplexStructureAt z.2).toLinearMap
          ((Jfam x.p).almostComplexStructureAt (u z)).toLinearMap
          (α.val.chart.pullback (α.val.perturbation e).val (x.φ α) u z)) := by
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
  rw [α.val.chart.pullback_eq_pullback_const (α.val.perturbation (e α)).val (x.φ α) u z]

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
