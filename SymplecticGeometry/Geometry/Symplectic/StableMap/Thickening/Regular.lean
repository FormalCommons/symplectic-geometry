/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening
public import SymplecticGeometry.Geometry.Symplectic.StableMap.InhomogeneousPerturbation

/-!
# The regular locus of the thickened spaces

This file begins the regular locus of the thickened spaces of stable maps ([Pardon2016],
Definition 9.2.5) with the frozen perturbation term of a thickened map.

* `SymplecticGeometry.StableMap.Datum.pullbackPerturbation J α φ`: for a thickening datum `α`
  and an isomorphism `φ` from a marked curve to a fibre of its chart, the perturbation term with
  parameters in the obstruction space `α.E` whose value at a map `u`, a point `z` and a vector
  `e` is the antilinear part, for the complex structure of the curve and for `J` at `u z`, of
  `α.pullback e φ u z` (`SymplecticGeometry.StableMap.Datum.pullback`). The pullback is only known
  to be differentiable in the point of the curve, so the term is built from
  `SymplecticGeometry.StableMap.Perturbation.ofPointwise`, which asks smoothness in `u z` alone
  (`SymplecticGeometry.StableMap.Datum.isPointwiseTerm_complexAntilinearPart_pullback`); since
  these terms are linear in `e`, it is
  `SymplecticGeometry.StableMap.Perturbation.ofPointwiseLinear` of them.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation x`: for a thickened map `x`, the
  sum over the data `α` of the terms of `α` along the fixed isomorphisms `x.φ α`, each read on
  the `α`-th factor of the parameters `(α : A) → α.val.E`, for the structure `Jfam x.p`. It is
  linear in the parameters, as every perturbation term is, and by the thickened equation
  `∂bar_{J_p} x.u` plus its value at `(x.u, x.e)` vanishes
  (`SymplecticGeometry.StableMap.ThickenedMap.delbar_add_frozenPerturbation_eq_zero`).

The isomorphisms `x.φ α` are held fixed here. In Pardon's definition the extra marks, and with
them `φ α`, move with the map; the perturbation term that the regular locus uses adds to the
frozen term a term for that motion.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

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
        (J.almostComplexStructureAt y).toLinearMap (α.pullback e φ (fun _ ↦ y) z) :
          ℂ →ₗ[ℝ] TangentSpace I y) where
  isComplexAntilinear z y :=
    isComplexAntilinear_complexAntilinearPart (AlmostComplexStructure.square_neg _)
      (AlmostComplexStructure.square_neg _) _
  contMDiffOn_continuousLinearMapAt_comp z y₀ :=
    (α.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback J e φ z y₀).of_le
      (by simp)

/-- **The perturbation term of a datum along an isomorphism** `φ` from a marked curve to a fibre
of its chart, with parameters in the obstruction space `α.E`: its value at a map `u`, a point `z`
and a vector `e` is the antilinear part, for the complex structure of the component of `z` and for
`J` at `u z`, of the pullback of the perturbation of `e` along `φ`
(`Datum.pullbackPerturbation_toFun_apply`). It is the perturbation term of the pointwise terms of
`Datum.isPointwiseTerm_complexAntilinearPart_pullback`, which are linear in `e`
(`Perturbation.ofPointwiseLinear`), as the composite of `Datum.pullbackₗ` at the constant map with
the antilinear part. -/
def pullbackPerturbation : Perturbation X α.E J :=
  Perturbation.ofPointwiseLinear (T := fun z y ↦
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        (J.almostComplexStructureAt y).toLinearMap ∘ₗ α.pullbackₗ φ (fun _ ↦ y) z)
    fun e ↦ by
      simpa only [LinearMap.comp_apply, pullbackₗ_apply, LinearEquiv.coe_toLinearMap] using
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
        (J.almostComplexStructureAt (u z)).toLinearMap (α.pullback e φ u z)) := by
  rw [pullbackPerturbation, Perturbation.ofPointwiseLinear_toFun_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, pullbackₗ_apply, LinearEquiv.coe_toLinearMap,
    ← α.pullback_eq_pullback_const e φ u z]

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
        (α.val.pullback (e α) (x.φ α) u z)) := by
  simp [frozenPerturbation, sum_apply]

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
