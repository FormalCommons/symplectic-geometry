/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Action
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic

/-!
# The frozen perturbation term under the action of the groups of the data
A family `γ : (α : A) → α.val.Γ` of elements of the groups of the data acts on thickened maps:
`γ • x` has the curve, map, parameter and markings of `x`, and its isomorphism `φ α` is that of `x`
followed by the isomorphism of fibres `α.val.chart.fibreIso (γ α) (x.presentation α).b`. This file
shows that the frozen perturbation term of `γ • x` is that of `x` read through the inverse of the
continuous linear equivalence
`(Representation.externalPi fun α ↦ α.val.ρ).toContinuousLinearEquiv γ` by which `γ` acts on the
obstruction spaces (Tau Ceti's external product of the representations of the data), which applies
`α.val.ρ (γ α)⁻¹` on the factor of each datum `α`. This is a step towards the invariance of the
regular locus of the thickened spaces under the action of the groups of the data ([Pardon2016],
Definitions 9.2.4 and 9.2.5).

* `SymplecticGeometry.StableMap.ThickenedMap.smul_frozenPerturbation`: the frozen term of `γ • x`
  is the frozen term of `x` composed with the inverse of that equivalence. Each summand is a
  pullback along `(x.presentation α).φ` followed by `fibreIso`; writing
  `e α` as `α.val.ρ (γ α) (α.val.ρ (γ α)⁻¹ (e α))`, the invariance of the pullback
  (`SymplecticGeometry.StableMap.Datum.pullback_perturbation_trans_fibreIso`) removes `fibreIso`.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_eq_smul_comp`: the converse
  form, the frozen term of `x` as that of `γ • x` composed with that equivalence, whose value at
  `x.e` is `(γ • x).e` (`ThickenedMap.externalPi_toContinuousLinearEquiv_e`); this is the form
  that `SymplecticGeometry.StableMap.IsRegularAt.of_comp` takes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **The frozen term under the action of the groups of the data.** For a family `γ` of elements
of the groups of the data of `A` and a thickened map `x`, the frozen perturbation term of `γ • x`
is that of `x` read through the inverse of the action of `γ` on the obstruction spaces, that is,
through `α.val.ρ (γ α)⁻¹` on the factor of each datum `α`. -/
theorem smul_frozenPerturbation (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    (γ • x).frozenPerturbation =
      x.frozenPerturbation.comp
        (((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).symm :
          _ →L[ℝ] _) := by
  ext u z : 3
  refine ContinuousLinearMap.ext fun e ↦ ?_
  rw [Perturbation.toFun_comp, ContinuousLinearMap.comp_apply, frozenPerturbation_toFun_apply,
    frozenPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_presentation, CurveChart.Presentation.φ_smul, ← (α.val.ρ).self_inv_apply (γ α) (e α),
    Datum.pullback_perturbation_trans_fibreIso,
    ContinuousLinearEquiv.coe_coe, Representation.toContinuousLinearEquiv_symm_apply,
    Representation.externalPi_apply, Pi.inv_apply, smul_p]
  -- The two sides differ only by the curve of `γ • x`, which is that of `x` (`smul_curve`) and
  -- cannot be rewritten, since the point `z` and the map `u` depend on it.
  rfl

/-- **The frozen term of `x` through that of `γ • x`.** For a family `γ` of elements of the
groups of the data of `A` and a thickened map `x`, the frozen perturbation term of `x` is that of
`γ • x` read through the action of `γ` on the obstruction spaces, which sends `x.e` to `(γ • x).e`
(`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). -/
theorem frozenPerturbation_eq_smul_comp (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    x.frozenPerturbation =
      (γ • x).frozenPerturbation.comp
        ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ :
          _ →L[ℝ] _) := by
  rw [smul_frozenPerturbation, Perturbation.comp_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
    Perturbation.comp_id]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
