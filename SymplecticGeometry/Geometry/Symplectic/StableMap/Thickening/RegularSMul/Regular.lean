/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Action
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.Frozen
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularSMul.MarkTerm

/-!
# Regularity for the perturbation term of the regular locus under the action of the groups
A family `γ : (α : A) → α.val.Γ` of elements of the groups of the data acts on thickened maps:
`γ • x` has the curve, map, parameter and markings of `x`, its vectors are `α.val.ρ (γ α) (x.e α)`,
and its isomorphisms `φ α` are those of `x` followed by
`α.val.chart.fibreIso (γ α) (x.presentation α).b`. A family `w` of unfoldings at the points
`(x.presentation α).b` is carried to the family `fun α ↦ (w α).smul (γ α)` at the points
`((γ • x).presentation α).b`. This file shows that `(x.u, x.e)` is a regular point of the
perturbation term of the regular locus of `x` for `w` exactly when `(x.u, (γ • x).e)` is one of that
of `γ • x` for the moved unfoldings. This is a step towards the invariance of the regular locus of
the thickened spaces under the action of the groups of the data ([Pardon2016], Definitions 9.2.4 and
9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.smul_regPerturbation`: the perturbation term of
  `γ • x` for the moved unfoldings is that of `x` composed with the inverse of the continuous
  linear equivalence `(Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ`,
  the action of `γ` on the obstruction spaces. It is the sum of the corresponding statements for
  the frozen term (`ThickenedMap.smul_frozenPerturbation`) and the mark term
  (`ThickenedMap.smul_markPerturbation`); and
  `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation_eq_smul_comp` is the converse form,
  with the equivalence itself.
* `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_smul_regPerturbation_iff`: the
  equivalence of the two regularity conditions. Each direction is
  `SymplecticGeometry.StableMap.IsRegularAt.of_comp`, applied to one of the two previous results:
  the equivalence sends `x.e` to `(γ • x).e`
  (`SymplecticGeometry.StableMap.ThickenedMap.externalPi_toContinuousLinearEquiv_e`), and its
  inverse sends it back.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} [FiniteDimensional ℝ F] [T2Space M]

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}
  (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)
      (w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b)

/-- **The perturbation term of the regular locus under the action of the groups of the data.** For a
family `γ` of elements of the groups of the data and a family `w` of unfoldings at the points
`(x.presentation α).b`, the perturbation term of the regular locus of `γ • x` for the unfoldings
`(w α).smul (γ α)` is that of `x` for `w` read through the inverse of the action of `γ` on the
obstruction spaces, that is, through `α.val.ρ (γ α)⁻¹` on the factor of each datum `α`. -/
theorem smul_regPerturbation :
    (γ • x).regPerturbation (fun α ↦ (w α).smul (γ α)) = (x.regPerturbation w).comp
      (((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).symm :
        _ →L[ℝ] _) := by
  rw [regPerturbation_def, regPerturbation_def, smul_frozenPerturbation, smul_markPerturbation,
    Perturbation.add_comp]

/-- **The perturbation term of the regular locus of `x` through that of `γ • x`.** For a family `γ`
of elements of the groups of the data and a family `w` of unfoldings at the points
`(x.presentation α).b`, the perturbation term of the regular locus of `x` for `w` is that of `γ • x`
for the unfoldings `(w α).smul (γ α)` read through the action of `γ` on the obstruction spaces,
which sends `x.e` to `(γ • x).e` (`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). -/
theorem regPerturbation_eq_smul_comp :
    x.regPerturbation w = ((γ • x).regPerturbation fun α ↦ (w α).smul (γ α)).comp
      ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ : _ →L[ℝ] _) := by
  rw [smul_regPerturbation, Perturbation.comp_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
    Perturbation.comp_id]

/-- **Regularity for the perturbation term of the regular locus under the action of the groups of
the data.** For a family `γ` of elements of the groups of the data, a family `w` of unfoldings at
the points `(x.presentation α).b` and any flag data `d`, the map and the vectors of `γ • x` are a
regular point (`StableMap.IsRegularAt`) of the perturbation term of the regular locus of `γ • x` for
the unfoldings `(w α).smul (γ α)` exactly when the map and the vectors of `x` are one of that of `x`
for `w`. -/
theorem isRegularAt_smul_regPerturbation_iff {Flag : Type*} (d : FlagPairData _ Flag x.curve.X) :
    IsRegularAt d ((γ • x).regPerturbation fun α ↦ (w α).smul (γ α)) x.u (γ • x).e ↔
      IsRegularAt d (x.regPerturbation w) x.u x.e := by
  constructor
  · intro h
    rw [smul_regPerturbation] at h
    convert h.of_comp using 1
    funext α
    simp
  · intro h
    rw [regPerturbation_eq_smul_comp γ] at h
    convert h.of_comp using 1
    funext α
    simp

end ThickenedMap

end StableMap

end SymplecticGeometry

end
