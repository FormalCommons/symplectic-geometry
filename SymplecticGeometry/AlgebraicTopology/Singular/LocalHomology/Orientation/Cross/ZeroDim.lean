/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.OrientationModule

/-!
# The cross product with the orientation line of a point

Let `F` be a real normed space of dimension zero, and `y` a point of a space `Y`. The cross
product with the orientation line of `F` at `y` (`SymplecticGeometry.orientationLineCross`),
applied to the generator `1 ⊗ g` of `k ⊗ o_F` tensored with a class `β`, is the push-forward of
`β` along `y' ↦ (0, y')`, without a sign
(`eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul`).
The generator `1 ⊗ g` corresponds to the class of the origin in `H₀(F, F ∖ 0; k)`
(`TauCeti.eqToHom_baseChangeOrientationModuleLocalHomologyEquiv_tmul_orientationModuleBasis`),
and the cross product with the class of a point on the left is such a push-forward
(`eqToHom_localHomologyLinearCross_tmul_of_eqToHom_eq_localHomologyPointClass`). Both names
without a prefix are in the namespace `SymplecticGeometry`.

The degree `finrank ℝ F` is zero only propositionally, so the statement carries classes from
degree `finrank ℝ F + a` to degree `a` by `eqToHom`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations)
  and Section 3.B (the relative cross product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {Y : Type w} [TopologicalSpace Y]

/-- **The cross product with the orientation line of a point.** For `F` of dimension zero, the
cross product with the orientation line of `F` at a point `y` of `Y` sends `u ⊗ β`, where
`u = 1 ⊗ g` is the element of `k ⊗ o_F` with coordinate `1`
(`TauCeti.baseChangeOrientationModuleEquivSelf`), to a class that, carried from degree
`finrank ℝ F + a` to degree `a`, is the image of `β` under the inclusion `Y → F × Y`,
`y' ↦ (0, y')`. There is no sign. -/
theorem eqToHom_orientationLineCross_baseChangeOrientationModuleEquivSelf_symm_one_tmul
    (hF : finrank ℝ F = 0) (y : Y) (a : ℕ)
    (β : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) a) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({((0 : F), y)} : Set (F × Y))) (by rw [hF, zero_add]))).hom
      (orientationLineCross k F y a ((baseChangeOrientationModuleEquivSelf F k).symm 1 ⊗ₜ β)) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.const Y (0 : F)).prodMk
          (ContinuousMap.id Y)) (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) a β := by
  rw [baseChangeOrientationModuleEquivSelf_symm_apply, orientationLineCross_tmul]
  -- The coefficients `𝟙_ (ModuleCat k)` of the class of the origin are `ModuleCat.of k k` by
  -- definition, so the term closes the goal where a rewrite would not match.
  exact eqToHom_localHomologyLinearCross_tmul_of_eqToHom_eq_localHomologyPointClass k (0 : F) y hF
    (by rw [hF, zero_add]) _
    (eqToHom_baseChangeOrientationModuleLocalHomologyEquiv_tmul_orientationModuleBasis k hF) β

end SymplecticGeometry
