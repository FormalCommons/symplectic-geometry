/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# The singular chains of the unit sphere bundle

For a real vector bundle `E` with a continuous fibre norm, Tau Ceti's inclusion
`TauCeti.sphereBundleInclusion F E` of the unit sphere bundle $S(E)$ into the complement $E_0$ of
the zero section induces a quasi-isomorphism of absolute singular chains, with coefficients in any
module (`TauCeti.quasiIso_chainComplexMap_sphereBundleInclusion`). The inclusion is the forward
map of Tau Ceti's homotopy equivalence `TauCeti.gaugeSphereBundleHomotopyEquiv` for the fibre norm
(`TauCeti.isFiberGauge_norm`), so this follows from Tau Ceti's
`ContinuousMap.IsWeakHomotopyEquivalence.quasiIso_chainComplexMap`. It is the form on chains of
Tau Ceti's `TauCeti.isIso_singularCohomologyMap_sphereBundleInclusion`, whose proof it follows.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the disc and sphere bundles of a vector bundle).
-/

public section

universe w

open Bundle CategoryTheory

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖)

include hnorm in
/-- **The inclusion `S(E) → E₀` of the unit sphere bundle into the complement of the zero section
induces a quasi-isomorphism of singular chains**, with coefficients in any module `R`, for a
vector bundle with a continuous fibre norm. -/
theorem quasiIso_chainComplexMap_sphereBundleInclusion {A : Type*} [Ring A]
    (R : ModuleCat.{w} A) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (sphereBundleInclusion F E)) R) := by
  have he : sphereBundleInclusion F E =
      TopCat.ofHom (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)).toFun :=
    TopCat.ext fun v ↦ Subtype.ext <| (coe_sphereBundleInclusion_apply F E v).trans
      (coe_gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm) v).symm
  rw [he]
  exact (gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)).isWeakHomotopyEquivalence
    |>.quasiIso_chainComplexMap R

end TauCeti

end
