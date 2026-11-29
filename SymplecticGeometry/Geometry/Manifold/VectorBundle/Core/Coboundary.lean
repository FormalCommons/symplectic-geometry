/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import SymplecticGeometry.Topology.VectorBundle.Core.Coboundary
import SymplecticGeometry.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Smoothness of vector bundle cores glued along a coboundary

The core `SymplecticGeometry.Bundle.coboundaryCore V indexAt ρ h`, glued from charts over the
sets `V a` along the coordinate changes `x ↦ ρ (h b x * (h a x)⁻¹)`, is a `C^n` vector bundle
core as soon as `x ↦ ρ (h a x)` is `C^n` on `V a ∩ V b` for all distinct `a` and `b`
(`SymplecticGeometry.Bundle.isContMDiff_coboundaryCore`). The factor `ρ (h a x)⁻¹` is
`Ring.inverse (ρ (h a x))` (`map_inv_eq_ringInverse`), which is `C^n` because `Ring.inverse` is
analytic at the units of the complete normed algebra `F →L[𝕜] F` (`ContDiffAt.inverse`).
-/

public section

open Set
open scoped Manifold

namespace SymplecticGeometry

namespace Bundle

variable {𝕜 B F G ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [CompleteSpace F] [Group G] {EB : Type*} [NormedAddCommGroup EB]
  [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] {n : WithTop ℕ∞}

/-- If `x ↦ ρ (h a x)` is `C^n` on `V a ∩ V b` for all distinct `a` and `b`, then the coordinate
change `x ↦ ρ (coboundaryCocycle h a b x)` is `C^n` on `V a ∩ V b` for all `a` and `b`. -/
theorem contMDiffOn_coboundaryCocycle {V : ι → Set B} (ρ : G →* (F →L[𝕜] F)) {h : ι → B → G}
    (hh : ∀ a b, a ≠ b → ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (h a x)) (V a ∩ V b))
    (a b : ι) :
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (coboundaryCocycle h a b x)) (V a ∩ V b) := by
  obtain rfl | hab := eq_or_ne a b
  · simpa using contMDiffOn_const
  have hinv : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (h a x)⁻¹) (V a ∩ V b) := by
    simp only [map_inv_eq_ringInverse]
    refine fun x hx ↦ ContMDiffAt.comp_contMDiffWithinAt (g := Ring.inverse) x ?_ (hh a b hab x hx)
    exact (contDiffAt_id.inverse ((Group.isUnit (h a x)).map ρ)).contMDiffAt
  simp only [coboundaryCocycle_def, map_mul, ContinuousLinearMap.mul_def]
  exact ((hh b a hab.symm).mono (inter_comm _ _).subset).clm_comp hinv

/-- **Smoothness of the bundle glued along a coboundary.** If `x ↦ ρ (h a x)` is `C^n` on
`V a ∩ V b` for all distinct `a` and `b`, then the core `coboundaryCore V indexAt ρ h` is
`C^n`. -/
theorem isContMDiff_coboundaryCore {V : ι → Set B} (hV : ∀ a, IsOpen (V a)) {indexAt : B → ι}
    (mem_indexAt : ∀ x, x ∈ V (indexAt x)) (ρ : G →* (F →L[𝕜] F)) {h : ι → B → G}
    (hh : ∀ a b, a ≠ b → ContinuousOn (fun x ↦ ρ (h a x)) (V a ∩ V b))
    (hh' : ∀ a b, a ≠ b → ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun x ↦ ρ (h a x)) (V a ∩ V b)) :
    (coboundaryCore V hV indexAt mem_indexAt ρ h hh).IsContMDiff IB n where
  contMDiffOn_coordChange a b := by
    rw [baseSet_coboundaryCore, baseSet_coboundaryCore]
    exact (contMDiffOn_coboundaryCocycle ρ hh' a b).congr fun x _ ↦ coordChange_coboundaryCore ..

end Bundle

end SymplecticGeometry

end
