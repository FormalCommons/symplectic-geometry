/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Mark
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.Analysis.Normed.Module.Sphere

/-!
# Continuity of the regluing with an extra point on the thick domain, uniformly in the point

Let `C` be a stable tree of spheres, `y` homogeneous coordinates of its actual special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and `Z e` invertible matrices of Möbius
coordinates at the branches. This file shows that one neighbourhood of `((0, 0), x₀)`,
`x₀ j = y (inr (inr j))`, serves for the continuity of the regluing with an extra point
`TreeCurve.reglueMove` at every nonzero point of every component: for `((σ, τ), x)` in it, the
map `(((σ', τ'), x'), w') ↦ C.reglueMove hC y Z σ' τ' x' v w'` is continuous within the set where
`w'` lies in the thick domain `TreeCurve.reglueThickDomain` of `(σ', τ')` on `v`, at every point
`(((σ, τ), x), w)` with `w ≠ 0` (`TreeCurve.eventually_forall_continuousWithinAt_reglueMove`).

Near a single point `(((0, 0), x₀), w₀)`, `w₀ ≠ 0`, the continuity is known in each of the three
cases of `TreeCurve.exists_flagPoint_or_exists_mark_or_notMem_specialPoints`: at the flag point
of a branch on `v` (`TreeCurve.eventually_continuousWithinAt_reglueMove_of_flagPoint`, which holds
within the thick domain), at a mark of `v` (`TreeCurve.eventually_continuousAt_reglueMove_of_mark`)
and off the special points of `v` (`TreeCurve.eventually_continuousAt_reglueMove`); this is
`TreeCurve.eventually_continuousWithinAt_reglueMove_of_ne_zero`. Rescaling `w` by a nonzero number
changes neither the regluing (`TreeCurve.reglueMove_smul`) nor the thick domain
(`TreeCurve.smul_mem_reglueThickDomain`), so the continuity at `(p, c • w)` gives the continuity
at `(p, w)`, and by compactness of the unit sphere
(`eventually_forall_ne_zero_of_forall_eventually`) one neighbourhood of `((0, 0), x₀)` serves for
every `w ≠ 0`, over the finitely many components. The argument follows that of
`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus` (`Smooth/Reglue/NodeLocus.lean`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousWithinAt_reglueMove_of_ne_zero`:
  near any point `(((0, 0), x₀), w₀)` with `w₀ ≠ 0`, the regluing with an extra point is
  continuous within the thick domain.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_forall_continuousWithinAt_reglueMove`: near
  `((0, 0), x₀)`, the regluing with an extra point is continuous within the thick domain at every
  nonzero point of every component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M)) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The regluing with an extra point is continuous on the thick domain near any nonzero
point.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`), and let `w₀ ≠ 0`. Then
`C.reglueMove hC y Z σ τ x v w` is continuous in `(((σ, τ), x), w)` within the set of the
parameters with `w` in the thick domain of `(σ, τ)` on `v`, at every point near
`(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`. -/
theorem eventually_continuousWithinAt_reglueMove_of_ne_zero (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (v : C.V) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousWithinAt (fun q : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z q.1.1.1 q.1.1.2 q.1.2 v q.2)
        {q | q.2 ∈ C.reglueThickDomain Z q.1.1.1 q.1.1.2 v} p := by
  -- The point `w₀` is at the flag point of a branch on `v`, at a mark of `v`, or off the special
  -- points of `v`.
  obtain ⟨f, s, hv, hd⟩ | ⟨l, hl, hwl⟩ | ⟨hz₀, hsp⟩ :=
    C.exists_flagPoint_or_exists_mark_or_notMem_specialPoints hC y hy hyC v hw₀
  · exact C.eventually_continuousWithinAt_reglueMove_of_flagPoint y hy hZ hC hv hdet hw₀ hd
  · filter_upwards [C.eventually_continuousAt_reglueMove_of_mark y hy hZ hl hw₀ hwl hC hdet]
      with p hp using hp.continuousWithinAt
  · filter_upwards [C.eventually_continuousAt_reglueMove y hy hZ hz₀ hsp hC hdet]
      with p hp using hp.continuousWithinAt

include hy hZ in
/-- **The regluing with an extra point is continuous on the thick domain, uniformly in the
point.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0`, the map
`(((σ', τ'), x'), w') ↦ C.reglueMove hC y Z σ' τ' x' v w'` is continuous within the set of the
parameters with `w'` in the thick domain of `(σ', τ')` on `v`, at `(((σ, τ), x), w)`. -/
theorem eventually_forall_continuousWithinAt_reglueMove (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
        ContinuousWithinAt (fun q : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
            (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
          C.reglueMove hC y Z q.1.1.1 q.1.1.2 q.1.2 v q.2)
          {q | q.2 ∈ C.reglueThickDomain Z q.1.1.1 q.1.1.2 v} (p, w) := by
  -- There are finitely many components, and the regluing and the thick domain depend on `w` only
  -- up to a nonzero scalar.
  refine eventually_all.2 fun v ↦ eventually_forall_ne_zero_of_forall_eventually
    (fun p w c hc h ↦ ?_) fun w₀ hw₀ ↦
      C.eventually_continuousWithinAt_reglueMove_of_ne_zero y hy hZ hC hdet hyC v hw₀
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [← Complex.coe_smul] at h
  -- Rescaling the point by `c` keeps the thick domain and the value of the regluing.
  have hφ : Continuous fun q : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ (q.1, (c : ℂ) • q.2) := by
    fun_prop
  refine (ContinuousWithinAt.comp (x := (p, w))
    (s := {q | q.2 ∈ C.reglueThickDomain Z q.1.1.1 q.1.1.2 v}) h hφ.continuousWithinAt
    fun _ hq ↦ C.smul_mem_reglueThickDomain _ hq).congr
    (fun q _ ↦ ?_) ?_ <;>
  exact (C.reglueMove_smul hC y Z _ _ _ v _ hc').symm

end TreeCurve

end SymplecticGeometry.StableCurve

end
