/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Param
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.MoveSpecialPoints

/-!
# The gluing parameters of a trajectory domain with moved special points

Moving the special points of a trajectory domain `D` keeps its cylinders, its breaks and its
nodes (`Trajectory/MoveSpecialPoints.lean`). So the gluing parameters
`TrajectoryDomain.glueParam` of the moved domain, at the break parameters of `D` re-indexed along
`TrajectoryDomain.length_moveSpecialPoints` and at node parameters of `D` read along the
equivalence of flags `TrajectoryDomain.moveSpecialPointsFlagEquiv`, are those of `D`. This is the
transport lemma `TrajectoryDomain.glueParam_comp` for that equivalence.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_moveSpecialPoints`: the gluing parameters
  of the moved domain are those of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueParam_stratumDeform`: the same for the
  deformation along the stratum.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public section

open Set
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain}

section Move

variable {x : D.Flag × Bool ⊕ Fin 2 → OnePoint ℂ}
  (hx : ∀ p q, (D.marking.specialPoint p).1 = (D.marking.specialPoint q).1 → x p = x q → p = q)
  (hfix : ∀ p, (D.marking.specialPoint p).1 ∈ range D.cylinders →
    (D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (D.marking.specialPoint p).2 = ∞ →
    x p = (D.marking.specialPoint p).2)

/-- **The gluing parameters of the moved trajectory domain are those of `D`.** At the break
parameters `a` of `D`, re-indexed by the cast along `length_moveSpecialPoints`, and the node
parameters `t` of `D`, read along the equivalence of flags `moveSpecialPointsFlagEquiv`, the
gluing parameters of `D.moveSpecialPoints x hx hfix` are those of `D` at `a` and `t`, read along
that equivalence. -/
theorem glueParam_moveSpecialPoints (a : Fin D.length → ℝ) (t : D.Flag → ℂ) :
    (D.moveSpecialPoints x hx hfix).glueParam (a ∘ Fin.cast (length_moveSpecialPoints hx hfix))
        (t ∘ moveSpecialPointsFlagEquiv hx hfix) =
      D.glueParam a t ∘ moveSpecialPointsFlagEquiv hx hfix :=
  D.glueParam_comp _ _ (fun j ↦ (moveSpecialPointsFlagEquiv_breakNode hx hfix j).symm)
    (fun _ hf h ↦ hf ((moveSpecialPointsFlagEquiv_mem_range_breakNode_iff hx hfix).1 h)) a t

end Move

section Stratum

variable {s : D.Flag × Bool ⊕ Fin 2 → ℂ} (hs : s ∈ D.stratumParams)
  (hs₀ : ∀ p, (D.marking.specialPoint p).1 ∈ range D.cylinders →
    (D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (D.marking.specialPoint p).2 = ∞ →
    s p = 0)

/-- **The gluing parameters of the deformation along the stratum are those of `D`.** At the
break parameters `a` of `D`, re-indexed by the cast along `length_stratumDeform`, and the node
parameters `t` of `D`, read along the equivalence of flags `stratumDeformFlagEquiv`, the gluing
parameters of `D.stratumDeform s hs hs₀` are those of `D` at `a` and `t`, read along that
equivalence. -/
theorem glueParam_stratumDeform (a : Fin D.length → ℝ) (t : D.Flag → ℂ) :
    (D.stratumDeform s hs hs₀).glueParam (a ∘ Fin.cast (length_stratumDeform hs hs₀))
        (t ∘ stratumDeformFlagEquiv hs hs₀) =
      D.glueParam a t ∘ stratumDeformFlagEquiv hs hs₀ := by
  rw [stratumDeformFlagEquiv_def]
  exact glueParam_moveSpecialPoints _ _ a t

end Stratum

end TrajectoryDomain

end SymplecticGeometry.Floer

end
