/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Zero
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation

/-!
# The glued trajectory domain at zero parameters

Let `D` be a trajectory domain. At the zero parameters, `a j = 0` at every break and `t f = 0` at
every node, the gluing parameters `D.glueParam 0 0` all vanish
(`TrajectoryDomain.glueParam_zero`), so the smoothing of `D.toTreeCurve` smooths no node: each
class is a single component, read in its own coordinate
(`TrajectoryDomain.smoothingMoebius_glueParam_zero`). The shifts vanish
(`TrajectoryDomain.glueShift_zero`), since with `a = 0` every `log (a l)` is `0` in Mathlib's
convention `Real.log 0 = 0`, and the change of coordinate of each class is the
identity (`TrajectoryDomain.glueCoord_zero`). So every special point of the glued domain sits at
the position, in `D`, of the special point that it names (`TrajectoryDomain.gluePoint_zero`).

The change of coordinate that `TrajectoryDomain.glue` makes on the classes thus moves no special
point of `D`: moving the special points of `D` to these positions gives `D` back
(`TreeCurve.moveSpecialPoints_self`). The isomorphism `TrajectoryDomain.glueZeroIso` of trees of
spheres from the glued domain at zero parameters to `D` sends the class of each component to
that component, by the identity of the sphere, and each node to itself; it is the isomorphism
`TreeCurve.smoothingMoveSpecialPointsIsoOfEqZero` of `Smoothing/Zero.lean`, the version of
`TreeCurve.smoothingZeroIso` for the special points moved back to their positions in `D`. The
results of `Trajectory/Iso.lean` apply to it: for instance, the glued domain at zero parameters
has as many cylinders as `D` (`TrajectoryDomain.length_glue_zero`).
The isomorphism `TrajectoryDomain.glueIsoOfEqZero` carries it along equalities `D' = D`, `a = 0`
and `t = 0`, for a domain and parameters that are only equal to these.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueZeroIso`: the isomorphism from the glued domain
  at zero parameters to `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIsoOfEqZero`: the same, along equalities of the
  domain and of the parameters.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.snd_glueZeroIso`: the isomorphism is the identity on
  each sphere.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueZeroIso_mk` and
  `SymplecticGeometry.Floer.TrajectoryDomain.branchEquiv_glueZeroIso`: it sends the class of each
  component to that component, and each node to itself.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueRunStart_eq_glueRunEnd_zero`: at zero
  parameters, every class has at most one cylinder; `glueRunStart_eq_glueRunEnd_of_eq_zero`,
  `glueShift_of_eq_zero` and `eq_of_mem_glueRun_of_eq_zero` state this, and the vanishing of the
  shifts, for parameters given as equal to `0`.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueCoord_zero`: at zero parameters, the change of
  coordinate of every class is the identity.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluePoint_zero`: at zero parameters, the special
  points of the glued domain sit at the positions of the special points of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.length_glue_zero`: the glued domain at zero
  parameters has as many cylinders as `D`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open SymplecticGeometry.StableCurve

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain}

/-- At zero parameters, the Möbius transformation of each component onto its class is the
identity. -/
theorem smoothingMoebius_glueParam_zero (u : D.V) :
    D.smoothingMoebius D.centeredCoord (D.glueParam 0 0) u = 1 := by
  rw [glueParam_zero]
  exact TreeCurve.smoothingMoebius_zero _ u

/-- **At zero parameters the shifts vanish**: every `log (a l)` is `Real.log 0 = 0`. -/
@[simp]
theorem glueShift_zero (c : D.data.ContractClass {f | D.glueParam 0 0 f ≠ 0})
    (i : Fin (D.length + 1)) : D.glueShift 0 0 c i = 0 := by
  simp [glueShift_def]

/-- At zero parameters, a class has at most one cylinder: the classes are those of the curve
smoothed at no node. -/
theorem glueRunStart_eq_glueRunEnd_zero (c : D.data.ContractClass {f | D.glueParam 0 0 f ≠ 0}) :
    D.glueRunStart 0 0 c = D.glueRunEnd 0 0 c := by
  by_cases hc : (D.glueRun 0 0 c).Nonempty
  · have hS : {f | D.glueParam 0 0 f ≠ 0} = ∅ := by simp
    have hinj : Function.Injective (D.data.contractClass {f | D.glueParam 0 0 f ≠ 0}) :=
      hS ▸ D.data.contractClass_empty_injective
    exact D.cylinders_injective (hinj ((mem_glueRun_iff.1 (glueRunStart_mem hc)).trans
      (mem_glueRun_iff.1 (glueRunEnd_mem hc)).symm))
  · have he := Finset.not_nonempty_iff_eq_empty.1 hc
    rw [glueRunStart_of_glueRun_eq_empty he, glueRunEnd_of_glueRun_eq_empty he]

/-- **At zero parameters the shifts vanish**, for parameters given as equal to `0`. -/
theorem glueShift_of_eq_zero {a : Fin D.length → ℝ} {t : D.Flag → ℂ} (ha : a = 0) (ht : t = 0)
    (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) (i : Fin (D.length + 1)) :
    D.glueShift a t c i = 0 := by
  subst ha ht
  exact glueShift_zero c i

/-- At zero parameters a class has at most one cylinder, for parameters given as equal to
`0`. -/
theorem glueRunStart_eq_glueRunEnd_of_eq_zero {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
    (ha : a = 0) (ht : t = 0) (c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}) :
    D.glueRunStart a t c = D.glueRunEnd a t c := by
  subst ha ht
  exact glueRunStart_eq_glueRunEnd_zero c

/-- **At zero parameters two cylinders of one class are equal**, for parameters given as equal
to `0`. -/
theorem eq_of_mem_glueRun_of_eq_zero {a : Fin D.length → ℝ} {t : D.Flag → ℂ} (ha : a = 0)
    (ht : t = 0) {c : D.data.ContractClass {f | D.glueParam a t f ≠ 0}}
    {i j : Fin (D.length + 1)} (hi : i ∈ D.glueRun a t c) (hj : j ∈ D.glueRun a t c) : i = j := by
  have h := glueRunStart_eq_glueRunEnd_of_eq_zero ha ht c
  exact le_antisymm ((le_glueRunEnd hi).trans (h ▸ glueRunStart_le hj))
    ((le_glueRunEnd hj).trans (h ▸ glueRunStart_le hi))

/-- **At zero parameters the change of coordinate of every class is the identity.** -/
@[simp]
theorem glueCoord_zero (c : D.data.ContractClass {f | D.glueParam 0 0 f ≠ 0}) :
    D.glueCoord 0 0 c = 1 := by
  by_cases hc : (D.glueRun 0 0 c).Nonempty
  · simp [glueCoord_of_nonempty hc, Units.ext_iff, Diffeomorph.coe_dilation, Matrix.one_fin_two]
  · exact glueCoord_of_glueRun_eq_empty (Finset.not_nonempty_iff_eq_empty.1 hc)

section Zero

variable (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam 0 0) r)

/-- **At zero parameters the special points stay.** Each special point of the glued domain at
zero parameters sits at the position, in `D`, of the special point of `D` that it names. -/
theorem gluePoint_zero
    (p : (D.toTreeCurve.smoothing (D.glueParam 0 0) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool ⊕ Fin 2) :
    gluePoint h p = (D.marking.specialPoint (D.toTreeCurve.smoothingSpecialPointIndex
      (D.glueParam 0 0) h D.eq_of_det_specialVector_eq_zero p)).2 := by
  rw [gluePoint_def, glueCoord_zero, one_smul,
    D.smoothingPoint_specialVector D.det_centeredCoord_ne_zero, smoothingMoebius_glueParam_zero,
    one_smul]

/-- **The glued trajectory domain at zero parameters is `D`.** At the zero parameters, `a = 0` at
the breaks and `t = 0` at the nodes, the isomorphism of trees of spheres from the glued domain to
`D` that sends the class of each component to that component, by the identity of the sphere, and
each node to itself. -/
def glueZeroIso : (D.glue 0 0 h le_rfl).toTreeCurve.Iso D.toTreeCurve :=
  TreeCurve.smoothingMoveSpecialPointsIsoOfEqZero D.eq_of_det_specialVector_eq_zero
    D.glueParam_zero h (eq_of_gluePoint_eq h) (gluePoint_zero h)

/-- The isomorphism `TrajectoryDomain.glueZeroIso` is the identity on each sphere: it keeps the
point `z` of every component. -/
@[simp]
theorem snd_glueZeroIso (p : Σ _ : (D.glue 0 0 h le_rfl).V, OnePoint ℂ) :
    (glueZeroIso h p).2 = p.2 :=
  TreeCurve.snd_smoothingMoveSpecialPointsIsoOfEqZero _ _ _ _ _ p

/-- The isomorphism `TrajectoryDomain.glueZeroIso` sends the point `z` of the class of a
component `u` of `D` to the point `z` of `u`. -/
@[simp]
theorem glueZeroIso_mk (u : D.V) (z : OnePoint ℂ) :
    glueZeroIso h ⟨glueComponentEquiv h le_rfl (D.data.contractClass _ u), z⟩ =
      (⟨u, z⟩ : Σ _ : D.V, OnePoint ℂ) := by
  rw [glueComponentEquiv_def]
  exact TreeCurve.smoothingMoveSpecialPointsIsoOfEqZero_mk _ _ _ _ _ u z

/-- The isomorphism `TrajectoryDomain.glueZeroIso` sends each branch of a node of the glued
domain to the same branch of the node of `D` that it names. -/
@[simp]
theorem branchEquiv_glueZeroIso (fb : (D.glue 0 0 h le_rfl).Flag × Bool) :
    (glueZeroIso h).toIso.branchEquiv fb = ((glueNodeEquiv h le_rfl fb.1 : D.Flag), fb.2) := by
  rw [glueNodeEquiv_def]
  exact TreeCurve.branchEquiv_smoothingMoveSpecialPointsIsoOfEqZero _ _ _ _ _ fb

/-- The glued trajectory domain at zero parameters has as many cylinders as `D`. -/
theorem length_glue_zero : (D.glue 0 0 h le_rfl).length = D.length :=
  length_eq_of_iso (glueZeroIso h)

end Zero

/-! ### A domain equal to `D`, glued at parameters equal to zero -/

section OfEq

variable {D' : TrajectoryDomain} (hD : D' = D) {a : Fin D'.length → ℝ} {t : D'.Flag → ℂ}
  (ha : a = 0) (ht : t = 0)
  (h' : ∃ r, D'.NeckDiscs D'.centeredCoord D'.specialVector (D'.glueParam a t) r) (ha₀ : 0 ≤ a)

include hD ha ht in
/-- **A domain equal to `D`, glued at parameters equal to zero, is `D`.** The isomorphism
`TrajectoryDomain.glueZeroIso`, carried along the equalities `D' = D`, `a = 0` and `t = 0`. -/
def glueIsoOfEqZero : (D'.glue a t h' ha₀).toTreeCurve.Iso D.toTreeCurve := by
  subst hD ha ht
  exact glueZeroIso h'

/-- Along trivial equalities, `TrajectoryDomain.glueIsoOfEqZero` is
`TrajectoryDomain.glueZeroIso`. -/
@[simp]
theorem glueIsoOfEqZero_rfl
    (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam 0 0) r) :
    glueIsoOfEqZero rfl rfl rfl h le_rfl = glueZeroIso h :=
  (rfl)

/-- The isomorphism `TrajectoryDomain.glueIsoOfEqZero` is the identity on each sphere. -/
@[simp]
theorem snd_glueIsoOfEqZero (p : Σ _ : (D'.glue a t h' ha₀).V, OnePoint ℂ) :
    (glueIsoOfEqZero hD ha ht h' ha₀ p).2 = p.2 := by
  subst hD ha ht
  exact snd_glueZeroIso h' p

/-- The isomorphism `TrajectoryDomain.glueIsoOfEqZero` sends the point `z` of the class of a
component `u` of `D'` to the point `z` of the component of `D` that `u` is along `D' = D`. -/
theorem glueIsoOfEqZero_mk (u : D'.V) (z : OnePoint ℂ) :
    glueIsoOfEqZero hD ha ht h' ha₀ ⟨glueComponentEquiv h' ha₀ (D'.data.contractClass _ u), z⟩ =
      (⟨cast (congrArg (fun D : TrajectoryDomain ↦ D.V) hD) u, z⟩ : Σ _ : D.V, OnePoint ℂ) := by
  subst hD ha ht
  exact glueZeroIso_mk h' u z

/-- The isomorphism `TrajectoryDomain.glueIsoOfEqZero` sends each branch of a node of the glued
domain to the same branch of the node of `D'` that it names, read in `D` along `D' = D`. -/
theorem branchEquiv_glueIsoOfEqZero (fb : (D'.glue a t h' ha₀).Flag × Bool) :
    (glueIsoOfEqZero hD ha ht h' ha₀).toIso.branchEquiv fb =
      cast (congrArg (fun D : TrajectoryDomain ↦ D.Flag × Bool) hD)
        ((glueNodeEquiv h' ha₀ fb.1 : D'.Flag), fb.2) := by
  subst hD ha ht
  exact branchEquiv_glueZeroIso h' fb

end OfEq

end TrajectoryDomain

end SymplecticGeometry.Floer

end
