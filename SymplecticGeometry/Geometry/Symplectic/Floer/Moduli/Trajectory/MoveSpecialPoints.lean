/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic

/-!
# A trajectory domain with its special points moved

For a trajectory domain `D`, moving its special points within their components gives the tree of
spheres `SymplecticGeometry.StableCurve.TreeCurve.moveSpecialPoints D.toTreeCurve x hx`, with the
same components, nodes and incidences. It is again a trajectory domain as soon as, on every
cylinder of `D`, the special points at `0` and at `∞` stay where they are: these are the mark
`x⁻` or the node to the previous cylinder, and the mark `x⁺` or the node to the next cylinder.
The other special points, the nodes toward the trees of spheres attached to the cylinders and
the special points of those trees, move freely.

The moved domain has the dual tree of `D`, so it has the same cylinders, and every component is
attached to the same cylinder as in `D`; its point of attachment is the new position of the flag
point at which the branch toward the component leaves that cylinder.

The deformation `SymplecticGeometry.StableCurve.TreeCurve.stratumDeform` of `D` along its
stratum is the case of the positions `stratumPoint D s`. A parameter `s` that vanishes at the
special points at `0` and `∞` of the cylinders leaves those in place
(`SymplecticGeometry.StableCurve.TreeCurve.stratumPoint_of_eq_zero`), so it gives a trajectory
domain `SymplecticGeometry.Floer.TrajectoryDomain.stratumDeform D s hs hs₀`. These positions of
the nodes and of the points of attachment are among the parameters of the glued domains of
Pardon's Appendix C.

The slice `SymplecticGeometry.Floer.TrajectoryDomain.stratumSlice D` of the parameters along the
stratum keeps some special points in place
(`SymplecticGeometry.Floer.TrajectoryDomain.sliceIndices`): on a cylinder, only those at `0` and
`∞`, so that the other special points of a cylinder move freely on it; on a sphere component
with `k` special points, a choice of `min 3 k` of them that contains its special point at `∞`, if
it has one, so that no parameter of the slice moves a special point away from `∞`
(`SymplecticGeometry.Floer.TrajectoryDomain.stratumPoint_of_mem_stratumSlice_of_eq_infty`). A
Möbius transformation of a sphere that keeps three distinct points is the identity, so on a sphere
component with at least three special points the slice leaves no reparametrization; on one with
fewer, and on the cylinders, whose translations stay, it does not remove every symmetry. Its
parameters can be given to `stratumDeform`
(`SymplecticGeometry.Floer.TrajectoryDomain.eq_zero_of_mem_stratumSlice`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.moveSpecialPoints`: the trajectory domain with its
  special points moved to given positions that keep the points `0` and `∞` of the cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.stratumDeform`: the deformation of a trajectory
  domain along its stratum, for parameters that vanish at the points `0` and `∞` of the
  cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.sliceIndices`: the special points that the slice
  keeps in place on a component.
* `SymplecticGeometry.Floer.TrajectoryDomain.stratumSlice`: the slice of the parameters along the
  stratum.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.length_moveSpecialPoints` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinders_moveSpecialPoints`: the moved domain has
  the cylinders of `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.breakNode_moveSpecialPoints` and
  `SymplecticGeometry.Floer.TrajectoryDomain.breakNode_stratumDeform`: it has the break nodes of
  `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_moveSpecialPoints` and
  `SymplecticGeometry.Floer.TrajectoryDomain.attachedIndex_moveSpecialPoints`: each component is
  attached to the same cylinder as in `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_moveSpecialPoints`: its point of
  attachment is the new position of the flag point toward it.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachmentPoint_stratumDeform`: in the deformation
  along the stratum, the point of attachment is the moved flag point toward the component.
* `SymplecticGeometry.Floer.TrajectoryDomain.stratumDeform_zero`: the deformation at `0` is `D`.
* `SymplecticGeometry.Floer.TrajectoryDomain.stratumPoint_of_mem_stratumSlice_of_eq_infty`: a
  parameter of the slice leaves every special point at `∞` there.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the deformation of a tree of spheres along its stratum.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### Moving the special points -/

section Move

variable {D} {x : D.Flag × Bool ⊕ Fin 2 → OnePoint ℂ}
  (hx : ∀ p q, (D.marking.specialPoint p).1 = (D.marking.specialPoint q).1 → x p = x q → p = q)
  (hfix : ∀ p, (D.marking.specialPoint p).1 ∈ range D.cylinders →
    (D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (D.marking.specialPoint p).2 = ∞ →
    x p = (D.marking.specialPoint p).2)

include hfix in
/-- **The projections of the marks onto the cylinders stay.** If the special points at `0` and
`∞` of the cylinders keep their positions, the projections of the marks `x⁻` and `x⁺` onto each
cylinder of `D` are the same in the tree with moved special points as in `D`. -/
theorem pointToward_moveSpecialPoints_cylinders (i : Fin (D.length + 1)) (l : Fin 2) :
    (D.toTreeCurve.moveSpecialPoints x hx).pointToward (D.cylinders i) l =
      D.pointToward (D.cylinders i) l := by
  obtain ⟨q, hq₁, hq₂⟩ := (D.marking.mem_specialPoints_iff_exists_specialPoint).1
    (D.pointToward_mem_specialPoints (D.cylinders i) l)
  rw [TreeCurve.pointToward_moveSpecialPoints hx (Sigma.ext hq₁ (heq_of_eq hq₂)), ← hq₂]
  refine hfix q ⟨i, hq₁.symm⟩ ?_
  rw [hq₂]
  fin_cases l
  exacts [.inl (D.pointToward_cylinders_zero i), .inr (D.pointToward_cylinders_one i)]

include hfix in
private theorem pointToward_moveSpecialPoints_of_isBetween {v : D.V}
    (hv : (serreGraph D.data).IsBetween (D.marking.point 0).1 v (D.marking.point 1).1)
    (l : Fin 2) :
    (D.toTreeCurve.moveSpecialPoints x hx).pointToward v l = D.pointToward v l := by
  obtain ⟨i, rfl⟩ := D.mem_range_cylinders_iff.2 hv
  exact pointToward_moveSpecialPoints_cylinders hx hfix i l

variable (D x) in
/-- **A trajectory domain with its special points moved.** For positions `x p` of the special
points of `D` that are pairwise distinct on each component, and that keep, on every cylinder of
`D`, the special points at `0` and at `∞` in place, the tree of spheres
`TreeCurve.moveSpecialPoints` is again a trajectory domain.

Its body is exposed, so that other files see that its components and nodes are those of `D`. -/
@[expose]
def moveSpecialPoints : TrajectoryDomain where
  toTreeCurve := D.toTreeCurve.moveSpecialPoints x hx
  pointToward_zero_of_isBetween v hv := by
    have hv' := (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff hx).1 hv
    rw [pointToward_moveSpecialPoints_of_isBetween hx hfix hv']
    exact D.pointToward_zero_of_isBetween v hv'
  pointToward_one_of_isBetween v hv := by
    have hv' := (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff hx).1 hv
    rw [pointToward_moveSpecialPoints_of_isBetween hx hfix hv']
    exact D.pointToward_one_of_isBetween v hv'

/-- The tree of spheres of the moved trajectory domain is the tree of spheres of `D` with its
special points moved. -/
@[simp]
theorem toTreeCurve_moveSpecialPoints :
    (D.moveSpecialPoints x hx hfix).toTreeCurve = D.toTreeCurve.moveSpecialPoints x hx :=
  (rfl)

/-- The marks of the moved trajectory domain lie on the components of the marks of `D`. -/
@[simp]
theorem fst_marking_point_moveSpecialPoints (l : Fin 2) :
    ((D.moveSpecialPoints x hx hfix).marking.point l).1 = (D.marking.point l).1 :=
  (rfl)

/-- **The moved trajectory domain has as many cylinders as `D`.** -/
@[simp]
theorem length_moveSpecialPoints : (D.moveSpecialPoints x hx hfix).length = D.length := by
  rw [length_def, fst_marking_point_moveSpecialPoints, fst_marking_point_moveSpecialPoints]
  exact (TreeCurve.dist_serreGraph_moveSpecialPoints hx _ _).trans D.length_def.symm

/-- **The moved trajectory domain has the cylinders of `D`**: its `i`-th cylinder is the `i`-th
cylinder of `D`. -/
@[simp]
theorem cylinders_moveSpecialPoints (i : Fin ((D.moveSpecialPoints x hx hfix).length + 1)) :
    (D.moveSpecialPoints x hx hfix).cylinders i =
      D.cylinders (Fin.cast (congrArg (· + 1) (length_moveSpecialPoints hx hfix)) i) := by
  refine cylinders_eq_of_isBetween _ ?_ ?_
  · exact (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff hx).2 (D.isBetween_cylinders _)
  · exact (TreeCurve.dist_serreGraph_moveSpecialPoints hx _ _).trans
      ((D.dist_cylinders _).trans (Fin.val_cast _ i))

/-- **The moved trajectory domain has the breaks of `D`**: the branch of its break `j` is the
branch of the break of `D` of the same index. -/
@[simp]
theorem breakBranch_moveSpecialPoints (j : Fin (D.moveSpecialPoints x hx hfix).length) :
    (D.moveSpecialPoints x hx hfix).breakBranch j =
      D.breakBranch (Fin.cast (length_moveSpecialPoints hx hfix) j) := by
  refine D.eq_breakBranch_of_crosses
    ((TreeCurve.crosses_serreGraph_moveSpecialPoints_iff hx).1
      ((D.moveSpecialPoints x hx hfix).breakBranch_spec j).1) ?_
  refine (TreeCurve.src_serreGraph_moveSpecialPoints hx _).symm.trans <|
    ((D.moveSpecialPoints x hx hfix).src_breakBranch j).trans <|
      (cylinders_moveSpecialPoints hx hfix _).trans ?_
  exact congrArg D.cylinders (Fin.ext (by simp))

/-- **The moved trajectory domain has the break nodes of `D`**: its node between the cylinders
`j` and `j + 1` is the node of `D` between the cylinders of the same indices. -/
@[simp]
theorem breakNode_moveSpecialPoints (j : Fin (D.moveSpecialPoints x hx hfix).length) :
    (D.moveSpecialPoints x hx hfix).breakNode j =
      D.breakNode (Fin.cast (length_moveSpecialPoints hx hfix) j) := by
  rw [breakNode_def, breakBranch_moveSpecialPoints, breakNode_def]

/-- **The flags of the moved trajectory domain are those of `D`.** Moving the special points
changes neither the components nor the nodes, so the flags of `D.moveSpecialPoints x hx hfix`
are those of `D`. -/
def moveSpecialPointsFlagEquiv : (D.moveSpecialPoints x hx hfix).Flag ≃ D.Flag :=
  Equiv.refl _

/-- The equivalence of flags of the moved domain is the identity of the common type of flags. -/
theorem moveSpecialPointsFlagEquiv_def : moveSpecialPointsFlagEquiv hx hfix = Equiv.refl _ :=
  (rfl)

/-- The equivalence of flags sends each flag of the moved domain to the same flag of `D`. -/
theorem moveSpecialPointsFlagEquiv_apply (f : (D.moveSpecialPoints x hx hfix).Flag) :
    moveSpecialPointsFlagEquiv hx hfix f = f :=
  (rfl)

/-- The equivalence of flags sends the node of the break `j` of the moved domain to the node of
the break of `D` of the same index. -/
theorem moveSpecialPointsFlagEquiv_breakNode (j : Fin (D.moveSpecialPoints x hx hfix).length) :
    moveSpecialPointsFlagEquiv hx hfix ((D.moveSpecialPoints x hx hfix).breakNode j) =
      D.breakNode (Fin.cast (length_moveSpecialPoints hx hfix) j) := by
  rw [moveSpecialPointsFlagEquiv_apply, breakNode_moveSpecialPoints]

/-- A flag of the moved domain is the node of a break exactly when the flag of `D` that it
corresponds to is. -/
theorem moveSpecialPointsFlagEquiv_mem_range_breakNode_iff
    {f : (D.moveSpecialPoints x hx hfix).Flag} :
    moveSpecialPointsFlagEquiv hx hfix f ∈ range D.breakNode ↔
      f ∈ range (D.moveSpecialPoints x hx hfix).breakNode := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Fin.cast (length_moveSpecialPoints hx hfix).symm j,
      (moveSpecialPointsFlagEquiv hx hfix).injective ?_⟩
    rw [moveSpecialPointsFlagEquiv_breakNode, Fin.cast_cast, Fin.cast_eq_self, hj]
  · rintro ⟨j, rfl⟩
    exact ⟨_, (moveSpecialPointsFlagEquiv_breakNode hx hfix j).symm⟩

/-- **Each component of the moved trajectory domain is attached to the same cylinder as in
`D`.** -/
@[simp]
theorem attachedCylinder_moveSpecialPoints (v : D.V) :
    (D.moveSpecialPoints x hx hfix).attachedCylinder v = D.attachedCylinder v := by
  refine attachedCylinder_eq_of_isBetween _ ?_ ?_ ?_ <;>
    refine (TreeCurve.isBetween_serreGraph_moveSpecialPoints_iff hx).2 ?_
  · exact D.isBetween_attachedCylinder v
  · exact D.isBetween_fst_marking_attachedCylinder v 0
  · exact D.isBetween_fst_marking_attachedCylinder v 1

/-- Each component of the moved trajectory domain is attached to the cylinder of the same index
as in `D`. -/
@[simp]
theorem attachedIndex_moveSpecialPoints (v : D.V) :
    (D.moveSpecialPoints x hx hfix).attachedIndex v =
      Fin.cast (congrArg (· + 1) (length_moveSpecialPoints hx hfix).symm) (D.attachedIndex v) := by
  refine Fin.ext ((val_attachedIndex (D.moveSpecialPoints x hx hfix) v).trans ?_)
  rw [Fin.val_cast, val_attachedIndex]
  exact (congrArg (fun w ↦ (serreGraph (D.moveSpecialPoints x hx hfix).data).dist
    (D.marking.point 0).1 w) (attachedCylinder_moveSpecialPoints hx hfix v)).trans
    (TreeCurve.dist_serreGraph_moveSpecialPoints hx _ _)

/-- **The point of attachment in the moved trajectory domain.** If a branch `e` out of the
cylinder to which `v` is attached leads toward `v`, the point of attachment of `v` in the moved
domain is the new position `x (inl e)` of the flag point of `e`. -/
theorem attachmentPoint_moveSpecialPoints {v : D.V} {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e = D.attachedCylinder v)
    (he : (serreGraph D.data).Crosses (D.attachedCylinder v) v e) :
    (D.moveSpecialPoints x hx hfix).attachmentPoint v = x (.inl e) := by
  have hs' : (serreGraph (D.moveSpecialPoints x hx hfix).data).src e =
      (D.moveSpecialPoints x hx hfix).attachedCylinder v :=
    (TreeCurve.src_serreGraph_moveSpecialPoints hx e).trans
      (hs.trans (attachedCylinder_moveSpecialPoints hx hfix v).symm)
  have he' : (serreGraph (D.moveSpecialPoints x hx hfix).data).Crosses
      ((D.moveSpecialPoints x hx hfix).attachedCylinder v) v e := by
    rw [attachedCylinder_moveSpecialPoints]
    exact (TreeCurve.crosses_serreGraph_moveSpecialPoints_iff hx).2 he
  rw [attachmentPoint_eq_flagPoint _ hs' he']
  exact congrArg Sigma.snd (TreeCurve.flagPoint_data_moveSpecialPoints hx e)

/-- The point of attachment, in the moved trajectory domain, of a component `v` that is not a
cylinder is the new position of the flag point of the branch out of its attached cylinder toward
`v`. -/
theorem attachmentPoint_moveSpecialPoints_of_notMem_range {v : D.V}
    (hv : v ∉ range D.cylinders) :
    (D.moveSpecialPoints x hx hfix).attachmentPoint v =
      x (.inl (D.dartToward (D.ne_attachedCylinder hv).symm)) :=
  attachmentPoint_moveSpecialPoints hx hfix (TreeCurve.src_dartToward _)
    (TreeCurve.crosses_dartToward _)

end Move

/-! ### The deformation along the stratum -/

section Stratum

variable {D} {s : D.Flag × Bool ⊕ Fin 2 → ℂ} (hs : s ∈ D.stratumParams)
  (hs₀ : ∀ p, (D.marking.specialPoint p).1 ∈ range D.cylinders →
    (D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (D.marking.specialPoint p).2 = ∞ →
    s p = 0)

variable (D s) in
/-- **The deformation of a trajectory domain along its stratum.** For a parameter `s` along the
stratum of `D` that vanishes at the special points at `0` and `∞` of every cylinder, the
trajectory domain whose tree of spheres is the deformation `TreeCurve.stratumDeform` of that of
`D`: each special point `p` moves to `stratumPoint D s p`, and the points `0` and `∞` of the
cylinders stay.

Its body is exposed, so that other files see that its components and nodes are those of `D`. -/
@[expose]
def stratumDeform : TrajectoryDomain :=
  D.moveSpecialPoints (D.stratumPoint s) (fun _ _ h₁ h₂ ↦ D.eq_of_stratumPoint_eq hs h₁ h₂)
    fun p hp h ↦ D.stratumPoint_of_eq_zero (hs₀ p hp h)

/-- The definition of the deformation of a trajectory domain along its stratum. -/
theorem stratumDeform_def :
    D.stratumDeform s hs hs₀ = D.moveSpecialPoints (D.stratumPoint s)
      (fun _ _ h₁ h₂ ↦ D.eq_of_stratumPoint_eq hs h₁ h₂)
      (fun p hp h ↦ D.stratumPoint_of_eq_zero (hs₀ p hp h)) :=
  (rfl)

/-- The tree of spheres of the deformation of a trajectory domain along its stratum is the
deformation of its tree of spheres. -/
@[simp]
theorem toTreeCurve_stratumDeform :
    (D.stratumDeform s hs hs₀).toTreeCurve = D.toTreeCurve.stratumDeform s hs :=
  (rfl)

/- The next lemmas are those of `moveSpecialPoints`, applied through `stratumDeform_def` by
unification, as for `TreeCurve.stratumDeform`: rewriting with `stratumDeform_def` fails, since
their statements use an index or a component of `D` as one of the deformed domain. -/

/-- The deformation of a trajectory domain along its stratum has as many cylinders as `D`. -/
@[simp]
theorem length_stratumDeform : (D.stratumDeform s hs hs₀).length = D.length :=
  length_moveSpecialPoints _ _

/-- **The deformation of a trajectory domain along its stratum has the cylinders of `D`**: its
`i`-th cylinder is the `i`-th cylinder of `D`. -/
@[simp]
theorem cylinders_stratumDeform (i : Fin ((D.stratumDeform s hs hs₀).length + 1)) :
    (D.stratumDeform s hs hs₀).cylinders i =
      D.cylinders (Fin.cast (congrArg (· + 1) (length_stratumDeform hs hs₀)) i) :=
  cylinders_moveSpecialPoints _ _ i

/-- The deformation of a trajectory domain along its stratum has the breaks of `D`: the branch
of its break `j` is the branch of the break of `D` of the same index. -/
@[simp]
theorem breakBranch_stratumDeform (j : Fin (D.stratumDeform s hs hs₀).length) :
    (D.stratumDeform s hs hs₀).breakBranch j =
      D.breakBranch (Fin.cast (length_stratumDeform hs hs₀) j) :=
  breakBranch_moveSpecialPoints _ _ j

/-- **The deformation of a trajectory domain along its stratum has the break nodes of `D`**: its
node between the cylinders `j` and `j + 1` is the node of `D` between the cylinders of the same
indices. -/
@[simp]
theorem breakNode_stratumDeform (j : Fin (D.stratumDeform s hs hs₀).length) :
    (D.stratumDeform s hs hs₀).breakNode j =
      D.breakNode (Fin.cast (length_stratumDeform hs hs₀) j) :=
  breakNode_moveSpecialPoints _ _ j

/-- **The flags of the deformation along the stratum are those of `D`**: the equivalence of
flags `moveSpecialPointsFlagEquiv` of the moved domain. -/
def stratumDeformFlagEquiv : (D.stratumDeform s hs hs₀).Flag ≃ D.Flag :=
  moveSpecialPointsFlagEquiv _ _

/-- The equivalence of flags of the deformation along the stratum is that of the domain with its
special points moved to `D.stratumPoint s`. -/
theorem stratumDeformFlagEquiv_def :
    stratumDeformFlagEquiv hs hs₀ =
      moveSpecialPointsFlagEquiv (x := D.stratumPoint s)
        (fun _ _ h₁ h₂ ↦ D.eq_of_stratumPoint_eq hs h₁ h₂)
        (fun p hp h ↦ D.stratumPoint_of_eq_zero (hs₀ p hp h)) :=
  (rfl)

/-- The equivalence of flags sends each flag of the deformed domain to the same flag of `D`. -/
theorem stratumDeformFlagEquiv_apply (f : (D.stratumDeform s hs hs₀).Flag) :
    stratumDeformFlagEquiv hs hs₀ f = f :=
  (rfl)

/-- The equivalence of flags sends the node of the break `j` of the deformed domain to the node
of the break of `D` of the same index. -/
theorem stratumDeformFlagEquiv_breakNode (j : Fin (D.stratumDeform s hs hs₀).length) :
    stratumDeformFlagEquiv hs hs₀ ((D.stratumDeform s hs hs₀).breakNode j) =
      D.breakNode (Fin.cast (length_stratumDeform hs hs₀) j) :=
  moveSpecialPointsFlagEquiv_breakNode _ _ j

/-- A flag of the deformed domain is the node of a break exactly when the flag of `D` that it
corresponds to is. -/
theorem stratumDeformFlagEquiv_mem_range_breakNode_iff {f : (D.stratumDeform s hs hs₀).Flag} :
    stratumDeformFlagEquiv hs hs₀ f ∈ range D.breakNode ↔
      f ∈ range (D.stratumDeform s hs hs₀).breakNode :=
  moveSpecialPointsFlagEquiv_mem_range_breakNode_iff _ _

/-- Each component of the deformation of a trajectory domain along its stratum is attached to
the same cylinder as in `D`. -/
@[simp]
theorem attachedCylinder_stratumDeform (v : D.V) :
    (D.stratumDeform s hs hs₀).attachedCylinder v = D.attachedCylinder v :=
  attachedCylinder_moveSpecialPoints _ _ v

/-- Each component of the deformation of a trajectory domain along its stratum is attached to
the cylinder of the same index as in `D`. -/
@[simp]
theorem attachedIndex_stratumDeform (v : D.V) :
    (D.stratumDeform s hs hs₀).attachedIndex v =
      Fin.cast (congrArg (· + 1) (length_stratumDeform hs hs₀).symm) (D.attachedIndex v) :=
  attachedIndex_moveSpecialPoints _ _ v

/-- **The point of attachment in the deformation along the stratum.** If a branch `e` out of the
cylinder to which `v` is attached leads toward `v`, the point of attachment of `v` in the
deformed domain is the moved position `stratumPoint D s (inl e)` of the flag point of `e`. -/
theorem attachmentPoint_stratumDeform {v : D.V} {e : (serreGraph D.data).E}
    (he₀ : (serreGraph D.data).src e = D.attachedCylinder v)
    (he : (serreGraph D.data).Crosses (D.attachedCylinder v) v e) :
    (D.stratumDeform s hs hs₀).attachmentPoint v = D.stratumPoint s (.inl e) :=
  attachmentPoint_moveSpecialPoints _ _ he₀ he

/-- The point of attachment, in the deformation along the stratum, of a component `v` that is
not a cylinder is the moved position of the flag point of the branch out of its attached
cylinder toward `v`. -/
theorem attachmentPoint_stratumDeform_of_notMem_range {v : D.V}
    (hv : v ∉ range D.cylinders) :
    (D.stratumDeform s hs hs₀).attachmentPoint v =
      D.stratumPoint s (.inl (D.dartToward (D.ne_attachedCylinder hv).symm)) :=
  attachmentPoint_moveSpecialPoints_of_notMem_range _ _ hv

variable (D) in
/-- **The deformation of a trajectory domain along its stratum at `0` is the domain itself.** -/
theorem stratumDeform_zero :
    D.stratumDeform 0 D.zero_mem_stratumParams (fun _ _ _ ↦ rfl) = D :=
  toTreeCurve_injective (D.toTreeCurve.stratumDeform_zero)

end Stratum

/-! ### A slice of the parameters along the stratum -/

section Slice

open scoped Classical in
/-- The special points of `D` at the points `0` and `∞` of its cylinders: the marks `x⁻` and
`x⁺` and the flag points of the breaks. -/
def cylinderEndIndices : Finset (D.Flag × Bool ⊕ Fin 2) :=
  {p | (D.marking.specialPoint p).1 ∈ range D.cylinders ∧
    ((D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (D.marking.specialPoint p).2 = ∞)}

variable {D} in
theorem mem_cylinderEndIndices_iff {p : D.Flag × Bool ⊕ Fin 2} :
    p ∈ D.cylinderEndIndices ↔ (D.marking.specialPoint p).1 ∈ range D.cylinders ∧
      ((D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨
        (D.marking.specialPoint p).2 = ∞) := by
  classical
  simp [cylinderEndIndices]

open scoped Classical in
/-- The special points of `D` that lie at the point `∞` of their component. -/
def infinityIndices : Finset (D.Flag × Bool ⊕ Fin 2) :=
  {p | (D.marking.specialPoint p).2 = ∞}

variable {D} in
@[simp]
theorem mem_infinityIndices_iff {p : D.Flag × Bool ⊕ Fin 2} :
    p ∈ D.infinityIndices ↔ (D.marking.specialPoint p).2 = ∞ := by
  classical
  simp [infinityIndices]

/-- A component carries at most one special point at `∞`, since distinct indices on a component
name distinct points. -/
theorem card_filter_infinityIndices_le_one (v : D.V) :
    ((D.marking.componentIndices v).filter (· ∈ D.infinityIndices)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq ↦ ?_
  simp only [Finset.mem_filter, Marking.mem_componentIndices_iff, mem_infinityIndices_iff] at hp hq
  exact D.marking.eq_of_specialPoint_snd_eq (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)

/-- On a component with `k` special points, those at `∞` are at most `min 3 k`, so that a choice
of `min 3 k` special points can contain them. -/
theorem card_filter_infinityIndices_le_min (v : D.V) :
    ((D.marking.componentIndices v).filter (· ∈ D.infinityIndices)).card ≤
      min 3 (D.marking.componentIndices v).card :=
  le_min ((D.card_filter_infinityIndices_le_one v).trans (by norm_num))
    (Finset.card_le_card (Finset.filter_subset _ _))

open scoped Classical in
/-- **The special points that the slice fixes on a component.** On a cylinder `v`, its special
points at `0` and `∞`; the other special points of a cylinder stay free, since a trajectory has
no rotation of a cylinder among its isomorphisms. On a sphere component `v` with `k` special
points, a choice of `min 3 k` of them that contains its special point at `∞`, if it has one.
Only the identity of `PSL(2, ℂ)` keeps three distinct points of the sphere, so on a sphere with
at least three special points this removes its reparametrizations; on one with fewer, some
reparametrizations remain. -/
def sliceIndices (v : D.V) : Finset (D.Flag × Bool ⊕ Fin 2) :=
  if v ∈ range D.cylinders then
    (D.marking.componentIndices v).filter (· ∈ D.cylinderEndIndices)
  else (Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _)
    (D.card_filter_infinityIndices_le_min v) (min_le_right 3 _)).choose

variable {D} in
theorem sliceIndices_of_mem_range {v : D.V} (hv : v ∈ range D.cylinders) :
    D.sliceIndices v = (D.marking.componentIndices v).filter (· ∈ D.cylinderEndIndices) := by
  classical
  simp only [sliceIndices, hv, ↓reduceIte]

variable {D} in
/-- On a sphere component `v`, `sliceIndices v` contains the special point at `∞` of `v`, lies
among the special points of `v` and has `min 3 k` elements, where `k` is their number. -/
theorem sliceIndices_spec_of_notMem_range {v : D.V} (hv : v ∉ range D.cylinders) :
    (D.marking.componentIndices v).filter (· ∈ D.infinityIndices) ⊆ D.sliceIndices v ∧
      D.sliceIndices v ⊆ D.marking.componentIndices v ∧
      (D.sliceIndices v).card = min 3 (D.marking.componentIndices v).card := by
  classical
  simp only [sliceIndices, hv, ↓reduceIte]
  exact (Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _)
    (D.card_filter_infinityIndices_le_min v) (min_le_right 3 _)).choose_spec

variable {D} in
theorem card_sliceIndices_of_notMem_range {v : D.V} (hv : v ∉ range D.cylinders) :
    (D.sliceIndices v).card = min 3 (D.marking.componentIndices v).card :=
  (sliceIndices_spec_of_notMem_range hv).2.2

theorem sliceIndices_subset (v : D.V) : D.sliceIndices v ⊆ D.marking.componentIndices v := by
  classical
  by_cases hv : v ∈ range D.cylinders
  · rw [sliceIndices_of_mem_range hv]
    exact Finset.filter_subset _ _
  · exact (sliceIndices_spec_of_notMem_range hv).2.1

theorem filter_cylinderEndIndices_subset_sliceIndices (v : D.V) :
    (D.marking.componentIndices v).filter (· ∈ D.cylinderEndIndices) ⊆ D.sliceIndices v := by
  by_cases hv : v ∈ range D.cylinders
  · rw [sliceIndices_of_mem_range hv]
  · intro p hp
    rw [Finset.mem_filter, Marking.mem_componentIndices_iff, mem_cylinderEndIndices_iff] at hp
    exact absurd (hp.1 ▸ hp.2.1) hv

/-- **The slice keeps every special point at `∞` in place**: on a cylinder such a point lies in
`cylinderEndIndices`, and on a sphere component the choice of `sliceIndices` contains it. -/
theorem filter_infinityIndices_subset_sliceIndices (v : D.V) :
    (D.marking.componentIndices v).filter (· ∈ D.infinityIndices) ⊆ D.sliceIndices v := by
  classical
  by_cases hv : v ∈ range D.cylinders
  · intro p hp
    rw [Finset.mem_filter, Marking.mem_componentIndices_iff, mem_infinityIndices_iff] at hp
    rw [sliceIndices_of_mem_range hv, Finset.mem_filter, Marking.mem_componentIndices_iff,
      mem_cylinderEndIndices_iff]
    exact ⟨hp.1, hp.1 ▸ hv, .inr hp.2⟩
  · exact (sliceIndices_spec_of_notMem_range hv).1

/-- **The slice of the parameters along the stratum**: the parameters `s` along the stratum that
vanish at the special points of `sliceIndices`, so that on each component these points stay in
place. -/
def stratumSlice : Set (D.Flag × Bool ⊕ Fin 2 → ℂ) :=
  {s | s ∈ D.stratumParams ∧ ∀ v, ∀ p ∈ D.sliceIndices v, s p = 0}

variable {D}

theorem mem_stratumSlice_iff {s : D.Flag × Bool ⊕ Fin 2 → ℂ} :
    s ∈ D.stratumSlice ↔ s ∈ D.stratumParams ∧ ∀ v, ∀ p ∈ D.sliceIndices v, s p = 0 :=
  Iff.rfl

theorem mem_stratumParams_of_mem_stratumSlice {s : D.Flag × Bool ⊕ Fin 2 → ℂ}
    (hs : s ∈ D.stratumSlice) : s ∈ D.stratumParams :=
  hs.1

/-- A parameter of the slice vanishes at the special points at `0` and `∞` of the cylinders, as
the deformation `stratumDeform` asks. -/
theorem eq_zero_of_mem_stratumSlice {s : D.Flag × Bool ⊕ Fin 2 → ℂ} (hs : s ∈ D.stratumSlice)
    (p : D.Flag × Bool ⊕ Fin 2) (hp : (D.marking.specialPoint p).1 ∈ range D.cylinders)
    (h : (D.marking.specialPoint p).2 = ((0 : ℂ) : OnePoint ℂ) ∨
      (D.marking.specialPoint p).2 = ∞) : s p = 0 := by
  classical
  refine hs.2 _ p (D.filter_cylinderEndIndices_subset_sliceIndices (D.marking.specialPoint p).1 ?_)
  rw [Finset.mem_filter, Marking.mem_componentIndices_iff]
  exact ⟨rfl, mem_cylinderEndIndices_iff.2 ⟨hp, h⟩⟩

/-- **A parameter of the slice vanishes at every special point at `∞`**, on the sphere
components as on the cylinders. -/
theorem eq_zero_of_mem_stratumSlice_of_eq_infty {s : D.Flag × Bool ⊕ Fin 2 → ℂ}
    (hs : s ∈ D.stratumSlice) {p : D.Flag × Bool ⊕ Fin 2}
    (h : (D.marking.specialPoint p).2 = ∞) : s p = 0 := by
  refine hs.2 _ p (D.filter_infinityIndices_subset_sliceIndices (D.marking.specialPoint p).1 ?_)
  rw [Finset.mem_filter, Marking.mem_componentIndices_iff, mem_infinityIndices_iff]
  exact ⟨rfl, h⟩

/-- **A parameter of the slice moves no special point away from `∞`**: the moved position of a
special point at `∞` is again `∞`. -/
theorem stratumPoint_of_mem_stratumSlice_of_eq_infty {s : D.Flag × Bool ⊕ Fin 2 → ℂ}
    (hs : s ∈ D.stratumSlice) {p : D.Flag × Bool ⊕ Fin 2}
    (h : (D.marking.specialPoint p).2 = ∞) : D.stratumPoint s p = ∞ := by
  rw [D.stratumPoint_of_eq_zero (eq_zero_of_mem_stratumSlice_of_eq_infty hs h), h]

variable (D) in
/-- The parameter `0` lies in the slice. -/
theorem zero_mem_stratumSlice : (0 : D.Flag × Bool ⊕ Fin 2 → ℂ) ∈ D.stratumSlice :=
  ⟨D.zero_mem_stratumParams, fun _ _ _ ↦ rfl⟩

end Slice

end TrajectoryDomain

end SymplecticGeometry.Floer

end
