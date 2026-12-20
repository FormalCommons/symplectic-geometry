/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The coordinates `(s, t)` on the domain of a Floer trajectory

On the punctured domain `C°` of a trajectory domain `SymplecticGeometry.Floer.TrajectoryDomain`,
each point gets cylindrical coordinates `(s, t)`: on a cylinder they come from
`z = e^{2π(s + i t)}`, and on a component of a tree of spheres they are those of the point where
the tree is attached to its cylinder. With them, a family of curves indexed by the cylinders is
read off as a map on the glued curve.

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord`: the coordinates `(s, t)` on the
  glued curve, meaningful on the punctured domain. On a cylinder they are the cylindrical
  coordinates `OnePoint.cylinderCoord`, so that `s → -∞` toward `x⁻` and `s → +∞` toward `x⁺`; on
  a component that is not a cylinder they are constant, equal to the coordinates of its point of
  attachment. They descend, through Tau Ceti's `NodalGluing.GluedCurve.lift`, from the map
  `SymplecticGeometry.Floer.TrajectoryDomain.sigmaCylinderCoord` on the disjoint union of the
  components.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.spherePoint`: the point of a cylinder with given
  coordinates `(s, t)`, and a point of a component that is not a cylinder, in the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders`: for one curve `c i : ℝ → X` per
  cylinder, the map on the glued curve that sends a point of the punctured domain to `c i s`, with
  `i` the index of its attached cylinder and `s` its first coordinate. It is the lift through
  `NodalGluing.GluedCurve.lift` of the same formula on the normalization,
  `SymplecticGeometry.Floer.TrajectoryDomain.sigmaAlongCylinders`, set to `c 0 0` off the
  punctured domain, where the nodes between consecutive cylinders join different indices.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.sigmaCylinderCoord_flagPoint_not`: the coordinates
  take the same value at the two points of every node.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_of_notMem_range`: the coordinates on
  a cylinder, and on a component that is not a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_cylinderCoord`: the coordinates are
  continuous on the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_cylinderPoint`: the point
  `cylinderPoint i (s, t)` has the coordinates `(s, t)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_spherePoint`: a point of a tree of
  spheres has the coordinates of its point of attachment.
* `SymplecticGeometry.Floer.TrajectoryDomain.attachedCylinder_flagPoint_not`: the two sides of a
  node in the punctured domain are attached to the same cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_eq`,
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_of_notMem_range`: the values of a
  family of curves read along the cylinders on the punctured domain, on a cylinder, and on a tree
  of spheres.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_spherePoint`: the same values at
  `cylinderPoint i (s, t)` and at `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_alongCylinders`: a family of continuous
  curves read along the cylinders is continuous on the punctured domain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the domains of Floer trajectories.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for trees of spheres.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable (D : TrajectoryDomain)

/-! ### The coordinates `(s, t)` on the punctured domain -/

/-- **The flag point of a node between two cylinders is `0` or `∞`.** If a branch `e` of the dual
tree goes from a cylinder to a cylinder, its flag point is the point `0` or the point `∞` of its
source. -/
theorem snd_flagPoint_eq_zero_or_eq_infty {e : (serreGraph D.data).E}
    (hs : (serreGraph D.data).src e ∈ range D.cylinders)
    (ht : (serreGraph D.data).tgt e ∈ range D.cylinders) :
    (flagPoint D.data e).2 = ((0 : ℂ) : OnePoint ℂ) ∨ (flagPoint D.data e).2 = ∞ := by
  obtain ⟨i, hi⟩ := hs
  have hor (l : Fin 2) := D.isTree.isAcyclic.crosses_or_crosses
    (SerreGraph.crosses_src_tgt (D.isTree.isAcyclic.src_ne_tgt e))
    (D.isTree.nonempty_path _ (D.marking.point l).1)
  rcases hor 0 with h0 | h0
  · left
    rw [← D.pointToward_cylinders_zero i, hi]
    exact (TreeCurve.pointToward_eq_flagPoint rfl h0).symm
  rcases hor 1 with h1 | h1
  · right
    rw [← D.pointToward_cylinders_one i, hi]
    exact (TreeCurve.pointToward_eq_flagPoint rfl h1).symm
  -- Otherwise `e` would be crossed in both directions from `x⁻` to `x⁺`.
  have hb := D.mem_range_cylinders_iff.1 ht
  exact ((hb.crosses_of_crosses_left h0).not_crosses_rev
    (hb.crosses_of_crosses_right (SerreGraph.crosses_rev.2 h1))).elim

open Classical in
/-- **The coordinates `(s, t)` on the normalization.** At a point `z` of a cylinder, the
cylindrical coordinates `OnePoint.cylinderCoord z`, given by `z = e^{2π(s + i t)}`; at a point of
a component `v` that is not a cylinder, the coordinates of the point of attachment of `v` on its
attached cylinder. At the points `0` and `∞` of a cylinder the value `(0, 0)` carries no
meaning. -/
def sigmaCylinderCoord (x : Σ _ : D.V, OnePoint ℂ) : ℝ × AddCircle (1 : ℝ) :=
  OnePoint.cylinderCoord (if x.1 ∈ range D.cylinders then x.2 else D.attachmentPoint x.1)

open Classical in
/-- The definition of the coordinates on the normalization. -/
theorem sigmaCylinderCoord_def (x : Σ _ : D.V, OnePoint ℂ) : D.sigmaCylinderCoord x =
    OnePoint.cylinderCoord (if x.1 ∈ range D.cylinders then x.2 else D.attachmentPoint x.1) :=
  (rfl)

/-- At a point of a cylinder, the coordinates on the normalization are the cylindrical
coordinates. -/
theorem sigmaCylinderCoord_of_mem_range {x : Σ _ : D.V, OnePoint ℂ}
    (hx : x.1 ∈ range D.cylinders) : D.sigmaCylinderCoord x = OnePoint.cylinderCoord x.2 := by
  simp [sigmaCylinderCoord_def, hx]

/-- At a point of a cylinder, the coordinates on the normalization are the cylindrical
coordinates; `sigmaCylinderCoord_of_mem_range` in the form that `simp` uses. -/
@[simp]
theorem sigmaCylinderCoord_cylinders (i : Fin (D.length + 1)) (z : OnePoint ℂ) :
    D.sigmaCylinderCoord ⟨D.cylinders i, z⟩ = OnePoint.cylinderCoord z :=
  D.sigmaCylinderCoord_of_mem_range ⟨i, rfl⟩

/-- At a point of a component that is not a cylinder, the coordinates on the normalization are
those of the point of attachment of the component. -/
theorem sigmaCylinderCoord_of_notMem_range {x : Σ _ : D.V, OnePoint ℂ}
    (hx : x.1 ∉ range D.cylinders) :
    D.sigmaCylinderCoord x = OnePoint.cylinderCoord (D.attachmentPoint x.1) := by
  simp [sigmaCylinderCoord_def, hx]

/-- A step of `sigmaCylinderCoord_flagPoint_not`: the case where the first flag point lies on a
cylinder. -/
private theorem sigmaCylinderCoord_flagPoint_not_of_mem_range {p : D.Flag × Bool}
    (hs : (flagPoint D.data p).1 ∈ range D.cylinders) :
    D.sigmaCylinderCoord (flagPoint D.data p) =
      D.sigmaCylinderCoord (flagPoint D.data (p.1, !p.2)) := by
  have hs' : (serreGraph D.data).src p ∈ range D.cylinders := by rwa [serreGraph_src]
  rw [D.sigmaCylinderCoord_of_mem_range hs]
  by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
  · -- A node between two cylinders: both flag points are `0` or `∞`.
    have ht' : (serreGraph D.data).tgt p ∈ range D.cylinders := by rwa [serreGraph_tgt]
    have hr := D.snd_flagPoint_eq_zero_or_eq_infty (e := (p.1, !p.2))
      (by rwa [serreGraph_src]) (by rwa [serreGraph_tgt, Bool.not_not])
    rw [D.sigmaCylinderCoord_of_mem_range ht]
    rcases D.snd_flagPoint_eq_zero_or_eq_infty hs' ht' with h | h <;> rcases hr with h' | h' <;>
      simp [h, h', Complex.cylinderCoord_zero]
  · -- A node between a cylinder and a tree: the point of attachment is the flag point.
    have ht' : (serreGraph D.data).tgt p ∉ range D.cylinders := by rwa [serreGraph_tgt]
    have h := D.attachmentPoint_tgt_of_src_mem_range hs' ht'
    rw [serreGraph_tgt] at h
    rw [D.sigmaCylinderCoord_of_notMem_range ht, h]

/-- **The coordinates agree on the two sides of every node.** The coordinates on the normalization
take the same value at the two flag points `p` and `(p.1, !p.2)` of a node: between two cylinders
both are `(0, 0)`, between a cylinder and a tree the point of attachment is the flag point on the
cylinder, and inside a tree both sides have the same point of attachment. -/
theorem sigmaCylinderCoord_flagPoint_not (p : D.Flag × Bool) :
    D.sigmaCylinderCoord (flagPoint D.data p) =
      D.sigmaCylinderCoord (flagPoint D.data (p.1, !p.2)) := by
  by_cases hs : (flagPoint D.data p).1 ∈ range D.cylinders
  · exact D.sigmaCylinderCoord_flagPoint_not_of_mem_range hs
  by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
  · simpa only [Bool.not_not] using (D.sigmaCylinderCoord_flagPoint_not_of_mem_range ht).symm
  · have h := D.attachmentPoint_tgt (e := p) (by rwa [serreGraph_src]) (by rwa [serreGraph_tgt])
    rw [serreGraph_tgt, serreGraph_src] at h
    rw [D.sigmaCylinderCoord_of_notMem_range hs, D.sigmaCylinderCoord_of_notMem_range ht, h]

/-- **The coordinates `(s, t)` on a trajectory domain.** The coordinates on the normalization
(`sigmaCylinderCoord`), descended to the glued curve (`sigmaCylinderCoord_flagPoint_not`). On a
cylinder they are the cylindrical coordinates given by `z = e^{2π(s + i t)}`, so that `s → -∞`
toward `x⁻` and `s → +∞` toward `x⁺`; on a tree of spheres they are constant, equal to the
coordinates of its point of attachment. They carry meaning on the punctured domain, where they are
continuous (`continuousOn_cylinderCoord`). -/
def cylinderCoord : GluedCurve D.data → ℝ × AddCircle (1 : ℝ) :=
  GluedCurve.lift D.data D.sigmaCylinderCoord fun f ↦ by
    simpa using D.sigmaCylinderCoord_flagPoint_not (f, false)

/-- The coordinates at the class of a point of the normalization. -/
@[simp]
theorem cylinderCoord_mk (x : Σ _ : D.V, OnePoint ℂ) :
    D.cylinderCoord (Quotient.mk _ x) = D.sigmaCylinderCoord x :=
  GluedCurve.lift_mk _ _ _ x

/-- **The coordinates on a cylinder.** At the class of a point `z ∈ ℂ` of a cylinder, the
coordinates are the cylindrical coordinates of `z`, given by `z = e^{2π(s + i t)}` for `z ≠ 0`. -/
theorem cylinderCoord_mk_cylinders (i : Fin (D.length + 1)) (z : ℂ) :
    D.cylinderCoord (Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩) =
      Complex.cylinderCoord z := by
  simp

/-- **The coordinates on a tree of spheres.** At every point of a component `v` that is not a
cylinder, the coordinates are those of the point of attachment of `v` on its attached cylinder. -/
theorem cylinderCoord_mk_of_notMem_range {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) :
    D.cylinderCoord (Quotient.mk _ ⟨v, z⟩) =
      D.cylinderCoord (Quotient.mk _ ⟨D.attachedCylinder v, D.attachmentPoint v⟩) := by
  rw [cylinderCoord_mk, cylinderCoord_mk, D.sigmaCylinderCoord_of_notMem_range hv,
    D.sigmaCylinderCoord_of_mem_range (D.attachedCylinder_mem_range v)]

/-- The coordinates on the normalization are continuous at every point whose class lies in the
punctured domain. -/
theorem continuousAt_sigmaCylinderCoord {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    ContinuousAt D.sigmaCylinderCoord x := by
  obtain ⟨v, z⟩ := x
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff]
  by_cases hv : v ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hv
    have hz := D.mk_mem_punctured_iff.1 hx i
    have hz' : z ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))ᶜ := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hz.1 (h ▸ rfl), fun h ↦ hz.2 (h ▸ rfl)⟩
    have h : (D.sigmaCylinderCoord ∘ Sigma.mk (D.cylinders i)) = OnePoint.cylinderCoord :=
      funext fun w ↦ D.sigmaCylinderCoord_of_mem_range (x := ⟨_, w⟩) ⟨i, rfl⟩
    rw [h, D.sigmaCylinderCoord_of_mem_range ⟨i, rfl⟩]
    exact OnePoint.continuousOn_cylinderCoord.continuousAt
      ((toFinite _).isClosed.isOpen_compl.mem_nhds hz')
  · have h : (D.sigmaCylinderCoord ∘ Sigma.mk v) =
        fun _ ↦ OnePoint.cylinderCoord (D.attachmentPoint v) :=
      funext fun w ↦ D.sigmaCylinderCoord_of_notMem_range (x := ⟨_, w⟩) hv
    rw [h, D.sigmaCylinderCoord_of_notMem_range hv]
    exact tendsto_const_nhds

/-- **The coordinates are continuous on the punctured domain.** -/
theorem continuousOn_cylinderCoord :
    ContinuousOn D.cylinderCoord (D.punctured : Set (GluedCurve D.data)) := by
  rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff D.punctured.isOpen]
  -- `Quotient.mk'` is `Quotient.mk` with the setoid found as an instance; core Lean states
  -- no lemma for this, so `cylinderCoord_mk` is matched up to unfolding it.
  exact fun x hx ↦ (D.continuousAt_sigmaCylinderCoord hx).continuousWithinAt.congr
    (fun y _ ↦ D.cylinderCoord_mk y) (D.cylinderCoord_mk x)

/-! ### Points of the punctured domain on the cylinders and on the trees -/

/-- **The point of a cylinder with coordinates `(s, t)`**: the class of
`e^{2π(s + i t)} = Complex.cylinderExp (s, t)` on the cylinder `i`, a point of the punctured
domain (`mk_coe_mem_punctured`). It is `1`-periodic in `t` (`cylinderPoint_add_one`) and its
coordinates are `(s, t)` (`cylinderCoord_cylinderPoint`). -/
def cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) : D.punctured :=
  ⟨Quotient.mk _ ⟨D.cylinders i,
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩,
    D.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩

theorem coe_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    (D.cylinderPoint i p : GluedCurve D.data) = Quotient.mk _ ⟨D.cylinders i,
      ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ :=
  (rfl)

/-- The point of a cylinder with coordinates `(s, t)` is `1`-periodic in `t`. -/
@[simp]
theorem cylinderPoint_add_one (i : Fin (D.length + 1)) (s t : ℝ) :
    D.cylinderPoint i (s, t + 1) = D.cylinderPoint i (s, t) := by
  ext1
  rw [coe_cylinderPoint, coe_cylinderPoint, AddCircle.coe_add_period]

/-- The points of a cylinder with coordinates `(s, 0)` and `(s, 1)` agree. -/
@[simp]
theorem cylinderPoint_one (i : Fin (D.length + 1)) (s : ℝ) :
    D.cylinderPoint i (s, 1) = D.cylinderPoint i (s, 0) := by
  simpa using D.cylinderPoint_add_one i s 0

/-- The point of a cylinder with coordinates `(s, t)` depends continuously on `(s, t)`. -/
@[fun_prop]
theorem continuous_cylinderPoint (i : Fin (D.length + 1)) : Continuous (D.cylinderPoint i) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp (OnePoint.continuous_coe.comp
    (Complex.continuous_cylinderExp.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)))))

/-- The coordinates of the point of a cylinder with coordinates `(s, t)` are `(s, t)`. -/
@[simp]
theorem cylinderCoord_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.cylinderCoord (D.cylinderPoint i p) = (p.1, (p.2 : AddCircle (1 : ℝ))) := by
  rw [coe_cylinderPoint, cylinderCoord_mk_cylinders, Complex.cylinderCoord_cylinderExp]

/-- **The point `z` of a component `v` that is not a cylinder**, a point of the punctured domain
(`mk_mem_punctured_of_notMem_range`). -/
def spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) : D.punctured :=
  ⟨Quotient.mk _ ⟨v, z⟩, D.mk_mem_punctured_of_notMem_range hv z⟩

theorem coe_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    (D.spherePoint hv z : GluedCurve D.data) = Quotient.mk _ ⟨v, z⟩ :=
  (rfl)

/-- The coordinates at the point `z` of a component `v` that is not a cylinder are those of the
point of attachment of `v`. -/
@[simp]
theorem cylinderCoord_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.cylinderCoord (D.spherePoint hv z) = OnePoint.cylinderCoord (D.attachmentPoint v) := by
  rw [coe_spherePoint, cylinderCoord_mk, D.sigmaCylinderCoord_of_notMem_range (x := ⟨v, z⟩) hv]

/-- The point `z` of a component that is not a cylinder depends continuously on `z`. -/
@[fun_prop]
theorem continuous_spherePoint {v : D.V} (hv : v ∉ range D.cylinders) :
    Continuous (D.spherePoint hv) :=
  (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : D.V ↦ OnePoint ℂ) (i := v))).subtype_mk
    fun z ↦ D.mk_mem_punctured_of_notMem_range hv z

/-! ### Curves read along the cylinders -/

/-- **The two sides of a node of the punctured domain are attached to the same cylinder.** If the
class of a flag point `p` lies in the punctured domain, the components of `p` and of the other flag
point `(p.1, !p.2)` of its node are attached to the same cylinder. Without the hypothesis this
fails at the nodes between consecutive cylinders, which join two different cylinders. -/
theorem attachedCylinder_flagPoint_not {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.attachedCylinder (flagPoint D.data (p.1, !p.2)).1 =
      D.attachedCylinder (flagPoint D.data p).1 := by
  by_cases hs : (flagPoint D.data p).1 ∈ range D.cylinders
  · by_cases ht : (flagPoint D.data (p.1, !p.2)).1 ∈ range D.cylinders
    · -- A node between two cylinders sits at the point `0` or `∞` of a cylinder.
      obtain ⟨i, hi⟩ := hs
      rcases D.snd_flagPoint_eq_zero_or_eq_infty (e := p) (by rw [serreGraph_src]; exact ⟨i, hi⟩)
        (by rwa [serreGraph_tgt]) with h | h
      · have hq : flagPoint D.data p = ⟨D.cylinders i, ((0 : ℂ) : OnePoint ℂ)⟩ :=
          Sigma.ext hi.symm (heq_of_eq h)
        exact (D.mk_cylinders_zero_notMem_punctured i (hq ▸ hp)).elim
      · have hq : flagPoint D.data p = ⟨D.cylinders i, ∞⟩ := Sigma.ext hi.symm (heq_of_eq h)
        exact (D.mk_cylinders_infty_notMem_punctured i (hq ▸ hp)).elim
    · have h := D.attachedCylinder_tgt_of_src_mem_range (e := p) (by rwa [serreGraph_src])
        (by rwa [serreGraph_tgt])
      rw [serreGraph_tgt, serreGraph_src] at h
      rw [h, D.attachedCylinder_eq_self_iff.2 hs]
  · have h := D.attachedCylinder_tgt (e := p) (by rwa [serreGraph_src])
    rwa [serreGraph_tgt, serreGraph_src] at h

/-- The two sides of a node of the punctured domain are attached to the cylinder of the same
index. -/
theorem attachedIndex_flagPoint_not {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.attachedIndex (flagPoint D.data (p.1, !p.2)).1 = D.attachedIndex (flagPoint D.data p).1 := by
  rw [attachedIndex_eq_iff, cylinders_attachedIndex, D.attachedCylinder_flagPoint_not hp]

variable {X : Type*}

/-- **A family of curves read along the cylinders, on the normalization.** Given one curve
`c i : ℝ → X` for each cylinder, the value at a point `x` is `c i s`, where `i` is the index of the
cylinder to which the component of `x` is attached and `s` is the first coordinate of
`sigmaCylinderCoord x`: on a cylinder, the coordinate `s` of `x`; on a tree of spheres, that of its
point of attachment. -/
def sigmaAlongCylinders (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) : X :=
  c (D.attachedIndex x.1) (D.sigmaCylinderCoord x).1

/-- The definition of a family of curves read along the cylinders, on the normalization. -/
theorem sigmaAlongCylinders_def (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) :
    D.sigmaAlongCylinders c x = c (D.attachedIndex x.1) (D.sigmaCylinderCoord x).1 :=
  (rfl)

/-- On the `i`-th cylinder, a family of curves read along the cylinders, on the normalization, is
the curve `c i` at the first cylindrical coordinate. -/
@[simp]
theorem sigmaAlongCylinders_cylinders (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    (z : OnePoint ℂ) :
    D.sigmaAlongCylinders c ⟨D.cylinders i, z⟩ = c i (OnePoint.cylinderCoord z).1 := by
  rw [sigmaAlongCylinders_def, attachedIndex_cylinders, sigmaCylinderCoord_cylinders]

/-- On a component that is not a cylinder, a family of curves read along the cylinders, on the
normalization, is the curve of its attached cylinder at the first cylindrical coordinate of its
point of attachment. -/
theorem sigmaAlongCylinders_of_notMem_range (c : Fin (D.length + 1) → ℝ → X)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : x.1 ∉ range D.cylinders) :
    D.sigmaAlongCylinders c x =
      c (D.attachedIndex x.1) (OnePoint.cylinderCoord (D.attachmentPoint x.1)).1 := by
  rw [sigmaAlongCylinders_def, D.sigmaCylinderCoord_of_notMem_range hx]

/-- A family of curves read along the cylinders takes the same value at the two flag points of a
node of the punctured domain. -/
theorem sigmaAlongCylinders_flagPoint_not (c : Fin (D.length + 1) → ℝ → X) {p : D.Flag × Bool}
    (hp : Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured) :
    D.sigmaAlongCylinders c (flagPoint D.data p) =
      D.sigmaAlongCylinders c (flagPoint D.data (p.1, !p.2)) := by
  rw [sigmaAlongCylinders_def, sigmaAlongCylinders_def, D.attachedIndex_flagPoint_not hp,
    D.sigmaCylinderCoord_flagPoint_not p]

open Classical in
/-- **A family of curves read along the cylinders.** Given one curve `c i : ℝ → X` for each
cylinder, the map on the glued curve whose value at a point of the punctured domain is `c i s`,
where `i` is the index of the cylinder on which the point lies or to which its tree of spheres is
attached, and `s` is the first coordinate of `cylinderCoord` there (`alongCylinders_mk_eq`). It is
continuous on the punctured domain when every `c i` is (`continuousOn_alongCylinders`). Off the
punctured domain, at the marks and at the nodes between consecutive cylinders, its value is
`c 0 0` (`alongCylinders_of_notMem_punctured`). -/
def alongCylinders (c : Fin (D.length + 1) → ℝ → X) : GluedCurve D.data → X :=
  GluedCurve.lift D.data
    (fun x ↦ if Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured then
      D.sigmaAlongCylinders c x else c 0 0) fun f ↦ by
    suffices h : ∀ p : D.Flag × Bool,
        (if Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data p) ∈ D.punctured then
          D.sigmaAlongCylinders c (flagPoint D.data p) else c 0 0) =
        (if Quotient.mk (gluedRelSetoid D.data) (flagPoint D.data (p.1, !p.2)) ∈ D.punctured then
          D.sigmaAlongCylinders c (flagPoint D.data (p.1, !p.2)) else c 0 0) by
      simpa using h (f, false)
    intro p
    rw [mk_eq_mk_flagPoint_iff.2 (.inr rfl)]
    split_ifs with hp
    exacts [D.sigmaAlongCylinders_flagPoint_not c hp, rfl]

open Classical in
/-- A family of curves read along the cylinders, at the class of a point of the normalization. -/
theorem alongCylinders_mk (c : Fin (D.length + 1) → ℝ → X) (x : Σ _ : D.V, OnePoint ℂ) :
    D.alongCylinders c (Quotient.mk _ x) =
      if Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured then D.sigmaAlongCylinders c x
      else c 0 0 :=
  GluedCurve.lift_mk _ _ _ x

/-- On the punctured domain, a family of curves read along the cylinders is given by its value on
the normalization. -/
@[simp]
theorem alongCylinders_mk_of_mem_punctured (c : Fin (D.length + 1) → ℝ → X)
    {x : Σ _ : D.V, OnePoint ℂ} (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D.alongCylinders c (Quotient.mk _ x) = D.sigmaAlongCylinders c x := by
  rw [alongCylinders_mk, ite_eq_left hx]

/-- **A family of curves read along the cylinders, on the punctured domain.** At the class of a
point `x` in the punctured domain, its value is `c i s`, with `i` the index of the cylinder to
which the component of `x` is attached and `s` the first coordinate of `cylinderCoord`. -/
theorem alongCylinders_mk_eq (c : Fin (D.length + 1) → ℝ → X) {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    D.alongCylinders c (Quotient.mk _ x) =
      c (D.attachedIndex x.1) (D.cylinderCoord (Quotient.mk _ x)).1 := by
  rw [D.alongCylinders_mk_of_mem_punctured c hx, sigmaAlongCylinders_def, cylinderCoord_mk]

/-- Off the punctured domain, a family of curves read along the cylinders takes the value
`c 0 0`. -/
@[simp]
theorem alongCylinders_of_notMem_punctured (c : Fin (D.length + 1) → ℝ → X)
    {y : GluedCurve D.data} (hy : y ∉ D.punctured) : D.alongCylinders c y = c 0 0 := by
  induction y using Quotient.inductionOn with
  | h x => rw [alongCylinders_mk, ite_eq_right hy]

/-- **A family of curves read along the cylinders, on a cylinder.** At the class of a point
`z ≠ 0` of the `i`-th cylinder, its value is `c i s`, with `s` the first cylindrical coordinate of
`z`, given by `z = e^{2π(s + i t)}`. -/
theorem alongCylinders_mk_cylinders (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    {z : ℂ} (hz : z ≠ 0) :
    D.alongCylinders c (Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩) =
      c i (Complex.cylinderCoord z).1 := by
  rw [D.alongCylinders_mk_eq c (D.mk_coe_mem_punctured _ hz), attachedIndex_cylinders,
    cylinderCoord_mk_cylinders]

/-- **A family of curves read along the cylinders, on a tree of spheres.** At every point of a
component `v` that is not a cylinder, its value is that at the point of attachment of `v` on its
attached cylinder. -/
theorem alongCylinders_mk_of_notMem_range (c : Fin (D.length + 1) → ℝ → X) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.alongCylinders c (Quotient.mk _ ⟨v, z⟩) =
      D.alongCylinders c (Quotient.mk _ ⟨D.attachedCylinder v, D.attachmentPoint v⟩) := by
  obtain ⟨w, hw, hwv⟩ := D.exists_attachmentPoint_eq_coe hv
  have hm := D.mk_coe_mem_punctured (D.attachedCylinder v) hw
  rw [← hwv] at hm
  rw [D.alongCylinders_mk_eq c (D.mk_mem_punctured_of_notMem_range hv z),
    D.alongCylinders_mk_eq c hm, D.cylinderCoord_mk_of_notMem_range hv,
    ← cylinders_attachedIndex, attachedIndex_cylinders]

/-- At the point with coordinates `(s, t)` of the cylinder `i`, a family of curves read along the
cylinders takes the value `c i s`. -/
@[simp]
theorem alongCylinders_cylinderPoint (c : Fin (D.length + 1) → ℝ → X) (i : Fin (D.length + 1))
    (p : ℝ × ℝ) : D.alongCylinders c (D.cylinderPoint i p) = c i p.1 := by
  rw [coe_cylinderPoint, D.alongCylinders_mk_cylinders c i (Complex.cylinderExp_ne_zero _),
    Complex.cylinderCoord_cylinderExp]

/-- At the point `z` of a component `v` that is not a cylinder, a family of curves read along the
cylinders takes the value of the curve of the cylinder to which `v` is attached, at the first
cylindrical coordinate of the point of attachment of `v`. -/
@[simp]
theorem alongCylinders_spherePoint (c : Fin (D.length + 1) → ℝ → X) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    D.alongCylinders c (D.spherePoint hv z) =
      c (D.attachedIndex v) (OnePoint.cylinderCoord (D.attachmentPoint v)).1 := by
  rw [coe_spherePoint, D.alongCylinders_mk_of_mem_punctured c
      (D.mk_mem_punctured_of_notMem_range hv z),
    D.sigmaAlongCylinders_of_notMem_range c (x := ⟨v, z⟩) hv]

/-- A family of continuous curves read along the cylinders is continuous, on the normalization, at
every point whose class lies in the punctured domain. -/
theorem continuousAt_sigmaAlongCylinders [TopologicalSpace X] {c : Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous (c i)) {x : Σ _ : D.V, OnePoint ℂ}
    (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured) :
    ContinuousAt (D.sigmaAlongCylinders c) x := by
  have h := D.continuousAt_sigmaCylinderCoord hx
  obtain ⟨v, z⟩ := x
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff] at h ⊢
  -- On the component `v`, the index of the attached cylinder is constant.
  have he : D.sigmaAlongCylinders c ∘ Sigma.mk v =
      c (D.attachedIndex v) ∘ Prod.fst ∘ (D.sigmaCylinderCoord ∘ Sigma.mk v) :=
    funext fun w ↦ D.sigmaAlongCylinders_def c ⟨v, w⟩
  rw [he]
  exact ((hc _).tendsto _).comp ((continuous_fst.tendsto _).comp h)

/-- **A family of continuous curves read along the cylinders is continuous on the punctured
domain.** -/
theorem continuousOn_alongCylinders [TopologicalSpace X] {c : Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous (c i)) :
    ContinuousOn (D.alongCylinders c) (D.punctured : Set (GluedCurve D.data)) := by
  rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff D.punctured.isOpen]
  -- `Quotient.mk'` is `Quotient.mk` with the setoid found as an instance; core Lean states
  -- no lemma for this, so `alongCylinders_mk_of_mem_punctured` is matched up to unfolding it.
  exact fun x hx ↦ (D.continuousAt_sigmaAlongCylinders hc hx).continuousWithinAt.congr
    (fun y hy ↦ D.alongCylinders_mk_of_mem_punctured c hy)
    (D.alongCylinders_mk_of_mem_punctured c hx)
end TrajectoryDomain

end SymplecticGeometry.Floer

end
