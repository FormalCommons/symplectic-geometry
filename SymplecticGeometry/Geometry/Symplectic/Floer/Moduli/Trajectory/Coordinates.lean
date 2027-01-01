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
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import SymplecticGeometry.Topology.Instances.AddCircle.Lift
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderLog
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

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
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderLift`: for one map `u i : ℝ × ℝ → X` of
  period one in `t` per cylinder, the map on the punctured domain that sends the point of
  coordinates `(s, t)` of the cylinder `i` to `u i (s, t)`.
* `TrajectoryDomain.IsAttachmentLift`: points of the plane that lift the shifted coordinates of
  the attachment points of a sequence of components and converge.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.sigmaCylinderCoord_flagPoint_not`: the coordinates
  take the same value at the two points of every node.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_mk_of_notMem_range`: the coordinates on
  a cylinder, and on a component that is not a cylinder.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_cylinderCoord` and
  `SymplecticGeometry.Floer.TrajectoryDomain.continuous_cylinderCoord`: the coordinates are
  continuous on the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_cylinderPoint`: the point
  `cylinderPoint i (s, t)` has the coordinates `(s, t)`.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_contDiffAt_cylinderPoint_eq`: near a finite
  nonzero point of a cylinder, the point is `cylinderPoint i (ψ z)` for a smooth `ψ`.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderCoord_spherePoint`: a point of a tree of
  spheres has the coordinates of its point of attachment.
* `SymplecticGeometry.Floer.TrajectoryDomain.exists_cylinderPoint_eq_or_exists_spherePoint_eq`:
  every point of the punctured domain is a `cylinderPoint` or a `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.spherePoint_flagPoint_parentDart_of_parent_eq_some`:
  the point of a component at its node toward its parent and the point of the parent toward it
  are one point of the punctured domain.
* `TrajectoryDomain.exists_parent_eq_none_of_cylinderPoint_mem_nodeSet`: a node at a point of a
  cylinder is where a component without parent is attached, at the coordinates of that point.
* `TrajectoryDomain.eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none`: two roots on the
  cylinder of the same index whose points of attachment have the same coordinates are equal.
* `TrajectoryDomain.injective_of_cylinderCoord_attachmentPoint_eq`: pairwise distinct roots on one
  cylinder, attached at the shifted coordinates `(c + (y l).1, (y l).2)`, have distinct `y l`.
* `TrajectoryDomain.exists_injective_tendsto_lift_of_parent_eq_none`: for sequences of such roots
  whose shifted coordinates converge, the points `y l` can be chosen in `ℝ × ℝ` so that they
  converge too, as lifts in the sense of `TrajectoryDomain.IsAttachmentLift`.
* `TrajectoryDomain.exists_isAttachmentLift_of_tendsto`: attachment points whose shifted
  coordinates converge have such lifts; conversely,
  `TrajectoryDomain.IsAttachmentLift.tendsto_cylinderCoord_fst_sub` and
  `TrajectoryDomain.IsAttachmentLift.tendsto_cylinderCoord_snd`: along such lifts the shifted
  coordinates of the attachment points converge.
* `SymplecticGeometry.Floer.TrajectoryDomain.joined_spherePoint_cylinderPoint`: in the punctured
  domain, every point of a component that is not a cylinder is joined by a path to every point
  of the cylinder to which it is attached, through the components of the dual tree between them.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_eq`,
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_cylinders` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_mk_of_notMem_range`: the values of a
  family of curves read along the cylinders on the punctured domain, on a cylinder, and on a tree
  of spheres.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_spherePoint`: the same values at
  `cylinderPoint i (s, t)` and at `spherePoint`.
* `SymplecticGeometry.Floer.TrajectoryDomain.alongCylinders_eq_apply`: at every point, the value
  of a family of curves read along the cylinders is `c i s` for an index `i` and a time `s` that
  do not depend on the family; and
  `SymplecticGeometry.Floer.TrajectoryDomain.apply_alongCylinders`: a function of such a family is
  the family of its values read along the cylinders.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuousOn_alongCylinders`: a family of continuous
  curves read along the cylinders is continuous on the punctured domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.continuous_prod_punctured`: for a locally compact
  space `Y`, a map on `Y × C°` is continuous when it is continuous in `y` and the coordinates of
  each cylinder, and in `y` and the point of each component that is not a cylinder; and
  `SymplecticGeometry.Floer.TrajectoryDomain.continuous_prod_alongCylinders`, the same for a
  family of curves read along the cylinders that depends on a parameter.
* `SymplecticGeometry.Floer.TrajectoryDomain.cylinderLift_cylinderPoint`,
  `SymplecticGeometry.Floer.TrajectoryDomain.cylinderLift_spherePoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.continuous_cylinderLift`: the map from maps on the
  cylinders reads as `u i` on the cylinder `i`, is constant on each component that is not a
  cylinder, with the value of `u` at its point of attachment, and is continuous when every `u i`
  is.
* `SymplecticGeometry.Floer.TrajectoryDomain.contMDiffAt_of_contMDiff_cylinderPoint` and
  `SymplecticGeometry.Floer.TrajectoryDomain.contMDiffOn_of_contMDiff_cylinderPoint`: a map on the
  punctured domain that is `C^n` in the coordinates of every cylinder and in the point of every
  other component is `C^n`, read on the normalization, at every point whose class lies in the
  punctured domain.

## Implementation notes

The points `cylinderPoint` and `spherePoint` are kept as they are by `simp`: the lemmas about
them, such as `cylinderCoord_cylinderPoint`, are stated on them, so `coe_cylinderPoint` and
`coe_spherePoint`, which give their values in the glued curve, are not simp lemmas. The maps into
the punctured domain of a clutching that restrict a map of glued curves, in
`Trajectory/Concat.lean` and `Trajectory/AttachTree/Basic.lean`, are not points of this kind: their
`coe_*` lemmas are simp lemmas.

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

/-- The coordinates, as a function on the punctured domain, are continuous. -/
theorem continuous_cylinderCoord : Continuous fun z : D.punctured ↦ D.cylinderCoord z :=
  continuousOn_iff_continuous_domRestrict.1 D.continuousOn_cylinderCoord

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

/-- **Smooth coordinates `(s, t)` near a point of a cylinder.** Near a finite nonzero point `z₀`
of the sphere of the cylinder `i`, the point `z` of that sphere is `cylinderPoint i (ψ z)` for a
map `ψ : ℂ → ℝ × ℝ` that is `C^n` at `z₀` as a real map. -/
theorem exists_contDiffAt_cylinderPoint_eq (i : Fin (D.length + 1)) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    {n : WithTop ℕ∞} : ∃ ψ : ℂ → ℝ × ℝ, ContDiffAt ℝ n ψ z₀ ∧ ∀ᶠ z in nhds z₀,
      (D.cylinderPoint i (ψ z) : GluedCurve D.data) =
        Quotient.mk _ ⟨D.cylinders i, (z : OnePoint ℂ)⟩ := by
  obtain ⟨ψ, hψ, hψeq⟩ := Complex.exists_contDiffAt_cylinderExp_mk_eq hz₀ (n := n)
  refine ⟨ψ, hψ, hψeq.mono fun z hz ↦ ?_⟩
  rw [coe_cylinderPoint, hz]

/-- The coordinates of the point of a cylinder with coordinates `(s, t)` are `(s, t)`. -/
@[simp]
theorem cylinderCoord_cylinderPoint (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.cylinderCoord (D.cylinderPoint i p) = (p.1, (p.2 : AddCircle (1 : ℝ))) := by
  rw [coe_cylinderPoint, cylinderCoord_mk_cylinders, Complex.cylinderCoord_cylinderExp]

/-- Two points of a cylinder agree exactly when their coordinates `s` agree and their coordinates
`t` agree modulo `1`. -/
theorem cylinderPoint_eq_cylinderPoint_iff {i : Fin (D.length + 1)} {p p' : ℝ × ℝ} :
    D.cylinderPoint i p = D.cylinderPoint i p' ↔
      p.1 = p'.1 ∧ (p.2 : AddCircle (1 : ℝ)) = p'.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg D.cylinderCoord (congrArg Subtype.val h)
  · ext1
    rw [coe_cylinderPoint, coe_cylinderPoint, h.1, h.2]

/-- **Every point of the punctured domain on a cylinder has coordinates.** A point `z` of the
cylinder `i` whose class lies in the punctured domain is `cylinderPoint i (s, t)` for some
`(s, t)`. -/
theorem exists_cylinderPoint_eq {i : Fin (D.length + 1)} {z : OnePoint ℂ}
    (hz : Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, z⟩ ∈ D.punctured) :
    ∃ p, D.cylinderPoint i p = ⟨_, hz⟩ := by
  have h := D.mk_mem_punctured_iff.1 hz i
  obtain ⟨t, ht⟩ := OnePoint.exists_eq_coe_cylinderExp (fun h0 ↦ h.1 (congrArg _ h0))
    (fun h0 ↦ h.2 (congrArg _ h0))
  exact ⟨((OnePoint.cylinderCoord z).1, t), Subtype.ext (by rw [coe_cylinderPoint, ← ht])⟩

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

/-- **The node between a component and its parent.** If `u` is the parent of `v`, the point of `v`
at its node toward `u` (the flag point of `D.parentDart v`) and the point of `u` toward `v` are
the same point of the punctured domain. -/
theorem spherePoint_flagPoint_parentDart_of_parent_eq_some {v u : {v // v ∉ range D.cylinders}}
    (h : D.parent v = some u) :
    D.spherePoint v.property (flagPoint D.data (D.parentDart v)).2 =
      D.spherePoint u.property (D.flagPointToward u.val v.val) := by
  have hglue := mk_src_flagPoint_eq_mk_tgt_flagPoint_rev (D.parentDart v)
  rw [src_parentDart] at hglue
  refine Subtype.ext ?_
  rw [coe_spherePoint, coe_spherePoint, hglue, flagPoint_rev_parentDart_of_parent_eq_some h,
    parent_eq_some_iff.1 h]

/-- **The node of a root.** If a component `v` that is not a cylinder has no parent, the point of
`v` at its node toward its cylinder is the point `cylinderPoint (attachedIndex v) p` of that
cylinder, for any `p` whose coordinates, with `t` read modulo `1`, are those of the attachment
point of `v`. -/
theorem spherePoint_flagPoint_parentDart_of_parent_eq_none {v : {v // v ∉ range D.cylinders}}
    (h : D.parent v = none) {p : ℝ × ℝ}
    (hp : OnePoint.cylinderCoord (D.attachmentPoint v) = (p.1, (p.2 : AddCircle (1 : ℝ)))) :
    D.spherePoint v.property (flagPoint D.data (D.parentDart v)).2 =
      D.cylinderPoint (D.attachedIndex v) p := by
  -- The node glues the flag point of the branch on `v` to a point of the cylinder.
  have hglue := mk_src_flagPoint_eq_mk_tgt_flagPoint_rev (D.parentDart v)
  rw [src_parentDart, parent_eq_none_iff.1 h, ← cylinders_attachedIndex] at hglue
  have hmem : Quotient.mk (gluedRelSetoid D.data)
      ⟨D.cylinders (D.attachedIndex v),
        (flagPoint D.data ((serreGraph D.data).rev (D.parentDart v))).2⟩ ∈ D.punctured := by
    rw [← hglue]
    exact D.mk_mem_punctured_of_notMem_range v.property _
  obtain ⟨p', hp'⟩ := D.exists_cylinderPoint_eq hmem
  have heq : D.spherePoint v.property (flagPoint D.data (D.parentDart v)).2 =
      D.cylinderPoint (D.attachedIndex v) p' :=
    Subtype.ext (by rw [coe_spherePoint, hp', hglue])
  -- The two points of the cylinder have the same coordinates.
  have hc := congrArg (fun z : D.punctured ↦ D.cylinderCoord z) heq
  simp only [cylinderCoord_spherePoint, cylinderCoord_cylinderPoint, hp, Prod.mk.injEq] at hc
  rw [heq, cylinderPoint_eq_cylinderPoint_iff]
  exact ⟨hc.1.symm, hc.2.symm⟩

/-- **A node on a cylinder is the node of a root.** If the point `cylinderPoint i p` is a node of
the domain, then it is the node of a component `v` without parent that is attached to the
cylinder `i` at a point with the coordinates of `p`, with `t` read modulo `1`. -/
theorem exists_parent_eq_none_of_cylinderPoint_mem_nodeSet {i : Fin (D.length + 1)}
    {p : ℝ × ℝ} (h : (D.cylinderPoint i p : GluedCurve D.data) ∈ nodeSet D.data) :
    ∃ v : {v // v ∉ range D.cylinders}, D.parent v = none ∧ D.attachedIndex v = i ∧
      OnePoint.cylinderCoord (D.attachmentPoint v) = (p.1, (p.2 : AddCircle (1 : ℝ))) := by
  rw [coe_cylinderPoint, mk_mem_nodeSet_iff, mk_mem_flagPointSet_iff] at h
  obtain ⟨e, hs, he⟩ := h
  -- The other side of the node is not a cylinder: a node between cylinders sits at `0` or `∞`.
  have ht : (serreGraph D.data).tgt e ∉ range D.cylinders := fun ht ↦ by
    have h0 := D.snd_flagPoint_eq_zero_or_eq_infty (e := e) ⟨i, hs.symm⟩ ht
    rw [he] at h0
    exact h0.elim (fun h0 ↦ Complex.cylinderExp_ne_zero _ (OnePoint.coe_injective h0))
      (OnePoint.coe_ne_infty _)
  have hc := D.attachedCylinder_tgt_of_src_mem_range ⟨i, hs.symm⟩ ht
  refine ⟨⟨_, ht⟩, parent_eq_none_iff_exists.2 ⟨(serreGraph D.data).rev e, ?_, ?_⟩,
    D.attachedIndex_eq_iff.2 (hc.trans hs), ?_⟩
  · rw [SerreGraph.src_rev]
  · rw [SerreGraph.tgt_rev, hc]
  · rw [D.attachmentPoint_tgt_of_src_mem_range ⟨i, hs.symm⟩ ht, he, OnePoint.cylinderCoord_coe,
      Complex.cylinderCoord_cylinderExp]

/-- **Distinct roots have distinct cylinder coordinates.** Two components without parent,
attached to the cylinder of the same index at points with the same cylinder coordinates, are
equal. -/
theorem eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none
    {v₁ v₂ : {v // v ∉ range D.cylinders}} (h₁ : D.parent v₁ = none) (h₂ : D.parent v₂ = none)
    (hi : D.attachedIndex v₁ = D.attachedIndex v₂)
    (h : OnePoint.cylinderCoord (D.attachmentPoint v₁) =
      OnePoint.cylinderCoord (D.attachmentPoint v₂)) : v₁ = v₂ := by
  obtain ⟨z₁, hz₁, hv₁⟩ := D.exists_attachmentPoint_eq_coe v₁.property
  obtain ⟨z₂, hz₂, hv₂⟩ := D.exists_attachmentPoint_eq_coe v₂.property
  rw [hv₁, hv₂, OnePoint.cylinderCoord_coe, OnePoint.cylinderCoord_coe] at h
  refine D.eq_of_attachmentPoint_eq_of_parent_eq_none h₁ h₂ hi ?_
  rw [hv₁, hv₂, Complex.cylinderCoord_injOn hz₁ hz₂ h]

/-- **Distinct roots on one cylinder are attached at points with distinct coordinates.** Let
pairwise distinct components `a l` without a parent be attached to the cylinder `i` at points
with the cylinder coordinates `(c + (y l).1, t)`, where `t` is the class of `(y l).2`. Then the
points `y l` are pairwise distinct. -/
theorem injective_of_cylinderCoord_attachmentPoint_eq
    {κ : Type*} {a : κ → {v // v ∉ range D.cylinders}} (ha : Function.Injective a)
    (hpar : ∀ l, D.parent (a l) = none) {i : Fin (D.length + 1)}
    (hidx : ∀ l, D.attachedIndex (a l) = i) {c : ℝ} {y : κ → ℝ × ℝ}
    (hy : ∀ l, OnePoint.cylinderCoord (D.attachmentPoint (a l)) =
      (c + (y l).1, ((y l).2 : AddCircle (1 : ℝ)))) :
    Function.Injective y := fun l l' h ↦
  ha (D.eq_of_cylinderCoord_attachmentPoint_eq_of_parent_eq_none (hpar l) (hpar l')
    (by rw [hidx, hidx]) (by rw [hy, hy, h]))

open Filter Topology in
/-- `IsAttachmentLift D w c z y`: the points `y ν` of the plane lift the attachment points of the
vertices `w ν` of the domains `D ν`, shifted by `c ν`: in cylinder coordinates, the attachment
point of `w ν` is `(c ν + (y ν).1, (y ν).2)`, the second coordinate read on the circle; and the
lifts `y ν` tend to `z`. -/
structure IsAttachmentLift (D : ℕ → TrajectoryDomain) (w : ∀ ν, {v // v ∉ range (D ν).cylinders})
    (c : ℕ → ℝ) (z : ℝ × ℝ) (y : ℕ → ℝ × ℝ) : Prop where
  /-- The lifts tend to `z`. -/
  tendsto : Tendsto y atTop (𝓝 z)
  /-- The lifts give the shifted attachment points in cylinder coordinates. -/
  cylinderCoord_eq (ν : ℕ) : OnePoint.cylinderCoord ((D ν).attachmentPoint (w ν)) =
    (c ν + (y ν).1, ((y ν).2 : AddCircle (1 : ℝ)))

/-- Lifts of attachment points restrict to lifts along a subsequence. -/
theorem IsAttachmentLift.comp_strictMono {D : ℕ → TrajectoryDomain}
    {w : ∀ ν, {v // v ∉ range (D ν).cylinders}} {c : ℕ → ℝ} {z : ℝ × ℝ} {y : ℕ → ℝ × ℝ}
    (h : IsAttachmentLift D w c z y) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    IsAttachmentLift (fun ν ↦ D (χ ν)) (fun ν ↦ w (χ ν)) (fun ν ↦ c (χ ν)) z (fun ν ↦ y (χ ν)) :=
  ⟨h.tendsto.comp hχ.tendsto_atTop, fun ν ↦ h.cylinderCoord_eq (χ ν)⟩

open Filter Topology in
/-- Along lifts of attachment points tending to `z`, the first cylinder coordinate of the
attachment point of `w ν`, shifted by `c ν`, tends to `z.1`. -/
theorem IsAttachmentLift.tendsto_cylinderCoord_fst_sub {D : ℕ → TrajectoryDomain}
    {w : ∀ ν, {v // v ∉ range (D ν).cylinders}} {c : ℕ → ℝ} {z : ℝ × ℝ} {y : ℕ → ℝ × ℝ}
    (h : IsAttachmentLift D w c z y) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((D ν).attachmentPoint (w ν))).1 - c ν) atTop
      (𝓝 z.1) := by
  simpa only [h.cylinderCoord_eq, add_sub_cancel_left] using h.tendsto.fst_nhds

open Filter Topology in
/-- Along lifts of attachment points tending to `z`, the second cylinder coordinate of the
attachment point of `w ν` tends to the class of `z.2` on the circle. -/
theorem IsAttachmentLift.tendsto_cylinderCoord_snd {D : ℕ → TrajectoryDomain}
    {w : ∀ ν, {v // v ∉ range (D ν).cylinders}} {c : ℕ → ℝ} {z : ℝ × ℝ} {y : ℕ → ℝ × ℝ}
    (h : IsAttachmentLift D w c z y) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((D ν).attachmentPoint (w ν))).2) atTop
      (𝓝 (z.2 : AddCircle (1 : ℝ))) := by
  refine (((AddCircle.continuous_mk' 1).tendsto z.2).comp h.tendsto.snd_nhds).congr fun ν ↦ ?_
  rw [Function.comp_apply, QuotientAddGroup.mk'_apply, h.cylinderCoord_eq]

open Filter Topology in
/-- **Lifts of attachment points from the convergence of their coordinates.** If the first
cylinder coordinate of the attachment point of `w ν`, shifted by `c ν`, tends to `z.1`, and the
second tends to the class of `z.2` on the circle, then these attachment points have lifts that
tend to `z`. This is the converse of `IsAttachmentLift.tendsto_cylinderCoord_fst_sub` and
`IsAttachmentLift.tendsto_cylinderCoord_snd`. -/
theorem exists_isAttachmentLift_of_tendsto {D : ℕ → TrajectoryDomain}
    {w : ∀ ν, {v // v ∉ range (D ν).cylinders}} {c : ℕ → ℝ} {z : ℝ × ℝ}
    (hs : Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((D ν).attachmentPoint (w ν))).1 - c ν) atTop
      (𝓝 z.1))
    (ht : Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((D ν).attachmentPoint (w ν))).2) atTop
      (𝓝 (z.2 : AddCircle (1 : ℝ)))) :
    ∃ y, IsAttachmentLift D w c z y :=
  let ⟨y, hy, hlim⟩ := AddCircle.exists_eq_add_coe_tendsto_of_tendsto hs ht
  ⟨y, hlim, hy⟩

/-- Lifts of attachment points tending to `z`, translated by `z' - z`, are lifts of the same
attachment points tending to `z'`, when `z'` has the first coordinate of `z` and a second
coordinate with the same class on the circle. -/
theorem IsAttachmentLift.add_sub {D : ℕ → TrajectoryDomain}
    {w : ∀ ν, {v // v ∉ range (D ν).cylinders}} {c : ℕ → ℝ} {z : ℝ × ℝ} {y : ℕ → ℝ × ℝ}
    {z' : ℝ × ℝ} (h : IsAttachmentLift D w c z y) (h₁ : z'.1 = z.1)
    (h₂ : (z'.2 : AddCircle (1 : ℝ)) = z.2) :
    IsAttachmentLift D w c z' (fun ν ↦ y ν + (z' - z)) where
  tendsto := by simpa using h.tendsto.add_const (z' - z)
  cylinderCoord_eq ν := by simp [h.cylinderCoord_eq ν, h₁, h₂]

open Filter Topology in
/-- **Lifts of the shifted attachment points of distinct roots.** Let `v a k`, for `a` in a type
`s`, be components of trajectory domains `D k` without a parent, pairwise distinct for each `k`,
all attached to the cylinder `j k`, at points whose coordinates `(s_{a,k}, t_{a,k})` satisfy
`s_{a,k} - τ k → s₀` and `t_{a,k} → t₀`, and let `t₁ ∈ ℝ` be a lift of `t₀`. Then there are
points `y a k ∈ ℝ × ℝ`, pairwise distinct for every `k`, with
`(s_{a,k}, t_{a,k}) = (τ k + (y a k).1, (y a k).2)`, that tend to `(s₀, t₁)`. -/
theorem exists_injective_tendsto_lift_of_parent_eq_none {D : ℕ → TrajectoryDomain} {s : Type*}
    {v : s → ∀ k, {v // v ∉ range (D k).cylinders}} (hv : ∀ k, Function.Injective (v · k))
    (hroot : ∀ a k, (D k).parent (v a k) = none) {j : ∀ k, Fin ((D k).length + 1)}
    (hj : ∀ a k, (D k).attachedIndex (v a k) = j k) {τ : ℕ → ℝ} {s₀ : ℝ}
    {t₀ : AddCircle (1 : ℝ)}
    (hs₀ : ∀ a, Tendsto (fun k ↦ (OnePoint.cylinderCoord ((D k).attachmentPoint (v a k))).1 - τ k)
      atTop (𝓝 s₀))
    (ht₀ : ∀ a, Tendsto (fun k ↦ (OnePoint.cylinderCoord ((D k).attachmentPoint (v a k))).2)
      atTop (𝓝 t₀))
    {t₁ : ℝ} (ht₁ : (t₁ : AddCircle (1 : ℝ)) = t₀) :
    ∃ y : s → ℕ → ℝ × ℝ, (∀ a, IsAttachmentLift D (v a) τ (s₀, t₁) (y a)) ∧
      ∀ k, Function.Injective (y · k) := by
  choose y hy using fun a ↦
    exists_isAttachmentLift_of_tendsto (w := v a) (z := (s₀, t₁)) (hs₀ a) (ht₁ ▸ ht₀ a)
  exact ⟨y, hy, fun k ↦ (D k).injective_of_cylinderCoord_attachmentPoint_eq
    (hv k) (hroot · k) (hj · k) fun a ↦ (hy a).cylinderCoord_eq k⟩

/-- **A tree of spheres is joined to its cylinder in the punctured domain.** For a component `v`
that is not a cylinder, every point of `v` is joined by a path in the punctured domain to every
point `cylinderPoint (attachedIndex v) p` of the cylinder to which `v` is attached. -/
theorem joined_spherePoint_cylinderPoint {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) (p : ℝ × ℝ) :
    Joined (D.spherePoint hv z) (D.cylinderPoint (D.attachedIndex v) p) := by
  -- Induction on the distance to the attached cylinder, which drops by one from a component to
  -- its parent (`dist_of_parent_eq_some`).
  obtain ⟨n, hn⟩ : ∃ n, (serreGraph D.data).dist v (D.attachedCylinder v) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v z with
  | _ n ih =>
  -- The branch `e` from `v` towards its cylinder, and its node.
  set e := D.parentDart ⟨v, hv⟩
  -- Inside `v`, the point `z` is joined to the flag point of `e`.
  have hz : Joined (D.spherePoint hv z) (D.spherePoint hv (flagPoint D.data e).2) :=
    (PathConnectedSpace.joined z _).map (D.continuous_spherePoint hv)
  refine hz.trans ?_
  cases hpar : D.parent ⟨v, hv⟩ with
  | none =>
    -- The branch `e` reaches the cylinder: the node is a point of the cylinder.
    obtain ⟨t, ht⟩ :=
      QuotientAddGroup.mk_surjective (OnePoint.cylinderCoord (D.attachmentPoint v)).2
    rw [D.spherePoint_flagPoint_parentDart_of_parent_eq_none (v := ⟨v, hv⟩) hpar
      (p := (_, t)) (Prod.ext rfl ht.symm)]
    exact (PathConnectedSpace.joined _ p).map (D.continuous_cylinderPoint _)
  | some u =>
    -- The branch `e` reaches the parent `u` of `v`, nearer to the cylinder.
    have hlt : (serreGraph D.data).dist u.val (D.attachedCylinder u) < n := by
      have := dist_of_parent_eq_some hpar
      lia
    have heq : D.spherePoint hv (flagPoint D.data e).2 =
        D.spherePoint u.property (D.flagPointToward u.val v) :=
      D.spherePoint_flagPoint_parentDart_of_parent_eq_some hpar
    rw [heq, ← attachedIndex_of_parent_eq_some hpar]
    exact ih _ hlt u.property _ rfl

/-- **Every point of the punctured domain lies on a cylinder or on a tree of spheres**: it is
`cylinderPoint i p` for a cylinder `i` and coordinates `p`, or `spherePoint hv y` for a point `y`
of a component `v` that is not a cylinder. -/
theorem exists_cylinderPoint_eq_or_exists_spherePoint_eq (z : D.punctured) :
    (∃ i p, D.cylinderPoint i p = z) ∨
      ∃ (v : D.V) (hv : v ∉ range D.cylinders) (y : OnePoint ℂ), D.spherePoint hv y = z := by
  obtain ⟨z, hz⟩ := z
  induction z using Quotient.inductionOn with
  | h q =>
    obtain ⟨v, y⟩ := q
    by_cases hv : v ∈ range D.cylinders
    · obtain ⟨i, rfl⟩ := hv
      exact .inl ⟨i, D.exists_cylinderPoint_eq hz⟩
    · exact .inr ⟨v, hv, y, Subtype.ext (D.coe_spherePoint hv y)⟩

/-! ### Maps on the punctured domain with a parameter -/

/-- The gluing step of `continuous_prod_punctured`, in the normalization: a map `f` on `Y × C°`
that agrees with a map `g` on `Y × (Σ _ : V, OnePoint ℂ)` is continuous when `g` is continuous on
`Y` times each component at the points over the punctured domain. The restriction of the quotient
map to the preimage of the open set `C°` is a quotient map, and so is its product with the
identity of `Y`, as `Y` is locally compact. -/
private theorem continuous_prod_punctured_of_continuousAt {Y X : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace X] {f : Y × D.punctured → X}
    (g : Y × (Σ _ : D.V, OnePoint ℂ) → X)
    (hfg : ∀ y x (hx : Quotient.mk (gluedRelSetoid D.data) x ∈ D.punctured),
      f (y, ⟨_, hx⟩) = g (y, x))
    (hg : ∀ y v z, Quotient.mk (gluedRelSetoid D.data) ⟨v, z⟩ ∈ D.punctured →
      ContinuousAt (fun q : Y × OnePoint ℂ ↦ g (q.1, ⟨v, q.2⟩)) (y, z)) :
    Continuous f := by
  have hq := (isQuotientMap_quotient_mk' (s := gluedRelSetoid D.data)).restrictPreimage_isOpen
    D.punctured.isOpen
  refine hq.continuous_lift_prod_right (continuous_iff_continuousAt.2 fun p ↦ ?_)
  obtain ⟨y, ⟨⟨v, z⟩, hx⟩⟩ := p
  have h : ContinuousAt g (y, ⟨v, z⟩) :=
    ((Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.sigmaMk
      (σ := fun _ : D.V ↦ OnePoint ℂ) (i := v))).continuousAt_iff (x := (y, z))).1 (hg y v z hx)
  let e : Y × Quotient.mk (gluedRelSetoid D.data) ⁻¹' D.punctured → Y × (Σ _ : D.V, OnePoint ℂ) :=
    fun q ↦ (q.1, q.2)
  have hc : Continuous e := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  refine ContinuousAt.congr (f := g ∘ e) (h.comp (f := e) hc.continuousAt)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  -- `Set.restrictPreimage` sends `x` to `⟨Quotient.mk' x, _⟩`, which is the point of `hfg` up to
  -- unfolding `Quotient.mk'`, for which core Lean states no lemma.
  exact (hfg q.1 q.2.val q.2.property).symm

/-- **Joint continuity on `Y × C°`, component by component.** For a locally compact space `Y`, a
map `f` on `Y × C°` is continuous when it is jointly continuous in `y` and the coordinates
`(s, t)` of each cylinder, through `cylinderPoint`, and in `y` and the point of each component that
is not a cylinder, through `spherePoint`. -/
theorem continuous_prod_punctured {Y X : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace X] {f : Y × D.punctured → X}
    (hcyl : ∀ i, Continuous fun p : Y × (ℝ × ℝ) ↦ f (p.1, D.cylinderPoint i p.2))
    (hsph : ∀ v (hv : v ∉ range D.cylinders),
      Continuous fun p : Y × OnePoint ℂ ↦ f (p.1, D.spherePoint hv p.2)) :
    Continuous f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (Y × D.punctured) := ⟨fun p ↦ hX.false (f p)⟩
    exact continuous_of_discreteTopology
  classical
  refine D.continuous_prod_punctured_of_continuousAt
    (fun q ↦ if h : Quotient.mk (gluedRelSetoid D.data) q.2 ∈ D.punctured then f (q.1, ⟨_, h⟩)
      else Classical.arbitrary X)
    (fun y x hx ↦ (dite_eq_left (t := fun h ↦ f (y, ⟨_, h⟩)) hx).symm)
    fun y w z hz ↦ ?_
  by_cases hw : w ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hw
    have hz' := D.mk_mem_punctured_iff.1 hz i
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦ hz'.2 (h ▸ rfl)
    have hz0 : z ≠ 0 := fun h ↦ hz'.1 (h ▸ rfl)
    -- The map on the cylinder `i`, in the cylindrical coordinates `(s, t) ∈ ℝ × S¹`.
    let H : Y × (ℝ × AddCircle (1 : ℝ)) → X := fun q ↦
      f (q.1, ⟨Quotient.mk _ ⟨D.cylinders i, ((Complex.cylinderExp q.2 : ℂ) : OnePoint ℂ)⟩,
        D.mk_coe_mem_punctured _ (Complex.cylinderExp_ne_zero _)⟩)
    have hH : Continuous H := by
      refine (IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk
          (N := AddSubgroup.zmultiples (1 : ℝ))))).continuous_comp_iff.1 ?_
      have he : H ∘ Prod.map id (Prod.map id QuotientAddGroup.mk) =
          fun p ↦ f (p.1, D.cylinderPoint i p.2) :=
        funext fun p ↦ congrArg (fun z ↦ f (p.1, z)) (Subtype.ext (D.coe_cylinderPoint i p.2).symm)
      rw [he]
      exact hcyl i
    refine ((Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (y, z))).1 ?_
    refine (hH.continuousAt.comp (continuousAt_fst.prodMk
      ((Complex.continuousAt_cylinderCoord hz0).comp continuousAt_snd))).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hz0)]
      with q hq
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [dite_eq_left (D.mk_coe_mem_punctured _ hq)]
    refine congrArg (fun z ↦ f (q.1, z)) (Subtype.ext ?_)
    simp only [Complex.cylinderExp_cylinderCoord hq]
  · refine (hsph w hw).continuousAt.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [dite_eq_left (D.mk_mem_punctured_of_notMem_range hw q.2)]
    exact congrArg (fun z ↦ f (q.1, z)) (Subtype.ext (D.coe_spherePoint hw q.2))

/-! ### Curves read along the cylinders -/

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

/-- **A family of curves read along the cylinders, through its index and time.** At every point
`y` of the glued curve, the value of `alongCylinders c` is `c i s`, where the index
`i = alongCylinders (fun i _ ↦ i) y` and the time `s = alongCylinders (fun _ s ↦ s) y` do not
depend on the family `c`. On the punctured domain they are the index of the attached cylinder and
the first coordinate of `cylinderCoord`; off it they are `0` and `0`. -/
theorem alongCylinders_eq_apply (c : Fin (D.length + 1) → ℝ → X) (y : GluedCurve D.data) :
    D.alongCylinders c y =
      c (D.alongCylinders (fun i _ ↦ i) y) (D.alongCylinders (fun _ s ↦ s) y) := by
  induction y using Quotient.inductionOn with
  | h x =>
    simp only [alongCylinders_mk, sigmaAlongCylinders_def]
    split_ifs <;> rfl

/-- **A function of a family of curves read along the cylinders.** Applying a function `f` to
the values of `alongCylinders c` is reading the family of curves `f ∘ c i` along the cylinders, at
every point of the glued curve. -/
theorem apply_alongCylinders {Y : Type*} (f : X → Y) (c : Fin (D.length + 1) → ℝ → X)
    (y : GluedCurve D.data) :
    f (D.alongCylinders c y) = D.alongCylinders (fun i s ↦ f (c i s)) y := by
  rw [D.alongCylinders_eq_apply c, D.alongCylinders_eq_apply (fun i s ↦ f (c i s))]

/-- **A continuous family of curves read along the cylinders, with a parameter.** For a locally
compact space `Y` and curves `c y i : ℝ → X` that depend jointly continuously on `(y, s)`, the map
`(y, z) ↦ alongCylinders (c y) z` is continuous on `Y × C°`. -/
theorem continuous_prod_alongCylinders {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace X] {c : Y → Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous fun p : Y × ℝ ↦ c p.1 i p.2) :
    Continuous fun p : Y × D.punctured ↦ D.alongCylinders (c p.1) p.2 := by
  refine D.continuous_prod_punctured (fun i ↦ ?_) fun v hv ↦ ?_
  · simpa only [alongCylinders_cylinderPoint, Function.comp_def] using
      (hc i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · simpa only [alongCylinders_spherePoint, Function.comp_def] using
      (hc (D.attachedIndex v)).comp (continuous_fst.prodMk continuous_const)

/-- **A family of continuous curves read along the cylinders is continuous on the punctured
domain.** -/
theorem continuousOn_alongCylinders [TopologicalSpace X] {c : Fin (D.length + 1) → ℝ → X}
    (hc : ∀ i, Continuous (c i)) :
    ContinuousOn (D.alongCylinders c) (D.punctured : Set (GluedCurve D.data)) :=
  continuousOn_iff_continuous_domRestrict.2
    ((D.continuous_prod_alongCylinders (Y := Unit) (c := fun _ ↦ c)
      fun i ↦ (hc i).comp continuous_snd).comp ((continuous_const (y := ())).prodMk continuous_id))

/-! ### Maps given on the cylinders -/

/-- **A map on the punctured domain from maps on the cylinders**, given one map
`u i : ℝ × ℝ → X` of period one in `t` for each cylinder `i`: the point of coordinates `(s, t)` of
the cylinder `i` goes to `u i (s, t)` (`cylinderLift_cylinderPoint`). At a point of the punctured
domain, `i` is the index of its attached cylinder (read with `alongCylinders`) and `(s, t)` are
its coordinates `cylinderCoord`, with `t ∈ ℝ/ℤ`, at which `u i (s, ·)` is read through
`Function.Periodic.lift`. On a component that is not a cylinder it is constant, with the value
of `u` at its point of attachment. -/
def cylinderLift (u : Fin (D.length + 1) → ℝ × ℝ → X) (hu : ∀ i s t, u i (s, t + 1) = u i (s, t))
    (z : D.punctured) : X :=
  Function.Periodic.lift
    (f := fun t ↦ u (D.alongCylinders (fun i _ ↦ i) z) ((D.cylinderCoord z).1, t))
    (fun t ↦ hu _ _ t) (D.cylinderCoord z).2

theorem cylinderLift_def (u : Fin (D.length + 1) → ℝ × ℝ → X)
    (hu : ∀ i s t, u i (s, t + 1) = u i (s, t)) (z : D.punctured) :
    D.cylinderLift u hu z = Function.Periodic.lift
      (f := fun t ↦ u (D.alongCylinders (fun i _ ↦ i) z) ((D.cylinderCoord z).1, t))
      (fun t ↦ hu _ _ t) (D.cylinderCoord z).2 :=
  (rfl)

/-- **The map from maps on the cylinders reads as `u i` on the cylinder `i`.** -/
@[simp]
theorem cylinderLift_cylinderPoint (u : Fin (D.length + 1) → ℝ × ℝ → X)
    (hu : ∀ i s t, u i (s, t + 1) = u i (s, t)) (i : Fin (D.length + 1)) (p : ℝ × ℝ) :
    D.cylinderLift u hu (D.cylinderPoint i p) = u i p := by
  simp only [cylinderLift_def, alongCylinders_cylinderPoint, cylinderCoord_cylinderPoint]
  exact Function.Periodic.lift_coe _ p.2

/-- **The map from maps on the cylinders is constant on a component that is not a cylinder**,
with the value of `u` at its point of attachment: if that point has coordinates `p = (s, t)` on
the cylinder to which the component is attached, the value is `u (attachedIndex v) p`. -/
theorem cylinderLift_spherePoint (u : Fin (D.length + 1) → ℝ × ℝ → X)
    (hu : ∀ i s t, u i (s, t + 1) = u i (s, t)) {v : D.V} (hv : v ∉ range D.cylinders)
    (z : OnePoint ℂ) {p : ℝ × ℝ}
    (hp : D.attachmentPoint v = ↑(Complex.cylinderExp (p.1, ↑p.2))) :
    D.cylinderLift u hu (D.spherePoint hv z) = u (D.attachedIndex v) p := by
  simp only [cylinderLift_def, alongCylinders_spherePoint, cylinderCoord_spherePoint, hp]
  simp only [OnePoint.cylinderCoord_coe, Complex.cylinderCoord_cylinderExp]
  exact Function.Periodic.lift_coe _ p.2

/-- **The map from maps on the cylinders is continuous** when every `u i` is. -/
theorem continuous_cylinderLift [TopologicalSpace X]
    {u : Fin (D.length + 1) → ℝ × ℝ → X} (hu : ∀ i s t, u i (s, t + 1) = u i (s, t))
    (hc : ∀ i, Continuous (u i)) : Continuous (D.cylinderLift u hu) := by
  refine (D.continuous_prod_punctured (Y := Unit) (f := fun q ↦ D.cylinderLift u hu q.2)
    (fun i ↦ ?_) fun v hv ↦ ?_).comp ((continuous_const (y := ())).prodMk continuous_id)
  · simp only [cylinderLift_cylinderPoint]
    exact (hc _).comp continuous_snd
  · -- On a component that is not a cylinder, the map does not depend on the point.
    refine (continuous_const (y := D.cylinderLift u hu (D.spherePoint hv ∞))).congr fun p ↦ ?_
    simp only [cylinderLift_def, alongCylinders_spherePoint, cylinderCoord_spherePoint]

/-! ### Smoothness on the normalization -/

section Smooth

open scoped Manifold

variable {D} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}
  {u : D.punctured → M} {Φ : (Σ _ : D.V, OnePoint ℂ) → M}

/-- **A map on the punctured domain that is smooth in the coordinates is smooth on the
normalization.** Let `u` be a map on the punctured domain that is `C^n` in the coordinates `(s, t)`
of every cylinder (`cylinderPoint`) and in the point of every component that is not a cylinder
(`spherePoint`), and let `Φ` be a map on the normalization that agrees with `u` at the points whose
class lies in the punctured domain. Then `Φ` is `C^n` at each such point. On a cylinder the point
is finite and nonzero, and its coordinates `(s, t)` depend smoothly on it
(`exists_contDiffAt_cylinderPoint_eq`). -/
theorem contMDiffAt_of_contMDiff_cylinderPoint
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z ↦ u (D.cylinderPoint i z))
    (hs : ∀ v (hv : v ∉ range D.cylinders),
      ContMDiff 𝓘(ℝ, ℂ) I n fun z ↦ u (D.spherePoint hv z))
    (hΦ : ∀ p (hp : Quotient.mk (gluedRelSetoid D.data) p ∈ D.punctured), Φ p = u ⟨_, hp⟩)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : Quotient.mk (gluedRelSetoid D.data) p ∈ D.punctured) :
    ContMDiffAt 𝓘(ℝ, ℂ) I n Φ p := by
  obtain ⟨v, z⟩ := p
  rw [contMDiffAt_sigma_iff]
  by_cases hv : v ∈ range D.cylinders
  · obtain ⟨i, rfl⟩ := hv
    have hz := D.mk_mem_punctured_iff.1 hp i
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz.2
    | coe w =>
      have hw : w ≠ 0 := fun h ↦ hz.1 (by rw [h])
      obtain ⟨ψ, hψ, hψeq⟩ := D.exists_contDiffAt_cylinderPoint_eq i hw (n := n)
      rw [← OnePoint.contMDiffAt_comp_coe_iff]
      refine ((hc i (ψ w)).comp w hψ.contMDiffAt).congr_of_eventuallyEq
        (hψeq.mono fun z hz ↦ ?_)
      have hmem : Quotient.mk (gluedRelSetoid D.data) ⟨D.cylinders i, (z : OnePoint ℂ)⟩ ∈
          D.punctured := hz ▸ (D.cylinderPoint i (ψ z)).property
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hΦ _ hmem]
      exact congrArg u (Subtype.ext hz.symm)
  · refine (hs v hv z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact hΦ _ (D.mk_mem_punctured_of_notMem_range hv z)

/-- **A map on the punctured domain that is smooth in the coordinates is smooth on the
normalization**, on the open set of the points whose class lies in the punctured domain; see
`contMDiffAt_of_contMDiff_cylinderPoint`. -/
theorem contMDiffOn_of_contMDiff_cylinderPoint
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun z ↦ u (D.cylinderPoint i z))
    (hs : ∀ v (hv : v ∉ range D.cylinders),
      ContMDiff 𝓘(ℝ, ℂ) I n fun z ↦ u (D.spherePoint hv z))
    (hΦ : ∀ p (hp : Quotient.mk (gluedRelSetoid D.data) p ∈ D.punctured), Φ p = u ⟨_, hp⟩) :
    ContMDiffOn 𝓘(ℝ, ℂ) I n Φ
      (Quotient.mk (gluedRelSetoid D.data) ⁻¹' (D.punctured : Set (GluedCurve D.data))) :=
  fun _ hp ↦ (contMDiffAt_of_contMDiff_cylinderPoint hc hs hΦ hp).contMDiffWithinAt

end Smooth

end TrajectoryDomain

end SymplecticGeometry.Floer

end
