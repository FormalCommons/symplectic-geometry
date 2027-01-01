/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.MoveMoebius
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Coordinates
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Cylinders
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Glue.Zero
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Cover
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.PointToward
import SymplecticGeometry.Topology.Maps.Open

/-!
# The points off the necks and their map into the glued trajectory domain

Let `D` be a trajectory domain, `a ≥ 0` parameters at the breaks and `t` at the nodes, such that
radii fit the necks of the gluing parameters `τ = D.glueParam a t`, and `D.glue a t h ha` the
glued trajectory domain of `Glue/Basic.lean`. The glued domain is the smoothed tree
`TreeCurve.smoothing` of `D` with the special points of each class `c` moved by the Möbius
transformation `TrajectoryDomain.glueCoord D a t c`. Moving them back is an isomorphism of trees of
spheres (`TreeCurve.moveSpecialPointsIsoOfSmul`); we call it `TrajectoryDomain.glueSmoothingIso`.

`TrajectoryDomain.glueIncl h ha` is the map `TreeCurve.smoothingIncl` of `Smoothing/Incl.lean`
from the normalization of `D` to the glued curve of the smoothed tree, followed by the
homeomorphism of glued curves of this isomorphism. It sends the point `z` of a component `u` to
the class of `u`, at the point `(glueCoord c * smoothingMoebius u) • z`
(`TrajectoryDomain.glueIncl_mk`). Hence:

* it is continuous (`TrajectoryDomain.continuous_glueIncl`), and on each component its
  restriction to the points off the necks that are not flag points of a node with `τ f = 0` is an
  open embedding (`TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`), so that its
  restriction to all of these points is an open map
  (`TrajectoryDomain.isOpenMap_domRestrict_glueIncl`). Neither holds with these flag points kept,
  where the other branch of the node meets every neighbourhood of the image, and the restriction
  to all points off the necks is no embedding: by the plumbing relation
  (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`) it identifies the points of the two
  annuli of a smoothed node. Every point of the glued domain is the image of a point off the necks
  (`TrajectoryDomain.surjective_domRestrict_glueIncl`);
* on the cylinder `i` of `D` it is the multiplication by `e^{-2π c_i}`, `c_i` the shift
  `TrajectoryDomain.glueShift` of `Glue/Coord.lean`, onto the cylinder
  `TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain
  (`TrajectoryDomain.glueIncl_cylinders_coe`); in cylindrical coordinates it is the translation
  `(s, t) ↦ (s - c_i, t)` (`TrajectoryDomain.glueIncl_cylinders_cylinderExp`). With one glued
  break of parameter `a j = e^{-2R}` the shifts are `R` and `-R`, as in the pregluing
  `TauCeti.Floer.preglue` of Tau Ceti;
* it sends each special point of `D` that survives the smoothing to the corresponding special
  point of the glued domain (`TrajectoryDomain.glueIncl_specialPoint`): the marks `x⁻` and `x⁺`
  to the marks (`TrajectoryDomain.glueIncl_marking_point`), and the flag points of a node with
  `τ f = 0` to its node (`TrajectoryDomain.glueIncl_flagPoint_of_eq_zero`). When the node by
  which the path from the cylinder of a component `v` to `v` leaves that cylinder has `τ f = 0`,
  the point of attachment of `v` goes to the point of attachment of its class
  (`TrajectoryDomain.glueIncl_attachmentPoint`), using that the class of `v` is attached to the
  class of the cylinder of `v` (`TrajectoryDomain.attachedCylinder_glue` of `Glue/Basic.lean`).
  A point off the necks with the same image as such a special point is that point, or the two are
  the flag points of one such node (`TrajectoryDomain.glueIncl_eq_glueIncl_specialPoint_iff`), so
  a point off the necks that is no special point misses their images
  (`TrajectoryDomain.glueIncl_ne_glueIncl_specialPoint_of_forall_ne`);
* it sends the points off the necks whose class lies in the punctured domain of `D` into the
  punctured domain of the glued domain (`TrajectoryDomain.glueIncl_mem_punctured`). Each puncture
  of the glued domain, the point `0` or `∞` of one of its cylinders, is the image of the point
  `0` or `∞` of a cylinder of `D` that is a mark or a flag point of an unglued break, the first
  cylinder of `D` in it for `0` and the last for `∞` (`TrajectoryDomain.glueIncl_cylinders_coe`,
  `TrajectoryDomain.glueIncl_cylinders_infty`). By the plumbing relation
  (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_specialPoint_iff`), a point off the necks
  with the same image as such a special point has the same class in `D`, a puncture;
* at zero parameters, followed by the isomorphism `TrajectoryDomain.glueZeroIso` from the glued
  domain to `D`, it is the quotient map of `D`
  (`TrajectoryDomain.gluedCurveHomeomorph_glueZeroIso_glueIncl`), and so it is for a domain and
  parameters only equal to these, followed by `TrajectoryDomain.glueIsoOfEqZero`
  (`TrajectoryDomain.gluedCurveHomeomorph_glueIsoOfEqZero_glueIncl`).

## Main definitions

* `SymplecticGeometry.Floer.TrajectoryDomain.glueSmoothingIso`: the isomorphism from the smoothed
  tree of `D` to the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl`: the map from the normalization of `D` to
  the glued domain.

## Main results

* `SymplecticGeometry.Floer.TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`: on each
  component, the map off the necks and off the flag points of the nodes that stay is an open
  embedding.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_cylinders_cylinderExp`: on the cylinders it
  is the translation by the shifts.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_specialPoint`: it sends the surviving
  special points to the special points of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_mem_punctured`: it sends the points off the
  necks of the punctured domain of `D` into the punctured domain of the glued domain.
* `SymplecticGeometry.Floer.TrajectoryDomain.glueIncl_attachmentPoint`: it sends the points of
  attachment to the points of attachment of the classes.
* `SymplecticGeometry.Floer.TrajectoryDomain.gluedCurveHomeomorph_glueZeroIso_glueIncl`: at zero
  parameters it is the quotient map of `D`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1 and §C.3.
-/

public noncomputable section

open Set TauCeti NodalGluing SymplecticGeometry.StableCurve
open Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer

namespace TrajectoryDomain

variable {D : TrajectoryDomain} {a : Fin D.length → ℝ} {t : D.Flag → ℂ}
  (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (ha : 0 ≤ a)

/-- **The smoothed tree is the glued domain.** The isomorphism from the tree `D.toTreeCurve`
smoothed at the nodes with nonzero gluing parameter to the glued domain, the identity on
components and nodes, that acts on each class `c` by the change of coordinate
`TrajectoryDomain.glueCoord D a t c` (`TreeCurve.moveSpecialPointsIsoOfSmul`). -/
def glueSmoothingIso :
    (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Iso
      (D.glue a t h ha).toTreeCurve :=
  TreeCurve.moveSpecialPointsIsoOfSmul (eq_of_gluePoint_eq h)
    (g := fun c ↦ D.glueCoord a t
      (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c))
    fun p ↦ by rw [gluePoint_def, TreeCurve.specialPoint_smoothing, Equiv.apply_symm_apply]

theorem glueSmoothingIso_def :
    glueSmoothingIso h ha = TreeCurve.moveSpecialPointsIsoOfSmul (eq_of_gluePoint_eq h)
      (g := fun c ↦ D.glueCoord a t
        (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c))
      fun p ↦ by rw [gluePoint_def, TreeCurve.specialPoint_smoothing, Equiv.apply_symm_apply] :=
  (rfl)

/-- The isomorphism `TrajectoryDomain.glueSmoothingIso` sends the point `z` of a class `c` to the
point `glueCoord c • z` of `c`. -/
@[simp]
theorem glueSmoothingIso_mk
    (c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V)
    (z : OnePoint ℂ) :
    glueSmoothingIso h ha ⟨c, z⟩ = (⟨c, D.glueCoord a t
      (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c) • z⟩ :
        Σ _ : (D.glue a t h ha).V, OnePoint ℂ) :=
  TreeCurve.moveSpecialPointsIsoOfSmul_mk _ _ c z

/-- The inverse of `TrajectoryDomain.glueSmoothingIso` sends the point `z` of a class `c` to the
point `(glueCoord c)⁻¹ • z` of `c`. -/
@[simp]
theorem glueSmoothingIso_symm_mk
    (c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V)
    (z : OnePoint ℂ) :
    (glueSmoothingIso h ha).symm (⟨c, z⟩ : Σ _ : (D.glue a t h ha).V, OnePoint ℂ) =
      ⟨c, (D.glueCoord a t
        (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c))⁻¹ •
          z⟩ :=
  TreeCurve.moveSpecialPointsIsoOfSmul_symm_mk _ _ c z

/-- The isomorphism `TrajectoryDomain.glueSmoothingIso` sends each branch of a node of the
smoothed tree to the same branch of the glued domain, whose nodes are those of the smoothed
tree. -/
@[simp]
theorem branchEquiv_glueSmoothingIso
    (fb : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).Flag ×
      Bool) :
    (glueSmoothingIso h ha).toIso.branchEquiv fb = (fb : (D.glue a t h ha).Flag × Bool) :=
  TreeCurve.branchEquiv_moveSpecialPointsIsoOfSmul _ _ fb

/-- The isomorphism `TrajectoryDomain.glueSmoothingIso` sends each class of the smoothed tree to
the same component of the glued domain, whose components are those of the smoothed tree. -/
@[simp]
theorem vertexEquiv_glueSmoothingIso
    (c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V) :
    (glueSmoothingIso h ha).toIso.vertexEquiv c = (c : (D.glue a t h ha).V) :=
  TreeCurve.vertexEquiv_moveSpecialPointsIsoOfSmul _ _ c

/-- The homeomorphism of glued curves of `TrajectoryDomain.glueSmoothingIso` sends the point `z`
of a class `c` to the point `glueCoord c • z` of `c`. -/
theorem gluedCurveHomeomorph_glueSmoothingIso_mk
    (c : (D.toTreeCurve.smoothing (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero).V)
    (z : OnePoint ℂ) :
    (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph (Quotient.mk _ ⟨c, z⟩) =
      Quotient.mk _ (⟨c, D.glueCoord a t
        (D.toTreeCurve.smoothingComponentEquiv _ h D.eq_of_det_specialVector_eq_zero c) • z⟩ :
          Σ _ : (D.glue a t h ha).V, OnePoint ℂ) :=
  TreeCurve.gluedCurveHomeomorph_moveSpecialPointsIsoOfSmul_mk _ _ c z

/-- **The map of the points off the necks into the glued domain.** The map
`TreeCurve.smoothingIncl` from the normalization of `D` to the glued curve of the smoothed tree,
followed by the homeomorphism of glued curves of `TrajectoryDomain.glueSmoothingIso`. It is
defined on the whole normalization; the gluing uses its restriction to the points off the necks
(`TreeCurve.offNecks`). -/
def glueIncl (p : Σ _ : D.V, OnePoint ℂ) : GluedCurve (D.glue a t h ha).data :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph
    (D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p)

theorem glueIncl_def (p : Σ _ : D.V, OnePoint ℂ) :
    glueIncl h ha p = (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph
      (D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p) :=
  (rfl)

/-- A point of the normalization of `D` goes to the class of `x` under `glueIncl` exactly when
`TreeCurve.smoothingIncl` sends it to the class of the preimage of `x` under
`TrajectoryDomain.glueSmoothingIso`. -/
theorem glueIncl_eq_mk_iff {p : Σ _ : D.V, OnePoint ℂ} {x : Σ _ : (D.glue a t h ha).V, OnePoint ℂ} :
    glueIncl h ha p = Quotient.mk _ x ↔
      D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p =
        Quotient.mk _ ((glueSmoothingIso h ha).symm x) := by
  rw [glueIncl_def, ← Homeomorph.eq_symm_apply, ← Iso.gluedCurveHomeomorph_symm,
    Iso.gluedCurveHomeomorph_mk, ← AuxiliaryIso.toIso_symm, AuxiliaryIso.coe_toIso]

/-- Two points of the normalization of `D` have the same image under `glueIncl` exactly when
they have the same image under `TreeCurve.smoothingIncl`. -/
theorem glueIncl_eq_glueIncl_iff {p q : Σ _ : D.V, OnePoint ℂ} :
    glueIncl h ha p = glueIncl h ha q ↔
      D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero p =
        D.toTreeCurve.smoothingIncl (D.glueParam a t) h D.eq_of_det_specialVector_eq_zero q := by
  rw [glueIncl_def, glueIncl_def, EquivLike.apply_eq_iff_eq]

/-- The map into the glued domain sends the point `z` of a component `u` of `D` to the class of
`u`, at the image of `z` under the Möbius transformation of `u` onto its class followed by the
change of coordinate of the class. -/
theorem glueIncl_mk (u : D.V) (z : OnePoint ℂ) :
    glueIncl h ha ⟨u, z⟩ = Quotient.mk _
      (⟨glueComponentEquiv h ha (D.data.contractClass _ u),
        (D.glueCoord a t (D.data.contractClass _ u) *
          D.smoothingMoebius D.centeredCoord (D.glueParam a t) u) • z⟩ :
        Σ _ : (D.glue a t h ha).V, OnePoint ℂ) := by
  rw [glueIncl_def, TreeCurve.smoothingIncl_def, TreeCurve.smoothingNormalizationMap_def,
    gluedCurveHomeomorph_glueSmoothingIso_mk, Equiv.apply_symm_apply, mul_smul,
    glueComponentEquiv_def]

/-- **The map into the glued domain is continuous.** -/
theorem continuous_glueIncl : Continuous (glueIncl h ha) :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.continuous.comp
    (TreeCurve.continuous_smoothingIncl _ _ _ _)

variable {h} in
/-- **On each component, the map off the necks is an open embedding.** If the radii `r` fit the
necks, then for each component `u` of `D`, the map into the glued domain, restricted to the
points of `u` off the necks that are not flag points of a node with vanishing gluing parameter,
is an open embedding. The flag points of such a node are left out, since the other branch of the
node meets every neighbourhood of their image. The statement is about one component at a time:
on the points off the necks of two components joined by a smoothed node, the map identifies
points of the two annuli of the node (`TreeCurve.NeckDiscs.smoothingIncl_eq_smoothingIncl_iff`). -/
theorem isOpenEmbedding_domRestrict_glueIncl_mk {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) (u : D.V) :
    IsOpenEmbedding ((Sigma.mk u ⁻¹' (D.offNecks D.centeredCoord (D.glueParam a t) r \
      D.zeroFlagPoints D.specialVector (D.glueParam a t))).domRestrict
        fun z ↦ glueIncl h ha ⟨u, z⟩) :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.isOpenEmbedding.comp
    (hr.isOpenEmbedding_domRestrict_smoothingIncl_mk
      D.specialVector_ne_zero u)

variable {h} in
/-- **The map off the necks is open.** If the radii `r` fit the necks, the map into the glued
domain, restricted to the points off the necks that are not flag points of a node with vanishing
gluing parameter, is an open map: its restriction to each component is an open embedding
(`TrajectoryDomain.isOpenEmbedding_domRestrict_glueIncl_mk`). -/
theorem isOpenMap_domRestrict_glueIncl {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) :
    IsOpenMap ((D.offNecks D.centeredCoord (D.glueParam a t) r \
      D.zeroFlagPoints D.specialVector (D.glueParam a t)).domRestrict (glueIncl h ha)) :=
  Set.isOpenMap_domRestrict_sigma.2 fun u ↦
    (isOpenEmbedding_domRestrict_glueIncl_mk ha hr u).isOpenMap

variable {h} in
/-- **Every point of the glued domain is the image of a point off the necks**, if the radii `r`
fit the necks (`TreeCurve.NeckDiscs.surjective_domRestrict_smoothingIncl`). -/
theorem surjective_domRestrict_glueIncl {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r) :
    Function.Surjective ((D.offNecks D.centeredCoord (D.glueParam a t) r).domRestrict
      (glueIncl h ha)) :=
  (glueSmoothingIso h ha).toIso.gluedCurveHomeomorph.surjective.comp
    hr.surjective_domRestrict_smoothingIncl

/-! ### The cylinders -/

/-- **On the cylinders, the map is the multiplication by the shifts.** The point `z ∈ ℂ` of the
cylinder `i` of `D` goes to the point `e^{-2π c_i} z` of the cylinder
`TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain, `c_i` being the shift
`TrajectoryDomain.glueShift` of the cylinder `i` in its class. -/
theorem glueIncl_cylinders_coe (i : Fin (D.length + 1)) (z : ℂ) :
    glueIncl h ha ⟨D.cylinders i, z⟩ = Quotient.mk _
      ⟨(D.glue a t h ha).cylinders (glueCylinderIndex h ha i),
        ((Complex.exp (-(2 * Real.pi *
          D.glueShift a t (D.data.contractClass _ (D.cylinders i)) i)) * z : ℂ) :
            OnePoint ℂ)⟩ := by
  rw [glueIncl_mk, glueCoord_mul_smoothingMoebius_cylinders_smul_coe ha rfl, cylinders_glue]

/-- The point `∞` of the cylinder `i` of `D` goes to the point `∞` of the cylinder
`TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain. -/
theorem glueIncl_cylinders_infty (i : Fin (D.length + 1)) :
    glueIncl h ha ⟨D.cylinders i, ∞⟩ =
      Quotient.mk _ ⟨(D.glue a t h ha).cylinders (glueCylinderIndex h ha i), ∞⟩ := by
  rw [glueIncl_mk, glueCoord_mul_smoothingMoebius_cylinders_smul_infty ha rfl, cylinders_glue]

/-- **On the cylinders, the map is the translation by the shifts.** In the cylindrical
coordinates `(s, t)` of `TrajectoryDomain.cylinderPoint`, the cylinder `i` of `D` goes to the
cylinder `TrajectoryDomain.glueCylinderIndex h ha i` of the glued domain by the translation
`(s, t) ↦ (s - c_i, t)`, `c_i` being the shift `TrajectoryDomain.glueShift` of the cylinder `i`
in its class. -/
theorem glueIncl_cylinders_cylinderExp (i : Fin (D.length + 1)) (s t' : ℝ) :
    glueIncl h ha ⟨D.cylinders i, (Complex.cylinderExp (s, (t' : AddCircle (1 : ℝ))) : ℂ)⟩ =
      (D.glue a t h ha).cylinderPoint (glueCylinderIndex h ha i)
        (s - D.glueShift a t (D.data.contractClass _ (D.cylinders i)) i, t') := by
  rw [glueIncl_cylinders_coe, coe_cylinderPoint, Complex.cylinderExp_mk,
    Complex.cylinderExp_mk, ← Complex.exp_add]
  congr 4
  push_cast
  ring

/-! ### The special points -/

/-- **The surviving special points go to the special points of the glued domain.** The special
point of `D` that a branch or a label of the glued domain names
(`TrajectoryDomain.glueSpecialPointIndex`) goes to the special point of that branch or label. -/
theorem glueIncl_specialPoint (p : (D.glue a t h ha).Flag × Bool ⊕ Fin 2) :
    glueIncl h ha (D.marking.specialPoint (glueSpecialPointIndex h ha p)) =
      Quotient.mk _ ((D.glue a t h ha).marking.specialPoint p) := by
  rw [specialPoint_glue, D.smoothingPoint_specialVector D.det_centeredCoord_ne_zero, smul_smul,
    ← glueIncl_mk]

/-- **The marks go to the marks.** The mark `x⁻` or `x⁺` of `D` goes to the same mark of the
glued domain. -/
theorem glueIncl_marking_point (l : Fin 2) :
    glueIncl h ha (D.marking.point l) = Quotient.mk _ ((D.glue a t h ha).marking.point l) := by
  have := glueIncl_specialPoint h ha (.inr l)
  rwa [glueSpecialPointIndex_inr, Marking.specialPoint_inr, Marking.specialPoint_inr] at this

/-- **The nodes that stay go to their nodes.** For a node `f` of `D` with vanishing gluing
parameter, each of its flag points goes to the node of the glued domain that `f` gives
(`TrajectoryDomain.glueNodeEquiv`). -/
theorem glueIncl_flagPoint_of_eq_zero {f : D.Flag} (hf : D.glueParam a t f = 0) (s : Bool) :
    glueIncl h ha (flagPoint D.data (f, s)) =
      nodeOfFlag (D.glue a t h ha).data ((glueNodeEquiv h ha).symm ⟨f, hf⟩) := by
  have := glueIncl_specialPoint h ha (.inl ((glueNodeEquiv h ha).symm ⟨f, hf⟩, s))
  rwa [glueSpecialPointIndex_inl, Equiv.apply_symm_apply, Marking.specialPoint_inl,
    Marking.specialPoint_inl, mk_flagPoint] at this

/-! ### The points of attachment -/

/-- **The points of attachment go to the points of attachment.** Let `v` be a component of `D`
that is not a cylinder, such that the node at which the path from its cylinder leaves that
cylinder toward `v` has vanishing gluing parameter. Then the point of attachment of `v`, on the
cylinder to which `v` is attached, goes to the point of attachment of the class of `v` in the
glued domain, on the cylinder to which that class is attached. -/
theorem glueIncl_attachmentPoint {v : D.V} (hv : v ∉ range D.cylinders)
    (hτ : D.glueParam a t (D.dartToward (D.ne_attachedCylinder hv).symm).1 = 0) :
    glueIncl h ha ⟨D.attachedCylinder v, D.attachmentPoint v⟩ = Quotient.mk _
      ⟨(D.glue a t h ha).attachedCylinder
          (glueComponentEquiv h ha (D.data.contractClass _ v)),
        (D.glue a t h ha).attachmentPoint
          (glueComponentEquiv h ha (D.data.contractClass _ v))⟩ := by
  set hne := (D.ne_attachedCylinder hv).symm
  set e := D.dartToward hne
  set g := (glueNodeEquiv h ha).symm ⟨e.1, hτ⟩
  have hg : (glueNodeEquiv h ha g : D.Flag) = e.1 := by
    rw [Equiv.apply_symm_apply]
  -- In the glued domain, the branch `(g, e.2)` leaves the class of the cylinder of `v` toward the
  -- class of `v`.
  have hs : (serreGraph (D.glue a t h ha).data).src (g, e.2) =
      (D.glue a t h ha).attachedCylinder
        (glueComponentEquiv h ha (D.data.contractClass _ v)) := by
    rw [src_serreGraph_glue, attachedCylinder_glue, hg]
    exact congrArg _ (congrArg _ (TreeCurve.src_dartToward hne))
  have hc : (serreGraph (D.glue a t h ha).data).Crosses
      ((D.glue a t h ha).attachedCylinder
        (glueComponentEquiv h ha (D.data.contractClass _ v)))
      (glueComponentEquiv h ha (D.data.contractClass _ v)) (g, e.2) := by
    rw [attachedCylinder_glue, crosses_serreGraph_glue_iff, hg]
    exact TreeCurve.crosses_dartToward hne
  rw [(D.glue a t h ha).attachmentPoint_eq_flagPoint hs hc,
    ← flagPoint_eq_mk_of_serreGraph_src_eq (d := (D.glue a t h ha).data) (p := (g, e.2)) hs,
    mk_flagPoint, attachmentPoint_def, ← TreeCurve.flagPoint_dartToward_eq_mk hne]
  exact glueIncl_flagPoint_of_eq_zero h ha hτ e.2

/-! ### The punctured domains -/

variable {h} in
/-- **The points off the necks sent to a surviving special point.** Let the radii `r` fit the
necks, and let `σ` be a mark or a flag point of a node with vanishing gluing parameter. A point
`p` off the necks has the same image in the glued domain as the special point `σ` exactly when
`p` is that special point, or `p` and `σ` are the two flag points of a node with vanishing gluing
parameter. -/
theorem glueIncl_eq_glueIncl_specialPoint_iff {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    {σ : D.Flag × Bool ⊕ Fin 2} (hσ : ∀ e, σ = .inl e → D.glueParam a t e.1 = 0) :
    glueIncl h ha p = glueIncl h ha (D.marking.specialPoint σ) ↔
      p = D.marking.specialPoint σ ∨ ∃ (f : D.Flag) (s : Bool), D.glueParam a t f = 0 ∧
        p = D.marking.specialPoint (.inl (f, s)) ∧
        D.marking.specialPoint σ = D.marking.specialPoint (.inl (f, !s)) := by
  -- A special point is the point of its homogeneous coordinates `TreeCurve.specialVector`.
  have hv (q : D.Flag × Bool ⊕ Fin 2) : (⟨(D.marking.specialPoint q).1,
      OnePoint.ofHomogeneous (D.specialVector q)⟩ : Σ _ : D.V, OnePoint ℂ) =
        D.marking.specialPoint q := by
    rw [TreeCurve.ofHomogeneous_specialVector]
  rw [glueIncl_eq_glueIncl_iff, ← hv,
    hr.smoothingIncl_eq_smoothingIncl_specialPoint_iff D.specialVector_ne_zero hp hσ]
  simp only [hv]

variable {h} in
/-- **A point off the necks that is not special misses the surviving special points.** If the
radii `r` fit the necks, a point off the necks that is no special point of `D` does not have the
same image in the glued domain as a mark or a flag point of a node with vanishing gluing
parameter. -/
theorem glueIncl_ne_glueIncl_specialPoint_of_forall_ne {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hps : ∀ s, p ≠ D.marking.specialPoint s) {σ : D.Flag × Bool ⊕ Fin 2}
    (hσ : ∀ e, σ = .inl e → D.glueParam a t e.1 = 0) :
    glueIncl h ha p ≠ glueIncl h ha (D.marking.specialPoint σ) := fun heq ↦
  ((glueIncl_eq_glueIncl_specialPoint_iff ha hr hp hσ).1 heq).elim (hps σ)
    fun ⟨_, _, _, hpf, _⟩ ↦ hps _ hpf

variable {h} in
/-- A point off the necks whose class lies in the punctured domain of `D` does not have the same
image as a mark or a flag point of a node with vanishing gluing parameter whose class is a
puncture of `D`. -/
private theorem glueIncl_ne_glueIncl_specialPoint {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hpD : Quotient.mk _ p ∈ D.punctured) {σ : D.Flag × Bool ⊕ Fin 2}
    (hσ : ∀ e, σ = .inl e → D.glueParam a t e.1 = 0)
    (hσD : Quotient.mk _ (D.marking.specialPoint σ) ∉ D.punctured) :
    glueIncl h ha p ≠ glueIncl h ha (D.marking.specialPoint σ) := by
  intro heq
  rcases (glueIncl_eq_glueIncl_specialPoint_iff ha hr hp hσ).1 heq with
    hpσ | ⟨f, s, -, hpf, hσf⟩
  · rw [hpσ] at hpD
    exact hσD hpD
  · -- The two flag points of the node `f` have the same class.
    rw [hσf, Marking.specialPoint_inl, mk_flagPoint] at hσD
    rw [hpf, Marking.specialPoint_inl, mk_flagPoint] at hpD
    exact hσD hpD

variable {h} in
/-- **The punctured points off the necks go to the punctured glued domain.** If the radii `r` fit
the necks, a point off the necks whose class lies in the punctured domain of `D` goes to a point
of the punctured domain of the glued domain. Each puncture of the glued domain is the image of a
mark of `D` or of a flag point of an unglued break, whose class is a puncture of `D`. -/
theorem glueIncl_mem_punctured {r : D.Flag → ℝ}
    (hr : D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam a t) r)
    {p : Σ _ : D.V, OnePoint ℂ} (hp : p ∈ D.offNecks D.centeredCoord (D.glueParam a t) r)
    (hpD : Quotient.mk _ p ∈ D.punctured) : glueIncl h ha p ∈ (D.glue a t h ha).punctured := by
  -- The point `0` of each cylinder of the glued domain is the image of the point `0` of the
  -- first cylinder of `D` in it: the mark `x⁻`, or the flag point after an unglued break.
  have h0 (i : Fin (D.length + 1)) : glueIncl h ha p ≠ Quotient.mk _
      ⟨(D.glue a t h ha).cylinders (glueCylinderIndex h ha i), ((0 : ℂ) : OnePoint ℂ)⟩ := by
    induction i using Fin.induction with
    | zero =>
      rw [glueCylinderIndex_zero]
      have := glueIncl_ne_glueIncl_specialPoint (h := h) ha hr hp hpD (σ := .inr 0) (by simp)
        (by rw [Marking.specialPoint_inr]; exact D.mk_marking_point_notMem_punctured 0)
      rwa [Marking.specialPoint_inr, glueIncl_marking_point,
        (D.glue a t h ha).marking_point_zero] at this
    | succ l ih =>
      by_cases hl : a l = 0
      · -- The flag point of the reverse of the branch of the break `l`, as a branch of `D`.
        obtain ⟨e', he'⟩ : ∃ e' : D.Flag × Bool, e' = (serreGraph D.data).rev (D.breakBranch l) :=
          ⟨_, rfl⟩
        have := glueIncl_ne_glueIncl_specialPoint (h := h) ha hr hp hpD (σ := .inl e')
          (fun e he ↦ by
            rw [← Sum.inl.inj he, he', serreGraph_rev_fst, ← breakNode_def]
            exact (D.glueParam_breakNode_eq_zero_iff t (ha l)).2 hl)
          (by
            rw [Marking.specialPoint_inl, he', flagPoint_rev_breakBranch]
            exact D.mk_cylinders_zero_notMem_punctured _)
        rwa [Marking.specialPoint_inl, he', flagPoint_rev_breakBranch, glueIncl_cylinders_coe,
          mul_zero] at this
      · rwa [(glueCylinderIndex_succ_eq_iff h ha l).2 hl]
  -- The point `∞` of each cylinder of the glued domain is the image of the point `∞` of the
  -- last cylinder of `D` in it: the mark `x⁺`, or the flag point before an unglued break.
  have hinf (i : Fin (D.length + 1)) : glueIncl h ha p ≠ Quotient.mk _
      ⟨(D.glue a t h ha).cylinders (glueCylinderIndex h ha i), ∞⟩ := by
    induction i using Fin.reverseInduction with
    | last =>
      rw [glueCylinderIndex_last]
      have := glueIncl_ne_glueIncl_specialPoint (h := h) ha hr hp hpD (σ := .inr 1) (by simp)
        (by rw [Marking.specialPoint_inr]; exact D.mk_marking_point_notMem_punctured 1)
      rwa [Marking.specialPoint_inr, glueIncl_marking_point,
        (D.glue a t h ha).marking_point_one] at this
    | cast l ih =>
      by_cases hl : a l = 0
      · -- The flag point of the branch of the break `l`, as a branch of `D`.
        obtain ⟨e', he'⟩ : ∃ e' : D.Flag × Bool, e' = D.breakBranch l := ⟨_, rfl⟩
        have := glueIncl_ne_glueIncl_specialPoint (h := h) ha hr hp hpD (σ := .inl e')
          (fun e he ↦ by
            rw [← Sum.inl.inj he, he', ← breakNode_def]
            exact (D.glueParam_breakNode_eq_zero_iff t (ha l)).2 hl)
          (by
            rw [Marking.specialPoint_inl, he', flagPoint_breakBranch]
            exact D.mk_cylinders_infty_notMem_punctured _)
        rwa [Marking.specialPoint_inl, he', flagPoint_breakBranch, glueIncl_cylinders_infty]
          at this
      · rwa [← (glueCylinderIndex_succ_eq_iff h ha l).2 hl]
  rw [mem_punctured_iff]
  intro k
  obtain ⟨i, rfl⟩ := glueCylinderIndex_surjective h ha k
  exact ⟨h0 i, hinf i⟩

/-! ### Zero parameters -/

/-- **At zero parameters the map is the quotient map of `D`.** At the zero parameters, followed
by the homeomorphism of glued curves of the isomorphism `TrajectoryDomain.glueZeroIso` from the
glued domain to `D`, the map into the glued domain sends each point of the normalization of `D`
to its class in the glued curve of `D`. -/
theorem gluedCurveHomeomorph_glueZeroIso_glueIncl
    (h : ∃ r, D.NeckDiscs D.centeredCoord D.specialVector (D.glueParam 0 0) r)
    (p : Σ _ : D.V, OnePoint ℂ) :
    (glueZeroIso h).toIso.gluedCurveHomeomorph (glueIncl h le_rfl p) = Quotient.mk _ p := by
  obtain ⟨u, z⟩ := p
  rw [glueIncl_mk, glueCoord_zero, smoothingMoebius_glueParam_zero, mul_one, one_smul,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, glueZeroIso_mk]

/-- **At parameters equal to zero the map is the quotient map of `D`.** For a domain `D'` equal to
`D` and parameters equal to `0`, followed by the homeomorphism of glued curves of the isomorphism
`TrajectoryDomain.glueIsoOfEqZero` from the glued domain to `D`, the map into the glued domain
sends each point of the normalization of `D'` to the class, in the glued curve of `D`, of the
point of the same component, carried along `D' = D`, and the same coordinate. -/
theorem gluedCurveHomeomorph_glueIsoOfEqZero_glueIncl {D' : TrajectoryDomain} (hD : D' = D)
    {a : Fin D'.length → ℝ} {t : D'.Flag → ℂ} (ha : a = 0) (ht : t = 0)
    (h' : ∃ r, D'.NeckDiscs D'.centeredCoord D'.specialVector (D'.glueParam a t) r)
    (ha₀ : 0 ≤ a) (p : Σ _ : D'.V, OnePoint ℂ) :
    (glueIsoOfEqZero hD ha ht h' ha₀).toIso.gluedCurveHomeomorph (glueIncl h' ha₀ p) =
      Quotient.mk _ (⟨cast (congrArg (fun D : TrajectoryDomain ↦ D.V) hD) p.1, p.2⟩ :
        Σ _ : D.V, OnePoint ℂ) := by
  subst hD ha ht
  rw [glueIsoOfEqZero_rfl, gluedCurveHomeomorph_glueZeroIso_glueIncl, cast_eq]

end TrajectoryDomain

end SymplecticGeometry.Floer

end
