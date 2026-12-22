/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The local model of a smoothed node

Near a node, a family of nodal curves over a real manifold `B` looks like the family
`z w = t(b)` over an open set of `B`, for a smooth function `t`, the gluing parameter of the node.
This file defines that model as a set, `SymplecticGeometry.nodeModel V t`, and the conditions on a
map `φ` from the total space of a family to `B × ℂ × ℂ` that make it a chart of the family onto the
model near a node, `SymplecticGeometry.IsNodeChart`. The structure
`SymplecticGeometry.NodalCurveFamily` asks for such a chart at every node
(`NodalCurveFamily.exists_nodeChart`), and the gluing condition on charts of stable curves
(`SymplecticGeometry.CurveChart.IsGluingChart`) asks for node charts whose gluing parameters are
part of a chart of the base.

The model is the form, near a node, of the pullback along a map of bases of a nodal family of
[RobbinSalamon2006], §4, where `t` is a holomorphic coordinate of a complex base; here `t` is any
smooth function on a real base, and `z`, `w` are holomorphic on the fibres only.

## Main definitions

* `SymplecticGeometry.nodeModel V t`: the local model `z w = t b` of a smoothed node over `V`.
* `SymplecticGeometry.IsNodeChart I proj incl J x U V t φ`: the map `φ` is a node chart, at the node
  `x`, of the family with projection `proj`, inclusion of the smooth locus `incl` and fibre
  structures `J`: a homeomorphism over the base from the open set `U` onto `nodeModel V t`, whose
  coordinates `(z, w)` are smooth on the smooth locus and complex linear on its fibres.

## Main results

* `SymplecticGeometry.IsNodeChart.proj_mem`: the node of a node chart lies over its open set of
  the base.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

section NodeModel

variable {B : Type*}

/-- **The local model of a smoothed node** over a set `V` of a base `B`, with smoothing
parameter `t : B → ℂ`: the points `(b, z, w)` of `B × ℂ × ℂ` with `b ∈ V`, `‖z‖ < 1`, `‖w‖ < 1`
and `z w = t b`. For `b ∈ V`, its fibre over `b` is the annulus `‖t b‖ < ‖z‖ < 1` (with
`w = t b / z`) when `0 < ‖t b‖ < 1`, two discs meeting in the node `(b, 0, 0)` when `t b = 0`,
and empty when `‖t b‖ ≥ 1`. -/
def nodeModel (V : Set B) (t : B → ℂ) : Set (B × ℂ × ℂ) :=
  {p | p.1 ∈ V ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 ∧ p.2.1 * p.2.2 = t p.1}

/-- A point `(b, z, w)` lies in `nodeModel V t` if and only if `b ∈ V`, `‖z‖ < 1`, `‖w‖ < 1`
and `z w = t b`. -/
@[simp]
theorem mem_nodeModel_iff {V : Set B} {t : B → ℂ} {p : B × ℂ × ℂ} :
    p ∈ nodeModel V t ↔ p.1 ∈ V ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 ∧ p.2.1 * p.2.2 = t p.1 :=
  Iff.rfl

end NodeModel

section IsNodeChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y]

variable (I) in
/-- **A node chart of a family of nodal curves**, for a family with projection `proj : X → B`,
inclusion `incl : Y → X` of its smooth locus and complex structures `J` on the kernels of the
differential of `proj ∘ incl`: the map `φ` sends an open neighbourhood `U` of the point `x`
homeomorphically, over the base, onto the model `nodeModel V t` of a smoothed node `z w = t b`
over an open set `V`, with `t` smooth on `V`; it sends `x` to `(proj x, 0, 0)` and exactly the
points of `U` off the smooth locus to points with `z = w = 0`; and its coordinates `(z, w)` are
smooth on the smooth locus and complex linear on its fibres. -/
structure IsNodeChart (proj : X → B) (incl : Y → X)
    (J : ∀ y : Y, AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker)
    (x : X) (U : Set X) (V : Set B) (t : B → ℂ) (φ : X → B × ℂ × ℂ) : Prop where
  /-- The domain `U` of the chart is open. -/
  isOpen_source : IsOpen U
  /-- The point `x` is in the domain of the chart. -/
  mem_source : x ∈ U
  /-- The open set `V` of the base. -/
  isOpen_base : IsOpen V
  /-- The gluing parameter `t` is smooth on `V`. -/
  contMDiffOn_gluingParam : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ t V
  /-- On `U`, the chart is an embedding. -/
  isEmbedding : Topology.IsEmbedding (U.domRestrict φ)
  /-- The chart maps `U` onto the model of a smoothed node. -/
  image_eq : φ '' U = nodeModel V t
  /-- The chart lies over the base. -/
  fst_apply : ∀ x' ∈ U, (φ x').1 = proj x'
  /-- The chart sends `x` to the node of the model over `proj x`. -/
  apply_self : φ x = (proj x, 0, 0)
  /-- The points of `U` off the smooth locus are those sent to `z = w = 0`. -/
  notMem_range_iff : ∀ x' ∈ U, x' ∉ Set.range incl ↔ (φ x').2 = 0
  /-- The coordinates `(z, w)` are smooth on the smooth locus. -/
  contMDiffOn_snd :
    ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y ↦ (φ (incl y)).2) (incl ⁻¹' U)
  /-- The coordinates `(z, w)` are complex linear on the vertical tangent spaces. -/
  isComplexLinear : ∀ y ∈ incl ⁻¹' U, IsComplexLinear (J y).toLinearMap
    (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I)
    ((mfderiv (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (φ (incl y)).2) y).toLinearMap ∘ₗ
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker.subtype)

variable {proj : X → B} {incl : Y → X}
  {J : ∀ y : Y, AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker}
  {x : X} {U : Set X} {V : Set B} {t : B → ℂ} {φ : X → B × ℂ × ℂ}

/-- The node of a node chart lies over its open set of the base. -/
theorem IsNodeChart.proj_mem (h : IsNodeChart I proj incl J x U V t φ) : proj x ∈ V := by
  have hx : φ x ∈ φ '' U := ⟨x, h.mem_source, rfl⟩
  rw [h.image_eq, mem_nodeModel_iff, h.apply_self] at hx
  exact hx.1

end IsNodeChart

end SymplecticGeometry

end
