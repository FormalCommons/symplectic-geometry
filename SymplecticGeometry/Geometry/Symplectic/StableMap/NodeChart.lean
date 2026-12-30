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
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Connected.Clopen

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

* `SymplecticGeometry.nodeZBranch proj U φ x r`, `SymplecticGeometry.nodeWBranch proj U φ x r`:
  the points of `U` in the fibre of `proj` through `x` on which `φ` has `w = 0` and
  `0 < ‖z‖ < r`, respectively `z = 0` and `0 < ‖w‖ < r`.

## Main results

* `SymplecticGeometry.IsNodeChart.proj_mem`: the node of a node chart lies over its open set of
  the base.
* `SymplecticGeometry.IsNodeChart.gluingParam_eq_zero`: the gluing parameter vanishes at the
  base point of the node.
* `SymplecticGeometry.IsNodeChart.swap`: a node chart followed by the exchange of `z` and `w` is
  a node chart; the statements about the branch `z = 0` follow from those about `w = 0` by it.
* The fibre of a node chart through its node is two branches meeting at the node: the branches
  are disjoint (`SymplecticGeometry.disjoint_nodeZBranch_nodeWBranch`), nonempty
  (`IsNodeChart.nodeZBranch_nonempty`, `IsNodeChart.nodeWBranch_nonempty`), miss the node
  (`IsNodeChart.notMem_nodeZBranch`, `IsNodeChart.notMem_nodeWBranch`), are preconnected
  (`IsNodeChart.isPreconnected_nodeZBranch`, `IsNodeChart.isPreconnected_nodeWBranch`) and open
  in the fibre (`IsNodeChart.exists_isOpen_inter_eq_nodeZBranch`,
  `IsNodeChart.exists_isOpen_inter_eq_nodeWBranch`); with the node they form a neighbourhood of
  the node in the fibre (`IsNodeChart.nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin`), and
  they lie in any given neighbourhood of the node for small `r`
  (`IsNodeChart.exists_nodeZBranch_union_nodeWBranch_subset`).
* `SymplecticGeometry.IsNodeChart.exists_nodeBranch_subset_image`: a continuous map from a closed
  disc of `ℂ` into the fibre through the node, which sends only the centre to the node and maps
  the punctured open disc onto a set open in the fibre, has an image that contains one of the
  branches. The image of the boundary circle is compact and misses the node, so small branches
  miss it; a branch that meets the image then lies in it, by Tau Ceti's
  `IsPreconnected.subset_of_mem_nhdsWithin`, and the map comes close to the node within the
  fibre, so it meets a branch.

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

/-- A node chart sends each point of its domain into the model of the smoothed node. -/
theorem IsNodeChart.apply_mem_nodeModel (h : IsNodeChart I proj incl J x U V t φ) {x' : X}
    (hx' : x' ∈ U) : φ x' ∈ nodeModel V t :=
  h.image_eq ▸ Set.mem_image_of_mem φ hx'

/-- The node of a node chart lies over its open set of the base. -/
theorem IsNodeChart.proj_mem (h : IsNodeChart I proj incl J x U V t φ) : proj x ∈ V := by
  have hx := h.apply_mem_nodeModel h.mem_source
  rw [mem_nodeModel_iff, h.apply_self] at hx
  exact hx.1

/-- **A node chart with its coordinates exchanged.** If `φ` is a node chart, then so is `φ`
followed by the exchange `(b, z, w) ↦ (b, w, z)`, with the same node, domain, open set of the base
and gluing parameter: the model `z w = t b` is symmetric in `z` and `w`. -/
theorem IsNodeChart.swap (h : IsNodeChart I proj incl J x U V t φ) :
    IsNodeChart I proj incl J x U V t fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1) := by
  -- The exchange is the homeomorphism `e` of `B × ℂ × ℂ`, and on the coordinates `(z, w)` the
  -- real linear equivalence `L`, which commutes with multiplication by `i`.
  let e := (Homeomorph.refl B).prodCongr (Homeomorph.prodComm ℂ ℂ)
  let L := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hL : IsComplexLinear (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I)
      (DistribSMul.toLinearMap ℝ (ℂ × ℂ) Complex.I) (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) :=
    isComplexLinear_of_apply fun v ↦ by simp [L]
  refine
    { isOpen_source := h.isOpen_source
      mem_source := h.mem_source
      isOpen_base := h.isOpen_base
      contMDiffOn_gluingParam := h.contMDiffOn_gluingParam
      isEmbedding := e.isEmbedding.comp h.isEmbedding
      image_eq := ?_
      fst_apply := h.fst_apply
      apply_self := by simp [h.apply_self]
      notMem_range_iff := fun x' hx' ↦
        (h.notMem_range_iff x' hx').trans (by simp [Prod.ext_iff, and_comm])
      contMDiffOn_snd := (L : ℂ × ℂ →L[ℝ] ℂ × ℂ).contMDiff.comp_contMDiffOn h.contMDiffOn_snd
      isComplexLinear := fun y hy ↦ ?_ }
  · -- The exchanged chart is `e ∘ φ` by definition of `e`.
    rw [show (fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1)) = e ∘ φ from rfl, Set.image_comp,
      h.image_eq, e.image_eq_preimage_symm]
    ext p
    simp [e, mul_comm, and_left_comm]
  · -- The exchanged coordinates `(w, z)` are `L ∘ fun y ↦ (φ (incl y)).2` by definition of `L`.
    convert hL.comp (h.isComplexLinear y hy) using 1
    exact LinearMap.ext fun v ↦ L.mvfderiv_comp_apply _ y v.val

end IsNodeChart

section NodeBranch

variable {B : Type*} {X : Type*}

/-- The branch `w = 0` of the fibre through `x` of a node chart `φ` on `U`, of radius `r`: the
points `x'` of `U` with `proj x' = proj x` at which `φ` has coordinates `w = 0` and
`0 < ‖z‖ < r`. -/
def nodeZBranch (proj : X → B) (U : Set X) (φ : X → B × ℂ × ℂ) (x : X) (r : ℝ) : Set X :=
  {x' ∈ U | proj x' = proj x ∧ (φ x').2.2 = 0 ∧ 0 < ‖(φ x').2.1‖ ∧ ‖(φ x').2.1‖ < r}

/-- The branch `z = 0` of the fibre through `x` of a node chart `φ` on `U`, of radius `r`: the
points `x'` of `U` with `proj x' = proj x` at which `φ` has coordinates `z = 0` and
`0 < ‖w‖ < r`. -/
def nodeWBranch (proj : X → B) (U : Set X) (φ : X → B × ℂ × ℂ) (x : X) (r : ℝ) : Set X :=
  {x' ∈ U | proj x' = proj x ∧ (φ x').2.1 = 0 ∧ 0 < ‖(φ x').2.2‖ ∧ ‖(φ x').2.2‖ < r}

variable {proj : X → B} {U : Set X} {φ : X → B × ℂ × ℂ} {x x' : X} {r : ℝ}

@[simp]
theorem mem_nodeZBranch_iff : x' ∈ nodeZBranch proj U φ x r ↔
    x' ∈ U ∧ proj x' = proj x ∧ (φ x').2.2 = 0 ∧ 0 < ‖(φ x').2.1‖ ∧ ‖(φ x').2.1‖ < r :=
  Iff.rfl

@[simp]
theorem mem_nodeWBranch_iff : x' ∈ nodeWBranch proj U φ x r ↔
    x' ∈ U ∧ proj x' = proj x ∧ (φ x').2.1 = 0 ∧ 0 < ‖(φ x').2.2‖ ∧ ‖(φ x').2.2‖ < r :=
  Iff.rfl

/-- The branch `z = 0` of `φ` is the branch `w = 0` of `φ` followed by the exchange of `z` and
`w`. -/
theorem nodeWBranch_eq_nodeZBranch_swap : nodeWBranch proj U φ x r =
    nodeZBranch proj U (fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1)) x r := by
  ext
  simp

/-- The two branches of the fibre of a node chart are disjoint. -/
theorem disjoint_nodeZBranch_nodeWBranch {r' : ℝ} :
    Disjoint (nodeZBranch proj U φ x r) (nodeWBranch proj U φ x r') :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₁.2.2.2.1.ne' (by simp [h₂.2.2.1])

/-- The branch `w = 0` of a node chart grows with its radius. -/
theorem nodeZBranch_mono {r' : ℝ} (hr : r ≤ r') :
    nodeZBranch proj U φ x r ⊆ nodeZBranch proj U φ x r' :=
  fun _ ⟨hx', hp, hw, h0, hz⟩ ↦ ⟨hx', hp, hw, h0, hz.trans_le hr⟩

/-- The branch `z = 0` of a node chart grows with its radius. -/
theorem nodeWBranch_mono {r' : ℝ} (hr : r ≤ r') :
    nodeWBranch proj U φ x r ⊆ nodeWBranch proj U φ x r' :=
  fun _ ⟨hx', hp, hz, h0, hw⟩ ↦ ⟨hx', hp, hz, h0, hw.trans_le hr⟩

end NodeBranch

section IsNodeChartBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] {proj : X → B} {incl : Y → X}
  {J : ∀ y : Y, AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker}
  {x : X} {U : Set X} {V : Set B} {t : B → ℂ} {φ : X → B × ℂ × ℂ} {r : ℝ}

namespace IsNodeChart

variable (h : IsNodeChart I proj incl J x U V t φ)
include h

/-- The gluing parameter of a node chart vanishes at the base point of its node. -/
theorem gluingParam_eq_zero : t (proj x) = 0 := by
  have hx := h.apply_mem_nodeModel h.mem_source
  rw [h.apply_self, mem_nodeModel_iff] at hx
  simpa using hx.2.2.2.symm

/-- At each point of the domain of a node chart in the fibre through its node, one of the
coordinates `z`, `w` of the chart vanishes. -/
theorem mul_eq_zero_of_proj_eq {x' : X} (hx' : x' ∈ U) (hp : proj x' = proj x) :
    (φ x').2.1 * (φ x').2.2 = 0 := by
  rw [(h.apply_mem_nodeModel hx').2.2.2, h.fst_apply x' hx', hp, h.gluingParam_eq_zero]

/-- The node of a node chart is not on its branch `w = 0`. -/
theorem notMem_nodeZBranch : x ∉ nodeZBranch proj U φ x r := fun hx ↦
  hx.2.2.2.1.ne' (by simp [h.apply_self])

/-- The node of a node chart is not on its branch `z = 0`. -/
theorem notMem_nodeWBranch : x ∉ nodeWBranch proj U φ x r := fun hx ↦
  hx.2.2.2.1.ne' (by simp [h.apply_self])

/-- For `r > 0`, the branch `w = 0` of the fibre through the node of a node chart is nonempty. -/
theorem nodeZBranch_nonempty (hr : 0 < r) : (nodeZBranch proj U φ x r).Nonempty := by
  -- The point of the model over `proj x` with `w = 0` and `z = s`, for a real `0 < s < min r 1`.
  set s : ℝ := min r 1 / 2
  have hs : 0 < s := half_pos (lt_min hr one_pos)
  have hs1 : s < min r 1 := half_lt_self (lt_min hr one_pos)
  have hm : (proj x, (s : ℂ), (0 : ℂ)) ∈ φ '' U := by
    rw [h.image_eq]
    refine ⟨h.proj_mem, ?_, by simp, by simp [h.gluingParam_eq_zero]⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact hs1.trans_le (min_le_right _ _)
  obtain ⟨x', hx', hφx'⟩ := hm
  refine ⟨x', hx', (h.fst_apply x' hx').symm.trans (congrArg Prod.fst hφx'), ?_⟩
  rw [hφx', Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact ⟨rfl, hs, hs1.trans_le (min_le_left _ _)⟩

/-- For `r > 0`, the branch `z = 0` of the fibre through the node of a node chart is nonempty. -/
theorem nodeWBranch_nonempty (hr : 0 < r) : (nodeWBranch proj U φ x r).Nonempty := by
  rw [nodeWBranch_eq_nodeZBranch_swap]
  exact h.swap.nodeZBranch_nonempty hr

/-- The branch `w = 0` of the fibre through the node of a node chart is open in the fibre. -/
theorem exists_isOpen_inter_eq_nodeZBranch :
    ∃ O : Set X, IsOpen O ∧ O ∩ proj ⁻¹' {proj x} = nodeZBranch proj U φ x r := by
  have hc : ContinuousOn φ U := continuousOn_iff_continuous_domRestrict.2 h.isEmbedding.continuous
  refine ⟨U ∩ φ ⁻¹' {p | 0 < ‖p.2.1‖ ∧ ‖p.2.1‖ < r}, hc.isOpen_inter_preimage h.isOpen_source
    ((isOpen_lt continuous_const continuous_snd.fst.norm).inter
      (isOpen_lt continuous_snd.fst.norm continuous_const)),
    ?_⟩
  ext x'
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    mem_nodeZBranch_iff]
  constructor
  · rintro ⟨⟨hx', h0, hr⟩, hp⟩
    refine ⟨hx', hp, ?_, h0, hr⟩
    exact (mul_eq_zero.1 (h.mul_eq_zero_of_proj_eq hx' hp)).resolve_left (norm_pos_iff.1 h0)
  · rintro ⟨hx', hp, -, h0, hr⟩
    exact ⟨⟨hx', h0, hr⟩, hp⟩

/-- The branch `z = 0` of the fibre through the node of a node chart is open in the fibre. -/
theorem exists_isOpen_inter_eq_nodeWBranch :
    ∃ O : Set X, IsOpen O ∧ O ∩ proj ⁻¹' {proj x} = nodeWBranch proj U φ x r := by
  rw [nodeWBranch_eq_nodeZBranch_swap]
  exact h.swap.exists_isOpen_inter_eq_nodeZBranch

/-- The branch `w = 0` of the fibre through the node of a node chart is preconnected. -/
theorem isPreconnected_nodeZBranch :
    IsPreconnected (nodeZBranch proj U φ x r) := by
  rcases le_or_gt r 0 with hr | hr₀
  · convert isPreconnected_empty
    exact Set.eq_empty_of_forall_notMem fun x' ⟨_, _, _, h0, hr'⟩ ↦ (h0.trans hr').not_ge hr
  -- `nodeModel` already bounds `‖z‖` by `1`, so the radius may be cut down to `min r 1`.
  have hmin : nodeZBranch proj U φ x r = nodeZBranch proj U φ x (min r 1) := by
    ext x'
    simp only [mem_nodeZBranch_iff, lt_min_iff]
    exact ⟨fun ⟨hx', hp, hw, h0, hr'⟩ ↦ ⟨hx', hp, hw, h0, hr', (h.apply_mem_nodeModel hx').2.1⟩,
      fun ⟨hx', hp, hw, h0, hr', _⟩ ↦ ⟨hx', hp, hw, h0, hr'⟩⟩
  have hs₀ : 0 < min r 1 := lt_min hr₀ one_pos
  have hs₁ : min r 1 ≤ 1 := min_le_right r 1
  rw [hmin]
  generalize min r 1 = s at hs₀ hs₁ ⊢
  set P : Set (B × ℂ × ℂ) := {p | p.1 = proj x ∧ p.2.2 = 0 ∧ 0 < ‖p.2.1‖ ∧ ‖p.2.1‖ < s}
  have hA : nodeZBranch proj U φ x s = Subtype.val '' (U.domRestrict φ ⁻¹' P) := by
    ext x'
    constructor
    · rintro ⟨hx', hp, hb⟩
      refine ⟨⟨x', hx'⟩, ?_, rfl⟩
      rw [Set.mem_preimage, Set.domRestrict_apply]
      exact ⟨(h.fst_apply x' hx').trans hp, hb⟩
    · rintro ⟨⟨x', hx'⟩, hP, rfl⟩
      rw [Set.mem_preimage, Set.domRestrict_apply] at hP
      exact ⟨hx', (h.fst_apply x' hx').symm.trans hP.1, hP.2⟩
  have hP : P = (fun z : ℂ ↦ (proj x, z, (0 : ℂ))) '' (Metric.ball 0 s \ {0}) := by
    ext ⟨b, z, w⟩
    simp only [P, Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, Metric.mem_ball,
      dist_zero_right, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, h0, hr⟩
      exact ⟨z, ⟨hr, norm_pos_iff.1 h0⟩, rfl, rfl, rfl⟩
    · rintro ⟨z, ⟨hr, h0⟩, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, norm_pos_iff.2 h0, hr⟩
  have hPM : P ⊆ Set.range (U.domRestrict φ) := by
    rw [Set.range_domRestrict, h.image_eq]
    rintro p ⟨hp1, hp2, -, hr⟩
    refine ⟨hp1 ▸ h.proj_mem, hr.trans_le hs₁, by rw [hp2, norm_zero]; exact one_pos, ?_⟩
    rw [hp2, mul_zero, hp1, h.gluingParam_eq_zero]
  rw [hA, Topology.IsInducing.subtypeVal.isPreconnected_image,
    ← h.isEmbedding.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hPM, hP]
  exact ((isConnected_ball_sdiff_singleton
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ) hs₀).image _
    (by fun_prop : Continuous fun z : ℂ ↦ (proj x, z, (0 : ℂ))).continuousOn).isPreconnected

/-- The branch `z = 0` of the fibre through the node of a node chart is preconnected. -/
theorem isPreconnected_nodeWBranch :
    IsPreconnected (nodeWBranch proj U φ x r) := by
  rw [nodeWBranch_eq_nodeZBranch_swap]
  exact h.swap.isPreconnected_nodeZBranch

/-- For `r > 0`, the two branches of the fibre through the node of a node chart, together with
the node, form a neighbourhood of the node in the fibre. -/
theorem nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin (hr : 0 < r) :
    nodeZBranch proj U φ x r ∪ nodeWBranch proj U φ x r ∪ {x} ∈
      nhdsWithin x (proj ⁻¹' {proj x}) := by
  have hc : ContinuousOn φ U := continuousOn_iff_continuous_domRestrict.2 h.isEmbedding.continuous
  refine mem_nhdsWithin.2 ⟨U ∩ φ ⁻¹' {p | ‖p.2.1‖ < r ∧ ‖p.2.2‖ < r},
    hc.isOpen_inter_preimage h.isOpen_source
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.norm continuous_const)),
    ⟨h.mem_source, by simp [h.apply_self, hr]⟩, ?_⟩
  rintro x' ⟨⟨hx', hz, hw⟩, hp⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
  rcases mul_eq_zero.1 (h.mul_eq_zero_of_proj_eq hx' hp) with h0 | h0
  · by_cases hw0 : (φ x').2.2 = 0
    · refine Or.inr (Set.injOn_iff_injective.2 h.isEmbedding.injective hx' h.mem_source ?_)
      simp [Prod.ext_iff, h.apply_self, h.fst_apply x' hx', hp, h0, hw0]
    · exact Or.inl (Or.inr ⟨hx', hp, h0, norm_pos_iff.2 hw0, hw⟩)
  · by_cases hz0 : (φ x').2.1 = 0
    · refine Or.inr (Set.injOn_iff_injective.2 h.isEmbedding.injective hx' h.mem_source ?_)
      simp [Prod.ext_iff, h.apply_self, h.fst_apply x' hx', hp, h0, hz0]
    · exact Or.inl (Or.inl ⟨hx', hp, h0, norm_pos_iff.2 hz0, hz⟩)

/-- Near the node of a node chart, the points of the fibre through the node with small
coordinates `z`, `w` lie in any given neighbourhood of the node. -/
private theorem exists_forall_mem_of_mem_nhds {N : Set X} (hN : N ∈ nhds x) :
    ∃ ε > 0, ∀ x' ∈ U, proj x' = proj x → ‖(φ x').2.1‖ < ε → ‖(φ x').2.2‖ < ε → x' ∈ N := by
  have hN' : Subtype.val ⁻¹' N ∈ nhds (⟨x, h.mem_source⟩ : U) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hN
  rw [h.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at hN'
  obtain ⟨S, hS, hSN⟩ := hN'
  have hS' : (fun q : ℂ × ℂ ↦ (proj x, q)) ⁻¹' S ∈ nhds (0 : ℂ × ℂ) := by
    refine (by fun_prop : Continuous fun q : ℂ × ℂ ↦ (proj x, q)).continuousAt.preimage_mem_nhds ?_
    simpa only [Set.domRestrict_apply, h.apply_self, Prod.mk_zero_zero] using hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS'
  refine ⟨ε, hε, fun x' hx' hp hz hw ↦ ?_⟩
  have hq : (φ x').2 ∈ Metric.ball (0 : ℂ × ℂ) ε := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt hz hw
  have hφ : φ x' ∈ S := by
    have hq' := hball hq
    rwa [Set.mem_preimage, ← hp, ← h.fst_apply x' hx'] at hq'
  exact hSN (show U.domRestrict φ ⟨x', hx'⟩ ∈ S from hφ)

/-- For every neighbourhood `N` of the node of a node chart, both branches of the fibre through
the node lie in `N` for some radius `0 < r ≤ 1`. -/
theorem exists_nodeZBranch_union_nodeWBranch_subset {N : Set X} (hN : N ∈ nhds x) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ nodeZBranch proj U φ x r ∪ nodeWBranch proj U φ x r ⊆ N := by
  obtain ⟨ε, hε, hN'⟩ := h.exists_forall_mem_of_mem_nhds hN
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ?_⟩
  rintro x' (⟨hx', hp, hw, -, hz⟩ | ⟨hx', hp, hz, -, hw⟩)
  · exact hN' x' hx' hp (hz.trans_le (min_le_left _ _)) (by simpa [hw] using hε)
  · exact hN' x' hx' hp (by simpa [hz] using hε) (hw.trans_le (min_le_left _ _))

open Set Filter Topology Metric in
/-- **A disc through a node fills a branch.** Let `g` be a continuous map from the closed disc
`closedBall 0 ρ` of `ℂ`, `ρ > 0`, into the fibre of `proj` through the node `x` of a node chart,
with `g 0 = x` and `g s ≠ x` for `s ≠ 0`, such that the image of the punctured open disc
`ball 0 ρ \ {0}` is a neighbourhood within that fibre of the image of each of its points. Then for
some `r > 0` that image contains the branch `nodeZBranch proj U φ x r` or the branch
`nodeWBranch proj U φ x r`. -/
theorem exists_nodeBranch_subset_image [T2Space X] {g : ℂ → X}
    {ρ : ℝ} (hρ : 0 < ρ) (hg : ContinuousOn g (closedBall 0 ρ)) (hg0 : g 0 = x)
    (hF : ∀ s ∈ closedBall (0 : ℂ) ρ, proj (g s) = proj x)
    (hne : ∀ s ∈ closedBall (0 : ℂ) ρ, s ≠ 0 → g s ≠ x)
    (hopen : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 →
      g '' (ball 0 ρ \ {0}) ∈ 𝓝[proj ⁻¹' {proj x}] (g s)) :
    ∃ r > 0, nodeZBranch proj U φ x r ⊆ g '' (ball 0 ρ \ {0}) ∨
      nodeWBranch proj U φ x r ⊆ g '' (ball 0 ρ \ {0}) := by
  set D := g '' (ball 0 ρ \ {0})
  -- The image of the circle `‖s‖ = ρ` is compact and misses the node.
  have hK : IsCompact (g '' sphere 0 ρ) :=
    (isCompact_sphere 0 ρ).image_of_continuousOn (hg.mono sphere_subset_closedBall)
  have hxK : x ∉ g '' sphere 0 ρ := by
    rintro ⟨s, hs, hsx⟩
    refine hne s (sphere_subset_closedBall hs) ?_ hsx
    rintro rfl
    exact hρ.ne (by simpa using hs)
  obtain ⟨r, hr, -, hsub⟩ :=
    h.exists_nodeZBranch_union_nodeWBranch_subset (hK.isClosed.isOpen_compl.mem_nhds hxK)
  have hDc : IsClosed (g '' closedBall 0 ρ) :=
    ((isCompact_closedBall 0 ρ).image_of_continuousOn hg).isClosed
  -- A preconnected subset of the fibre that misses the node and the image of the circle, and
  -- meets `D`, lies in `D`.
  have hfill {T : Set X} (hT : IsPreconnected T) (hTF : T ⊆ proj ⁻¹' {proj x}) (hxT : x ∉ T)
      (hTK : T ⊆ (g '' sphere 0 ρ)ᶜ) (hTD : (T ∩ D).Nonempty) : T ⊆ D := by
    -- The points of `T` in the image of the closed disc are images of the punctured open disc.
    have hin {y : X} (hy : y ∈ T) (hyc : y ∈ g '' closedBall 0 ρ) : y ∈ D := by
      obtain ⟨s, hs, rfl⟩ := hyc
      refine ⟨s, ⟨?_, ?_⟩, rfl⟩
      · refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hs) fun hρs ↦ hTK hy ⟨s, ?_, rfl⟩)
        exact mem_sphere.2 hρs
      · rintro rfl
        exact hxT (hg0 ▸ hy)
    have hsub := hT.subset_of_mem_nhdsWithin hDc (fun y ⟨hy, hyc⟩ ↦ by
        obtain ⟨s, ⟨hs, hs0⟩, rfl⟩ := hin hy hyc
        exact mem_of_superset (nhdsWithin_mono _ hTF (hopen s hs hs0))
          (image_mono (sdiff_subset.trans ball_subset_closedBall)))
      (hTD.mono (inter_subset_inter_right _
        (image_mono (sdiff_subset.trans ball_subset_closedBall))))
    exact fun y hy ↦ hin hy (hsub hy)
  -- Near `0`, `g` takes values in the two branches and the node.
  have hT : Tendsto g (𝓝 0) (𝓝[proj ⁻¹' {proj x}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg0 ▸ hg.continuousAt (closedBall_mem_nhds 0 hρ), ?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hρ] with s hs using hF s hs
  obtain ⟨s, ⟨hsB, hsb⟩, hs0⟩ := ((hT.eventually
    (h.nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin hr)).and (ball_mem_nhds (0 : ℂ) hρ)
    |>.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℂ))
  have hsD : g s ∈ D := ⟨s, ⟨hsb, hs0⟩, rfl⟩
  refine ⟨r, hr, ?_⟩
  rcases hsB with (hZ | hW) | hx
  · exact .inl <| hfill h.isPreconnected_nodeZBranch (fun y hy ↦ (mem_nodeZBranch_iff.1 hy).2.1)
      h.notMem_nodeZBranch
      (fun y hy ↦ hsub (.inl hy)) ⟨g s, hZ, hsD⟩
  · exact .inr <| hfill h.isPreconnected_nodeWBranch (fun y hy ↦ (mem_nodeWBranch_iff.1 hy).2.1)
      h.notMem_nodeWBranch
      (fun y hy ↦ hsub (.inr hy)) ⟨g s, hW, hsD⟩
  · exact absurd hx (hne s (ball_subset_closedBall hsb) hs0)

end IsNodeChart

end IsNodeChartBranch

end SymplecticGeometry

end
