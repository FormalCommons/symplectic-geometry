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
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Connected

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
* The fibre of a node chart through its node is two branches meeting at the node: the branches
  are disjoint (`SymplecticGeometry.disjoint_nodeZBranch_nodeWBranch`), miss the node
  (`IsNodeChart.notMem_nodeZBranch`, `IsNodeChart.notMem_nodeWBranch`), are preconnected
  (`IsNodeChart.isPreconnected_nodeZBranch`, `IsNodeChart.isPreconnected_nodeWBranch`) and open
  in the fibre (`IsNodeChart.exists_isOpen_inter_eq_nodeZBranch`,
  `IsNodeChart.exists_isOpen_inter_eq_nodeWBranch`); with the node they form a neighbourhood of
  the node in the fibre (`IsNodeChart.nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin`), and
  they lie in any given neighbourhood of the node for small `r`
  (`IsNodeChart.exists_nodeZBranch_union_nodeWBranch_subset`).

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

/-! The statements below use only the topological fields of a node chart; they are stated with
these as hypotheses so that they also apply to the chart with `z` and `w` exchanged. -/

variable {V : Set B} {t : B → ℂ}

private theorem mem_nodeModel_of_mem (him : φ '' U = nodeModel V t) (hx' : x' ∈ U) :
    φ x' ∈ nodeModel V t :=
  him ▸ Set.mem_image_of_mem φ hx'

private theorem gluingParam_eq_zero_aux (hx : x ∈ U) (him : φ '' U = nodeModel V t)
    (hself : φ x = (proj x, 0, 0)) : t (proj x) = 0 := by
  have h := mem_nodeModel_of_mem him hx
  rw [hself, mem_nodeModel_iff] at h
  simpa using h.2.2.2.symm

private theorem mul_eq_zero_of_proj_eq (hx : x ∈ U) (him : φ '' U = nodeModel V t)
    (hfst : ∀ x' ∈ U, (φ x').1 = proj x') (hself : φ x = (proj x, 0, 0)) (hx' : x' ∈ U)
    (hp : proj x' = proj x) : (φ x').2.1 * (φ x').2.2 = 0 := by
  rw [(mem_nodeModel_of_mem him hx').2.2.2, hfst x' hx', hp,
    gluingParam_eq_zero_aux hx him hself]

variable [TopologicalSpace B] [TopologicalSpace X]

private theorem exists_isOpen_inter_eq_nodeZBranch_aux (hU : IsOpen U) (hx : x ∈ U)
    (he : Topology.IsEmbedding (U.domRestrict φ)) (him : φ '' U = nodeModel V t)
    (hfst : ∀ x' ∈ U, (φ x').1 = proj x') (hself : φ x = (proj x, 0, 0)) :
    ∃ O : Set X, IsOpen O ∧ O ∩ proj ⁻¹' {proj x} = nodeZBranch proj U φ x r := by
  have hc : ContinuousOn φ U := continuousOn_iff_continuous_domRestrict.2 he.continuous
  refine ⟨U ∩ φ ⁻¹' {p | 0 < ‖p.2.1‖ ∧ ‖p.2.1‖ < r}, hc.isOpen_inter_preimage hU
    ((isOpen_lt continuous_const continuous_snd.fst.norm).inter
      (isOpen_lt continuous_snd.fst.norm continuous_const)),
    ?_⟩
  ext x'
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    mem_nodeZBranch_iff]
  constructor
  · rintro ⟨⟨hx', h0, hr⟩, hp⟩
    refine ⟨hx', hp, ?_, h0, hr⟩
    exact (mul_eq_zero.1 (mul_eq_zero_of_proj_eq hx him hfst hself hx' hp)).resolve_left
      (norm_pos_iff.1 h0)
  · rintro ⟨hx', hp, -, h0, hr⟩
    exact ⟨⟨hx', h0, hr⟩, hp⟩

private theorem isPreconnected_nodeZBranch_aux (he : Topology.IsEmbedding (U.domRestrict φ))
    (him : φ '' U = nodeModel V t) (hfst : ∀ x' ∈ U, (φ x').1 = proj x')
    (hV : proj x ∈ V) (ht : t (proj x) = 0) :
    IsPreconnected (nodeZBranch proj U φ x r) := by
  rcases le_or_gt r 0 with hr | hr₀
  · convert isPreconnected_empty
    exact Set.eq_empty_of_forall_notMem fun x' ⟨_, _, _, h0, hr'⟩ ↦ (h0.trans hr').not_ge hr
  -- `nodeModel` already bounds `‖z‖` by `1`, so the radius may be cut down to `min r 1`.
  have hmin : nodeZBranch proj U φ x r = nodeZBranch proj U φ x (min r 1) := by
    ext x'
    simp only [mem_nodeZBranch_iff, lt_min_iff]
    exact ⟨fun ⟨hx', hp, hw, h0, hr'⟩ ↦ ⟨hx', hp, hw, h0, hr', (mem_nodeModel_of_mem him hx').2.1⟩,
      fun ⟨hx', hp, hw, h0, hr', _⟩ ↦ ⟨hx', hp, hw, h0, hr'⟩⟩
  have hs₀ : 0 < min r 1 := lt_min hr₀ one_pos
  have hs₁ : min r 1 ≤ 1 := min_le_right r 1
  rw [hmin]
  generalize min r 1 = s at hs₀ hs₁ ⊢
  set P : Set (B × ℂ × ℂ) := {p | p.1 = proj x ∧ p.2.2 = 0 ∧ 0 < ‖p.2.1‖ ∧ ‖p.2.1‖ < s}
  have hA : nodeZBranch proj U φ x s = Subtype.val '' (U.domRestrict φ ⁻¹' P) := by
    ext x'
    constructor
    · rintro ⟨hx', hp, h⟩
      refine ⟨⟨x', hx'⟩, ?_, rfl⟩
      rw [Set.mem_preimage, Set.domRestrict_apply]
      exact ⟨(hfst x' hx').trans hp, h⟩
    · rintro ⟨⟨x', hx'⟩, hP, rfl⟩
      rw [Set.mem_preimage, Set.domRestrict_apply] at hP
      exact ⟨hx', (hfst x' hx').symm.trans hP.1, hP.2⟩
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
    rw [Set.range_domRestrict, him]
    rintro p ⟨hp1, hp2, -, hr⟩
    refine ⟨hp1 ▸ hV, hr.trans_le hs₁, by rw [hp2, norm_zero]; exact one_pos, ?_⟩
    rw [hp2, mul_zero, hp1, ht]
  rw [hA, Topology.IsInducing.subtypeVal.isPreconnected_image,
    ← he.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hPM, hP]
  exact ((isConnected_ball_sdiff_singleton
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ) hs₀).image _
    (by fun_prop : Continuous fun z : ℂ ↦ (proj x, z, (0 : ℂ))).continuousOn).isPreconnected

private theorem exists_forall_mem_of_mem_nhds (hx : x ∈ U)
    (he : Topology.IsEmbedding (U.domRestrict φ)) (hfst : ∀ x' ∈ U, (φ x').1 = proj x')
    (hself : φ x = (proj x, 0, 0)) {N : Set X} (hN : N ∈ nhds x) :
    ∃ ε > 0, ∀ x' ∈ U, proj x' = proj x → ‖(φ x').2.1‖ < ε → ‖(φ x').2.2‖ < ε → x' ∈ N := by
  have hN' : Subtype.val ⁻¹' N ∈ nhds (⟨x, hx⟩ : U) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hN
  rw [he.isInducing.nhds_eq_comap, Filter.mem_comap] at hN'
  obtain ⟨S, hS, hSN⟩ := hN'
  have hS' : (fun q : ℂ × ℂ ↦ (proj x, q)) ⁻¹' S ∈ nhds (0 : ℂ × ℂ) := by
    refine (by fun_prop : Continuous fun q : ℂ × ℂ ↦ (proj x, q)).continuousAt.preimage_mem_nhds ?_
    simpa only [Set.domRestrict_apply, hself, Prod.mk_zero_zero] using hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS'
  refine ⟨ε, hε, fun x' hx' hp hz hw ↦ ?_⟩
  have hq : (φ x').2 ∈ Metric.ball (0 : ℂ × ℂ) ε := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt hz hw
  have h : φ x' ∈ S := by
    have h := hball hq
    rwa [Set.mem_preimage, ← hp, ← hfst x' hx'] at h
  exact hSN (show U.domRestrict φ ⟨x', hx'⟩ ∈ S from h)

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
theorem gluingParam_eq_zero : t (proj x) = 0 :=
  gluingParam_eq_zero_aux h.mem_source h.image_eq h.apply_self

/-- The chart `φ` followed by the exchange of `z` and `w` sends `U` onto the same model. -/
private theorem image_swap_eq :
    (fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1)) '' U = nodeModel V t := by
  have : (fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1)) =
      (fun p : B × ℂ × ℂ ↦ (p.1, p.2.2, p.2.1)) ∘ φ := rfl
  rw [this, Set.image_comp, h.image_eq]
  ext ⟨b, z, w⟩
  simp only [Set.mem_image, mem_nodeModel_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨b, w, z, ⟨hb, hw, hz, hwz⟩, rfl, rfl, rfl⟩
    exact ⟨hb, hz, hw, by rw [mul_comm, hwz]⟩
  · rintro ⟨hb, hz, hw, hzw⟩
    exact ⟨b, w, z, ⟨hb, hw, hz, by rw [mul_comm, hzw]⟩, rfl, rfl, rfl⟩

private theorem isEmbedding_swap :
    Topology.IsEmbedding (U.domRestrict fun x' ↦ ((φ x').1, (φ x').2.2, (φ x').2.1)) :=
  ((Homeomorph.refl B).prodCongr (Homeomorph.prodComm ℂ ℂ)).isEmbedding.comp h.isEmbedding

/-- The node of a node chart is not on its branch `w = 0`. -/
theorem notMem_nodeZBranch : x ∉ nodeZBranch proj U φ x r := fun hx ↦
  hx.2.2.2.1.ne' (by simp [h.apply_self])

/-- The node of a node chart is not on its branch `z = 0`. -/
theorem notMem_nodeWBranch : x ∉ nodeWBranch proj U φ x r := fun hx ↦
  hx.2.2.2.1.ne' (by simp [h.apply_self])

/-- The branch `w = 0` of the fibre through the node of a node chart is open in the fibre. -/
theorem exists_isOpen_inter_eq_nodeZBranch :
    ∃ O : Set X, IsOpen O ∧ O ∩ proj ⁻¹' {proj x} = nodeZBranch proj U φ x r :=
  exists_isOpen_inter_eq_nodeZBranch_aux h.isOpen_source h.mem_source h.isEmbedding h.image_eq
    h.fst_apply h.apply_self

/-- The branch `z = 0` of the fibre through the node of a node chart is open in the fibre. -/
theorem exists_isOpen_inter_eq_nodeWBranch :
    ∃ O : Set X, IsOpen O ∧ O ∩ proj ⁻¹' {proj x} = nodeWBranch proj U φ x r :=
  nodeWBranch_eq_nodeZBranch_swap (proj := proj) ▸
    exists_isOpen_inter_eq_nodeZBranch_aux h.isOpen_source h.mem_source h.isEmbedding_swap
      h.image_swap_eq h.fst_apply (by simp [h.apply_self])

/-- The branch `w = 0` of the fibre through the node of a node chart is preconnected. -/
theorem isPreconnected_nodeZBranch :
    IsPreconnected (nodeZBranch proj U φ x r) :=
  isPreconnected_nodeZBranch_aux h.isEmbedding h.image_eq h.fst_apply h.proj_mem
    h.gluingParam_eq_zero

/-- The branch `z = 0` of the fibre through the node of a node chart is preconnected. -/
theorem isPreconnected_nodeWBranch :
    IsPreconnected (nodeWBranch proj U φ x r) :=
  nodeWBranch_eq_nodeZBranch_swap (proj := proj) ▸
    isPreconnected_nodeZBranch_aux h.isEmbedding_swap h.image_swap_eq h.fst_apply h.proj_mem
      h.gluingParam_eq_zero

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
  rcases mul_eq_zero.1 (mul_eq_zero_of_proj_eq h.mem_source h.image_eq h.fst_apply h.apply_self
    hx' hp) with h0 | h0
  · by_cases hw0 : (φ x').2.2 = 0
    · refine Or.inr (Set.injOn_iff_injective.2 h.isEmbedding.injective hx' h.mem_source ?_)
      simp [Prod.ext_iff, h.apply_self, h.fst_apply x' hx', hp, h0, hw0]
    · exact Or.inl (Or.inr ⟨hx', hp, h0, norm_pos_iff.2 hw0, hw⟩)
  · by_cases hz0 : (φ x').2.1 = 0
    · refine Or.inr (Set.injOn_iff_injective.2 h.isEmbedding.injective hx' h.mem_source ?_)
      simp [Prod.ext_iff, h.apply_self, h.fst_apply x' hx', hp, h0, hz0]
    · exact Or.inl (Or.inl ⟨hx', hp, h0, norm_pos_iff.2 hz0, hz⟩)

/-- For every neighbourhood `N` of the node of a node chart, both branches of the fibre through
the node lie in `N` for some radius `0 < r ≤ 1`. -/
theorem exists_nodeZBranch_union_nodeWBranch_subset {N : Set X} (hN : N ∈ nhds x) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ nodeZBranch proj U φ x r ∪ nodeWBranch proj U φ x r ⊆ N := by
  obtain ⟨ε, hε, hN'⟩ := exists_forall_mem_of_mem_nhds h.mem_source h.isEmbedding h.fst_apply
    h.apply_self hN
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ?_⟩
  rintro x' (⟨hx', hp, hw, -, hz⟩ | ⟨hx', hp, hz, -, hw⟩)
  · exact hN' x' hx' hp (hz.trans_le (min_le_left _ _)) (by simpa [hw] using hε)
  · exact hN' x' hx' hp (by simpa [hz] using hε) (hw.trans_le (min_le_left _ _))

end IsNodeChart

end IsNodeChartBranch

end SymplecticGeometry

end
