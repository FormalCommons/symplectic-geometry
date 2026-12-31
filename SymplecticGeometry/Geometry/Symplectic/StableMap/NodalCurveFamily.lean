/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodeChart
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.ProdMap
import TauCeti.Geometry.Manifold.Distribution.Submersion
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Families of nodal curves

The charts of the Deligne–Mumford spaces in
`SymplecticGeometry/Geometry/Symplectic/StableMap/DomainCurve.lean` are families of nodal curves
over manifolds. This file defines the underlying geometric object,
`SymplecticGeometry.NodalCurveFamily I B X Y`, a family of nodal curves over a real manifold `B`,
without marks: a proper surjection of a topological space `X` onto `B`, smooth off a closed set
of nodes, finitely many in each fibre and with the smooth points dense in each fibre, and with a
smooth family of complex structures on the fibres. The smooth locus is a manifold `Y` with an
open embedding into `X`, of dimension `dim B + 2`, on which the projection is a submersion. The
complex structure of the fibres is a complex structure on each kernel of the differential of the
projection, which near each point is the restriction of a smooth endomorphism field of the
tangent bundle of `Y`. At each smooth point the relative antilinear forms are the real linear maps
on the vertical tangent space which are antilinear for this complex structure
(`SymplecticGeometry.NodalCurveFamily.antilinearForms`). The trivial family `B × S` of a compact
Riemann surface `S` is an example; its fibre structures are the restrictions of the product field
`ContMDiffSection.tangentProdMap` of the zero field of `B` and the complex structure of `S`.

At each node the family has the local model `zw = t(b)` of a smoothed node
(`SymplecticGeometry.nodeModel`, with the node charts `SymplecticGeometry.IsNodeChart`, both in
`StableMap/NodeChart.lean`). It is the form, near a node, of the pullback along a map of
bases of a nodal family of [RobbinSalamon2006], §4. Their nodal families are holomorphic maps of
complex manifolds, so that there `t` is a holomorphic coordinate of the base; here `t` is any
smooth function on the base, and `z`, `w` are holomorphic on the fibres only. Without the model
a family could be changed in one fibre alone, by collapsing compact sets of that fibre, and the
topology that the charts induce on stable curves would not be Hausdorff. Tau Ceti has this model
as a complex analytic space over a complex base with a holomorphic parameter
(`TauCeti.ComplexAnalyticSpace.nodeChart`); the bases here are real manifolds and the families
smooth, so the model is stated as a set with a homeomorphism onto it.

## Main definitions

* `SymplecticGeometry.NodalCurveFamily I B X Y`: a family of nodal curves over a manifold `B`, with
  total space `X` and smooth locus `Y`, with this local model at its nodes.
* `SymplecticGeometry.NodalCurveFamily.fibre`, `SymplecticGeometry.NodalCurveFamily.nodes`,
  `SymplecticGeometry.NodalCurveFamily.smoothLocus`: the fibre over a point, the nodes and the
  smooth locus.
* `SymplecticGeometry.NodalCurveFamily.verticalSpace`: the vertical tangent space at a smooth
  point, the tangent space of the fibre; the field `NodalCurveFamily.verticalStructure` is its
  complex structure.
* `SymplecticGeometry.NodalCurveFamily.antilinearForms`: the relative antilinear forms at a smooth
  point, as a real vector space.
* `SymplecticGeometry.NodalCurveFamily.IsHolomorphicAt`: holomorphy at a point of a map from a
  Riemann surface into the smooth locus: real differentiable there, with a differential that takes
  vertical values and is complex linear for the complex structure of the fibre.
* `SymplecticGeometry.NodalCurveFamily.RelativeForms`: the families of real linear maps from the
  vertical tangent spaces to the tangent spaces of a manifold `M`, over `Y × M`;
  `NodalCurveFamily.smoothRelativeForms` are those that are locally restrictions of smooth
  sections of `Hom(TY, TM)` (Tau Ceti's `TauCeti.DomainDependentHomSection`), and
  `NodalCurveFamily.relativeFormsVanishingNear S` those that vanish on a neighbourhood of a set
  `S` of the total space.
* `SymplecticGeometry.NodalCurveFamily.trivial`: the trivial family of a compact Riemann surface.

## Main results

* `SymplecticGeometry.NodalCurveFamily.isClosed_nodes`,
  `SymplecticGeometry.NodalCurveFamily.isOpen_smoothLocus`: the nodes form a closed set, and the
  smooth locus is open.
* `SymplecticGeometry.NodalCurveFamily.locallyCompactSpace`: over a base modelled on a
  finite-dimensional space, an R₁ total space is locally compact.
* `SymplecticGeometry.NodalCurveFamily.finite_nodes_inter_fibre`,
  `SymplecticGeometry.NodalCurveFamily.fibre_subset_closure_smoothLocus_inter`: each fibre has
  finitely many nodes, and its smooth points are dense in it.
* `SymplecticGeometry.NodalCurveFamily.exists_isOpen_mem_secondCountableTopology`: for a base
  modelled on a second countable space, each point of the total space has a second countable
  open neighbourhood.
* `SymplecticGeometry.NodalCurveFamily.finrank_verticalSpace`: the vertical tangent spaces have
  real dimension two.
* `SymplecticGeometry.NodalCurveFamily.IsHolomorphicAt.comp`: precomposition with a map of
  Riemann surfaces whose differential is complex linear keeps holomorphy.
* `SymplecticGeometry.NodalCurveFamily.IsHolomorphicAt.comp_mdifferentiableAt`: so does
  precomposition with a holomorphic map of Riemann surfaces.
* `SymplecticGeometry.NodalCurveFamily.IsHolomorphicAt.congr_of_eventuallyEq`: holomorphy at a
  point depends only on the map near that point.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

section NodalCurveFamily

open Bundle Manifold
open scoped TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

variable (I B) in
/-- **A family of nodal curves over a manifold `B`**, with total space `X` and smooth locus `Y`.

The projection `proj : X → B` is proper and surjective. The smooth locus is a real manifold `Y`
modelled on `I.prod 𝓘(ℝ, ℂ)`, so of dimension `dim B + 2`, with an open embedding
`incl : Y → X`; the nodes are the points of `X` off its image (`NodalCurveFamily.nodes`, a
closed set). Each fibre has finitely many nodes, and its smooth points are dense in it. On `Y` the
projection is a smooth submersion, so the vertical tangent spaces, the kernels of its
differential, have real dimension two (`NodalCurveFamily.finrank_verticalSpace`): they are the
tangent spaces of the fibres.

The complex structure of the fibres is `verticalStructure`, a complex structure on each vertical
tangent space. It varies smoothly in the following sense: near each point of `Y` it is the
restriction to the vertical tangent spaces of an endomorphism field of the tangent bundle of `Y`
that is smooth there. Only these restrictions are data, so a family is determined by its
projection, its inclusion and its fibre structures. In the product `B × V`, Tau Ceti's block
structures (`TauCeti.ComplexStructureFamily.fiberBlock`) restrict in this way to their vertical
block.

At each node the family has the local model of a smoothed node (`exists_nodeChart`): a
neighbourhood of the node is homeomorphic over an open set `V` of `B` to `nodeModel V t`,
`zw = t b`, for a smooth `t`, by a map whose coordinates `z` and `w` are smooth on the smooth locus
and holomorphic on the fibres. This ties each fibre near its nodes to the nearby fibres, as in the
universal curve over the Deligne–Mumford space.

Hausdorffness and compactness of `X` are not fields; statements that need them take instance
arguments. -/
structure NodalCurveFamily (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y] where
  /-- The projection of the total space onto the base. -/
  proj : X → B
  /-- The projection is proper, so in particular continuous, with compact fibres. -/
  isProperMap_proj : IsProperMap proj
  /-- Every fibre is nonempty. -/
  surjective_proj : Function.Surjective proj
  /-- The inclusion of the smooth locus into the total space. -/
  incl : Y → X
  /-- The smooth locus is an open subset of the total space, with the subspace topology. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- Each fibre has finitely many nodes. -/
  finite_compl_range_inter_preimage : ∀ b, ((Set.range incl)ᶜ ∩ proj ⁻¹' {b}).Finite
  /-- The smooth points of each fibre are dense in it. -/
  preimage_subset_closure : ∀ b, proj ⁻¹' {b} ⊆ closure (Set.range incl ∩ proj ⁻¹' {b})
  /-- Off the nodes, the projection is a smooth submersion. -/
  isSubmersion_proj_comp_incl : IsSubmersion (I.prod 𝓘(ℝ, ℂ)) I ∞ (proj ∘ incl)
  /-- The complex structure of the fibres, on the vertical tangent spaces. -/
  verticalStructure : ∀ y : Y,
    AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker
  /-- The fibre structures vary smoothly: near each point of the smooth locus they are the
  restrictions of an endomorphism field of the tangent bundle which is smooth there. -/
  exists_contMDiffOn_restrict : ∀ y₀ : Y, ∃ U ∈ nhds y₀,
    ∃ J : ∀ y : Y, TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y,
      ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E × ℂ) →L[ℝ] (E × ℂ))) ∞
        (fun y ↦ TotalSpace.mk' ((E × ℂ) →L[ℝ] (E × ℂ))
          (E := fun y : Y ↦ TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y)
          y (J y)) U ∧
      ∀ y ∈ U, ∀ v : (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y).ker,
        J y v = verticalStructure y v
  /-- Each node `x` has the local model of a smoothed node (`IsNodeChart`): a map `φ` over the
  base, from an open neighbourhood `U` of `x` onto `nodeModel V t` for an open set `V` and a
  smooth `t`, which is a homeomorphism there, sends `x` to `(proj x, 0, 0)` and exactly the nodes
  in `U` to points with `z = w = 0`, and whose coordinates `(z, w)` are smooth on the smooth locus
  and holomorphic on its fibres. -/
  exists_nodeChart : ∀ x, x ∉ Set.range incl → ∃ (U : Set X) (V : Set B) (t : B → ℂ)
      (φ : X → B × ℂ × ℂ), IsNodeChart I proj incl verticalStructure x U V t φ

namespace NodalCurveFamily

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]
  (F : NodalCurveFamily I B X Y)

/-- The fibre of the family over a point `b` of the base. -/
def fibre (b : B) : Set X :=
  F.proj ⁻¹' {b}

theorem fibre_def (b : B) : F.fibre b = F.proj ⁻¹' {b} :=
  (rfl)

@[simp]
theorem mem_fibre_iff {b : B} {x : X} : x ∈ F.fibre b ↔ F.proj x = b :=
  Iff.rfl

/-- A point of the fibre over `b` projects to `b`. -/
@[simp]
theorem proj_coe_fibre {b : B} (x : F.fibre b) : F.proj x = b :=
  x.property

/-- The fibres of the family are compact. -/
theorem isCompact_fibre (b : B) : IsCompact (F.fibre b) :=
  F.isProperMap_proj.isCompact_preimage isCompact_singleton

/-- The fibres of the family are nonempty. -/
theorem nonempty_fibre (b : B) : (F.fibre b).Nonempty :=
  F.surjective_proj b

/-- The projection is continuous. -/
theorem continuous_proj : Continuous F.proj :=
  F.isProperMap_proj.continuous

include F in
/-- If the model vector space `E` of the base is finite-dimensional and the total space `X` is R₁
(for instance Hausdorff), then `X` is locally compact: the projection is proper and the base is
locally compact. -/
theorem locallyCompactSpace [FiniteDimensional ℝ E] [R1Space X] : LocallyCompactSpace X :=
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) I
  have := F.isProperMap_proj.weaklyLocallyCompactSpace
  inferInstance

/-- The smooth locus of the family, the image of `F.incl` in the total space. -/
def smoothLocus : Set X :=
  Set.range F.incl

theorem smoothLocus_def : F.smoothLocus = Set.range F.incl :=
  (rfl)

theorem mem_smoothLocus_iff {x : X} : x ∈ F.smoothLocus ↔ ∃ y, F.incl y = x :=
  Iff.rfl

/-- The smooth locus is open. -/
theorem isOpen_smoothLocus : IsOpen F.smoothLocus :=
  F.isOpenEmbedding_incl.isOpen_range

/-- The nodes of the family: the points of the total space off the smooth locus. -/
def nodes : Set X :=
  F.smoothLocusᶜ

theorem nodes_def : F.nodes = F.smoothLocusᶜ :=
  (rfl)

theorem mem_nodes_iff {x : X} : x ∈ F.nodes ↔ ∀ y, F.incl y ≠ x := by
  simp [nodes_def, smoothLocus_def]

/-- The set of nodes is closed. -/
theorem isClosed_nodes : IsClosed F.nodes :=
  F.isOpen_smoothLocus.isClosed_compl

/-- Each fibre has finitely many nodes. -/
theorem finite_nodes_inter_fibre (b : B) : (F.nodes ∩ F.fibre b).Finite := by
  rw [nodes_def, smoothLocus_def, fibre_def]
  exact F.finite_compl_range_inter_preimage b

/-- The smooth points of each fibre are dense in it. -/
theorem fibre_subset_closure_smoothLocus_inter (b : B) :
    F.fibre b ⊆ closure (F.smoothLocus ∩ F.fibre b) := by
  rw [smoothLocus_def, fibre_def]
  exact F.preimage_subset_closure b

include F in
/-- **Every point of the total space has a second countable open neighbourhood**, for a base
modelled on a second countable space `H`. -/
theorem exists_isOpen_mem_secondCountableTopology [SecondCountableTopology H] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SecondCountableTopology U := by
  -- At a smooth point, take the image of a chart domain of the smooth locus. At a node, take the
  -- points of a node chart's domain that lie over a chart domain of the base: the node chart
  -- embeds them into the product of that chart domain with `ℂ × ℂ`.
  by_cases hx : x ∈ Set.range F.incl
  · obtain ⟨y, rfl⟩ := hx
    let e := chartAt (ModelProd H ℂ) y
    have : SecondCountableTopology (ModelProd H ℂ) :=
      inferInstanceAs (SecondCountableTopology (H × ℂ))
    have := e.secondCountableTopology_source
    refine ⟨F.incl '' e.source, F.isOpenEmbedding_incl.isOpenMap _ e.open_source,
      ⟨y, mem_chart_source _ y, rfl⟩, ?_⟩
    exact (F.isOpenEmbedding_incl.isEmbedding.homeomorphImage e.source).symm.isEmbedding
      |>.secondCountableTopology
  · obtain ⟨U, V, t, φ, h⟩ := F.exists_nodeChart x hx
    let S := (chartAt H (F.proj x)).source
    have := (chartAt H (F.proj x)).secondCountableTopology_source
    have hS : IsOpen (F.proj ⁻¹' S) :=
      (chartAt H (F.proj x)).open_source.preimage F.continuous_proj
    refine ⟨U ∩ F.proj ⁻¹' S, h.isOpen_source.inter hS,
      ⟨h.mem_source, mem_chart_source H (F.proj x)⟩, ?_⟩
    -- The node chart, restricted to these points, lands in `S × ℂ × ℂ`.
    have hφ := h.isEmbedding.comp
      (Topology.IsEmbedding.inclusion (Set.inter_subset_left (t := F.proj ⁻¹' S)))
    have hmem (x' : ↥(U ∩ F.proj ⁻¹' S)) :
        (U.domRestrict φ ∘ Set.inclusion Set.inter_subset_left) x' ∈
          S ×ˢ (Set.univ : Set (ℂ × ℂ)) := by
      refine ⟨?_, Set.mem_univ _⟩
      rw [Function.comp_apply, Set.domRestrict_apply, Set.coe_inclusion,
        h.fst_apply x' x'.property.1]
      exact x'.property.2
    exact ((Homeomorph.Set.prod S Set.univ).isEmbedding.comp
      (hφ.codRestrict _ hmem)).secondCountableTopology

/-- The vertical tangent space at a point `y` of the smooth locus: the kernel of the differential
of the projection. It is the tangent space at `y` of the fibre through `y`, and the space on which
`F.verticalStructure y` acts; it is reducible, so that the two types agree. -/
abbrev verticalSpace (y : Y) : Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, ℂ)) y) :=
  (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).ker

theorem verticalSpace_def (y : Y) :
    F.verticalSpace y = (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).ker :=
  (rfl)

theorem mem_verticalSpace_iff {y : Y} {v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y} :
    v ∈ F.verticalSpace y ↔ mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y v = 0 :=
  LinearMap.mem_ker

/-- The vertical tangent spaces have real dimension two: they are the kernels of the differential
of a submersion from a manifold of dimension `dim B + 2` to `B`. -/
theorem finrank_verticalSpace [FiniteDimensional ℝ E] (y : Y) :
    Module.finrank ℝ (F.verticalSpace y) = 2 := by
  have := (F.isSubmersion_proj_comp_incl.isContMDiffDistribution_ker_mfderiv
    (m := 0) (by simp)).finrank_eq y
  rw [Module.finrank_prod, Complex.finrank_real_complex, Nat.add_sub_cancel_left] at this
  exact this

/-- The relative antilinear forms at a point `y` of the smooth locus, with values in a real vector
space `W` with an endomorphism `J'` (a complex structure, in the cases of interest): the real
linear maps from the vertical tangent space at `y` to `W` which are antilinear for the complex
structure of the fibre and `J'`. They form a real vector space. -/
def antilinearForms (y : Y) {W : Type*} [AddCommGroup W] [Module ℝ W] (J' : W →ₗ[ℝ] W) :
    Submodule ℝ (F.verticalSpace y →ₗ[ℝ] W) :=
  complexAntilinearMaps (F.verticalStructure y).toLinearMap J'

theorem antilinearForms_def (y : Y) {W : Type*} [AddCommGroup W] [Module ℝ W] (J' : W →ₗ[ℝ] W) :
    F.antilinearForms y J' = complexAntilinearMaps (F.verticalStructure y).toLinearMap J' :=
  (rfl)

@[simp]
theorem mem_antilinearForms_iff {y : Y} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {J' : W →ₗ[ℝ] W} {L : F.verticalSpace y →ₗ[ℝ] W} :
    L ∈ F.antilinearForms y J' ↔ ∀ v, L (F.verticalStructure y v) = -J' (L v) := by
  rw [antilinearForms_def, mem_complexAntilinearMaps]
  exact ⟨fun h v ↦ h.apply v, isComplexAntilinear_of_apply⟩

section Holomorphic

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]

/-- **Holomorphy at a point of a map from a Riemann surface into the smooth locus.** A map
`f : N → Y` from a complex curve `N` into the smooth locus of the family is holomorphic at `z`
when it is real differentiable at `z`, its differential at `z` takes values in the vertical
tangent space at `f z`, and this differential, as a map into the vertical tangent space, is
complex linear from multiplication by `i` to the complex structure `F.verticalStructure (f z)` of
the fibre. -/
def IsHolomorphicAt (f : N → Y) (z : N) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z ∧
    ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z w ∈ F.verticalSpace (f z),
      IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
        (F.verticalStructure (f z)).toLinearMap
        (LinearMap.codRestrict _
          (mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv)

theorem isHolomorphicAt_iff {f : N → Y} {z : N} :
    F.IsHolomorphicAt f z ↔
      MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z ∧
        ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z w ∈ F.verticalSpace (f z),
          IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
            (F.verticalStructure (f z)).toLinearMap
            (LinearMap.codRestrict _
              (mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) :=
  Iff.rfl

/-- A map is holomorphic at `z` exactly when it is real differentiable there, its differential
takes vertical values, and its differential sends `i • w` to the complex structure of the fibre
applied to the image of `w`. -/
theorem isHolomorphicAt_iff_mfderiv_I_smul {f : N → Y} {z : N} :
    F.IsHolomorphicAt f z ↔
      MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z ∧
        ∃ hv : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z w ∈ F.verticalSpace (f z),
          ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z (Complex.I • w) =
            F.verticalStructure (f z) ⟨_, hv w⟩ := by
  refine F.isHolomorphicAt_iff.trans (and_congr_right fun _ ↦ exists_congr fun hv ↦ ?_)
  refine ⟨fun h w ↦ congrArg Subtype.val (h.apply w), fun h ↦ isComplexLinear_of_apply fun w ↦ ?_⟩
  exact Subtype.ext (h w)

namespace IsHolomorphicAt

variable {F} {f : N → Y} {z : N}

/-- A map holomorphic at a point is real differentiable there. -/
theorem mdifferentiableAt (h : F.IsHolomorphicAt f z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z :=
  (F.isHolomorphicAt_iff.1 h).1

/-- The differential at `z` of a map holomorphic at `z` takes vertical values. -/
theorem mfderiv_mem_verticalSpace (h : F.IsHolomorphicAt f z) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z w ∈ F.verticalSpace (f z) :=
  (F.isHolomorphicAt_iff.1 h).2.1 w

/-- The differential at `z` of a map holomorphic at `z`, as a map into the vertical tangent
space, is complex linear from multiplication by `i` to the complex structure of the fibre. -/
theorem isComplexLinear (h : F.IsHolomorphicAt f z) :
    IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (F.verticalStructure (f z)).toLinearMap
      (LinearMap.codRestrict _
        (mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _)
        h.mfderiv_mem_verticalSpace) :=
  (F.isHolomorphicAt_iff.1 h).2.2

/-- The differential at `z` of a map holomorphic at `z` sends `i • w` to the complex structure of
the fibre applied to the image of `w`. -/
theorem mfderiv_I_smul (h : F.IsHolomorphicAt f z) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z (Complex.I • w) =
      F.verticalStructure (f z) ⟨_, h.mfderiv_mem_verticalSpace w⟩ :=
  (F.isHolomorphicAt_iff_mfderiv_I_smul.1 h).2.2 w

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace ℂ N']

/-- **Precomposition keeps holomorphy.** If `f` is holomorphic at `g z'`, and `g : N' → N` is
real differentiable at `z'` with a differential that commutes with multiplication by `i`, then
`f ∘ g` is holomorphic at `z'`. -/
theorem comp {g : N' → N} {z' : N'} (hf : F.IsHolomorphicAt f (g z'))
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z')
    (hl : IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z').toLinearMap) :
    F.IsHolomorphicAt (f ∘ g) z' := by
  have hD := mfderiv_comp z' hf.mdifferentiableAt hg
  have hD' (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) (f ∘ g) z' w =
      mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f (g z') (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z' w) :=
    DFunLike.congr_fun hD w
  have hv (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) (f ∘ g) z' w ∈ F.verticalSpace ((f ∘ g) z') := by
    rw [hD']
    exact hf.mfderiv_mem_verticalSpace _
  refine F.isHolomorphicAt_iff_mfderiv_I_smul.2 ⟨hf.mdifferentiableAt.comp z' hg, hv, fun w ↦ ?_⟩
  have hw : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z' (Complex.I • w) =
      DistribSMul.toLinearMap ℝ ℂ Complex.I (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z' w) :=
    hl.apply w
  rw [hD', hw]
  refine (hf.mfderiv_I_smul _).trans ?_
  have he : (⟨_, hf.mfderiv_mem_verticalSpace _⟩ : F.verticalSpace (f (g z'))) = ⟨_, hv w⟩ :=
    Subtype.ext (hD' w).symm
  rw [he]
  -- The base points `f (g z')` and `(f ∘ g) z'` agree by `Function.comp_apply`, but the
  -- vertical spaces at them are dependent types, which `rw` cannot change.
  rfl

/-- **Holomorphy at a point is local.** A map that agrees near `z` with a map holomorphic at `z`
is holomorphic at `z`. -/
theorem congr_of_eventuallyEq {f' : N → Y} (hf : F.IsHolomorphicAt f z) (h : f' =ᶠ[𝓝 z] f) :
    F.IsHolomorphicAt f' z := by
  have hD (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f' z w =
      mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f z w :=
    DFunLike.congr_fun h.mfderiv_eq w
  -- The vertical spaces at `f z` and at `f' z`, the same point, are dependent types, so the
  -- structures there are compared through a variable base point.
  have key : ∀ y (_ : f z = y) (a : F.verticalSpace (f z)) (a' : F.verticalSpace y),
      a.val = a'.val → (F.verticalStructure y a').val = (F.verticalStructure (f z) a).val := by
    rintro _ rfl a a' ha
    rw [Subtype.ext ha]
  have hmem : ∀ y (_ : f z = y) (u : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y),
      (u : TangentSpace (I.prod 𝓘(ℝ, ℂ)) (f z)) ∈ F.verticalSpace (f z) →
        u ∈ F.verticalSpace y := by
    rintro _ rfl u hu
    exact hu
  have hv (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, ℂ)) f' z w ∈ F.verticalSpace (f' z) :=
    hmem _ h.eq_of_nhds.symm _ ((hD w).symm ▸ hf.mfderiv_mem_verticalSpace w)
  refine F.isHolomorphicAt_iff_mfderiv_I_smul.2
    ⟨hf.mdifferentiableAt.congr_of_eventuallyEq h, hv, fun w ↦ ?_⟩
  rw [hD]
  exact (hf.mfderiv_I_smul w).trans (key _ h.eq_of_nhds.symm _ _ (hD w).symm).symm

/-- **Precomposition with a holomorphic map keeps holomorphy.** If `f` is holomorphic at `g z'`,
and `g : N' → N` is a map of Riemann surfaces that is holomorphic at `z'`, then `f ∘ g` is
holomorphic at `z'`. -/
theorem comp_mdifferentiableAt [IsManifold 𝓘(ℂ) ∞ N] [IsManifold 𝓘(ℂ) ∞ N'] {g : N' → N}
    {z' : N'} (hf : F.IsHolomorphicAt f (g z')) (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z') :
    F.IsHolomorphicAt (f ∘ g) z' := by
  refine hf.comp ?_
    (isComplexLinear_of_apply fun w ↦ hg.mfderiv_modelWithCornersSelf_smul ℝ Complex.I w)
  simpa only [modelWithCornersSelf_restrictScalars] using hg.restrictScalars ℝ

end IsHolomorphicAt

end Holomorphic

section RelativeForms

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (M : Type*) [TopologicalSpace M] [ChartedSpace H' M]

/-- The relative forms of the family with values in the tangent bundle of a manifold `M`: the
families of real linear maps from the vertical tangent space at `y` to `T_x M`, for `(y, x)` in
`Y × M`. -/
abbrev RelativeForms : Type _ :=
  ∀ q : Y × M, F.verticalSpace q.1 →ₗ[ℝ] TangentSpace I' q.2

/-- **The relative forms vanishing near a set `S`** of the total space: those for which some
neighbourhood of `S` in the total space has the property that the form is zero at `(y, x)`, for
every `x`, whenever `F.incl y` lies in it.
Equivalently, the closure in the total space of the image of their support does not meet `S`. -/
def relativeFormsVanishingNear (S : Set X) : Submodule ℝ (F.RelativeForms I' M) where
  carrier := {η | ∀ᶠ x in 𝓝ˢ S, ∀ q : Y × M, F.incl q.1 = x → η q = 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact .of_forall fun _ _ _ ↦ rfl
  add_mem' {η η'} hη hη' := by
    rw [Set.mem_ofPred_eq] at *
    exact (hη.and hη').mono fun x h q hq ↦ by simp [h.1 q hq, h.2 q hq]
  smul_mem' a {η} hη := by
    rw [Set.mem_ofPred_eq] at *
    exact hη.mono fun x h q hq ↦ by simp [h q hq]

variable {F I' M} in
theorem mem_relativeFormsVanishingNear_iff {S : Set X} {η : F.RelativeForms I' M} :
    η ∈ F.relativeFormsVanishingNear I' M S ↔
      ∀ᶠ x in 𝓝ˢ S, ∀ q : Y × M, F.incl q.1 = x → η q = 0 := by
  rw [← SetLike.mem_coe]
  exact Set.mem_ofPred_eq.to_iff

/-- A form vanishing near a set vanishes near every subset of it. -/
theorem relativeFormsVanishingNear_anti {S T : Set X} (h : S ⊆ T) :
    F.relativeFormsVanishingNear I' M T ≤ F.relativeFormsVanishingNear I' M S :=
  fun _ hη ↦ mem_relativeFormsVanishingNear_iff.mpr <|
    (mem_relativeFormsVanishingNear_iff.mp hη).filter_mono (nhdsSet_mono h)

variable {F I' M} in
/-- A relative form vanishing near a set `S` of the total space vanishes near each point `x` of
`S`: for every `x'` near `x`, it is zero at `(y, q)`, for every `q`, whenever `F.incl y = x'`. -/
theorem eventually_nhds_of_mem_relativeFormsVanishingNear {S : Set X}
    {η : F.RelativeForms I' M} (hη : η ∈ F.relativeFormsVanishingNear I' M S) {x : X}
    (hx : x ∈ S) : ∀ᶠ x' in 𝓝 x, ∀ q : Y × M, F.incl q.1 = x' → η q = 0 :=
  (mem_relativeFormsVanishingNear_iff.mp hη).filter_mono (nhds_le_nhdsSet hx)

variable [IsManifold I' ∞ M]

/-- **The smooth relative forms** with values in `TM`: the relative forms which near each point
of `Y × M` are the restrictions to the vertical tangent spaces of a smooth section of
`Hom(TY, TM)` over `Y × M`, a Tau Ceti `TauCeti.DomainDependentHomSection`. -/
def smoothRelativeForms : Submodule ℝ (F.RelativeForms I' M) where
  carrier := {η | ∀ q₀, ∃ A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤,
    ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v}
  zero_mem' q₀ := ⟨0, .of_forall fun q v ↦ by simp⟩
  add_mem' {η η'} hη hη' q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    obtain ⟨A', hA'⟩ := hη' q₀
    exact ⟨A + A', (hA.and hA').mono fun q h v ↦ by
      rw [Pi.add_apply, LinearMap.add_apply, h.1 v, h.2 v]
      simp⟩
  smul_mem' a {η} hη q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    exact ⟨a • A, hA.mono fun q h v ↦ by
      rw [Pi.smul_apply, LinearMap.smul_apply, h v]
      simp⟩

variable {F I' M} in
theorem mem_smoothRelativeForms_iff {η : F.RelativeForms I' M} :
    η ∈ F.smoothRelativeForms I' M ↔
      ∀ q₀, ∃ A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤,
        ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v :=
  Iff.rfl

/-- The restriction of a smooth section of `Hom(TY, TM)` over `Y × M` to the vertical tangent
spaces is a smooth relative form. -/
theorem restrict_mem_smoothRelativeForms
    (A : DomainDependentHomSection I' M (I.prod 𝓘(ℝ, ℂ)) Y ⊤) :
    (fun q ↦ (A.tangentHom q).toLinearMap.comp (F.verticalSpace q.1).subtype) ∈
      F.smoothRelativeForms I' M :=
  fun _ ↦ ⟨A, .of_forall fun _ _ ↦ rfl⟩

end RelativeForms

end NodalCurveFamily

section Trivial

variable [IsManifold I ∞ B] [FiniteDimensional ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

/-- The endomorphism field of `B × S` which is zero on the tangent vectors of `B` and the
complex structure of `S` on those of `S`. -/
private abbrev trivialEndomorphism :=
  (0 : ContMDiffSection I (E →L[ℝ] E) ∞
    (fun x : B ↦ TangentSpace I x →L[ℝ] TangentSpace I x)).tangentProdMap
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism

/-- The field `trivialEndomorphism` is zero on the component in `B` of a tangent vector and
multiplication by `i` on its component in `S`. -/
private theorem trivialEndomorphism_apply (p : B × S) (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) :
    trivialEndomorphism (I := I) (B := B) (S := S) p v = ((0 : E), Complex.I • (v : E × ℂ).2) := by
  rw [ContMDiffSection.tangentProdMap_apply]
  -- The first component of `ContinuousLinearMap.prodMap 0 _` vanishes by definition.
  refine Prod.ext (rfl) ?_
  exact SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (M := S) p.2 _

/-- The complex structure of `S` on the vertical tangent spaces of `B × S → B`. -/
private def trivialVerticalStructure (p : B × S) :
    AlmostComplexStructure (mfderiv (I.prod 𝓘(ℝ, ℂ)) I Prod.fst p).ker where
  toLinearMap := (trivialEndomorphism (I := I) p).toLinearMap.restrict fun v _ ↦ by
    rw [mem_ker_mfderiv_fst_iff, ContinuousLinearMap.coe_coe, trivialEndomorphism_apply]
  square_neg := by
    ext ⟨v, hv⟩
    have h := mem_ker_mfderiv_fst_iff.1 hv
    simp only [LinearMap.comp_apply, LinearMap.restrict_apply, LinearMap.neg_apply,
      LinearMap.id_apply, NegMemClass.coe_neg, ContinuousLinearMap.coe_coe,
      trivialEndomorphism_apply]
    refine (trivialEndomorphism_apply (I := I) p _).trans ?_
    -- The negation of the tangent space of `B × S` is that of `E × ℂ` by definition only.
    refine Prod.ext ?_ ?_
    · change (0 : E) = -v.1
      rw [h]
      exact neg_zero.symm
    · change Complex.I • Complex.I • v.2 = -v.2
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The complex structure `trivialVerticalStructure` is the restriction of
`trivialEndomorphism`. -/
private theorem trivialVerticalStructure_apply (p : B × S)
    (v : (mfderiv (I.prod 𝓘(ℝ, ℂ)) I Prod.fst p).ker) :
    (trivialVerticalStructure p v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) =
      trivialEndomorphism (I := I) p v :=
  (rfl)

variable (I B S) in
/-- **The trivial family** `B × S → B` of a compact Riemann surface `S` over a manifold `B`: it has
no nodes, and the complex structure of every fibre is that of `S`. -/
def NodalCurveFamily.trivial [CompactSpace S] [Nonempty S] :
    NodalCurveFamily I B (B × S) (B × S) where
  proj := Prod.fst
  isProperMap_proj := isProperMap_fst_of_compactSpace
  surjective_proj := Prod.fst_surjective
  incl := id
  isOpenEmbedding_incl := .id
  finite_compl_range_inter_preimage b := by simp
  preimage_subset_closure b := by simpa using subset_closure
  isSubmersion_proj_comp_incl := isSubmersion_fst
  verticalStructure := trivialVerticalStructure
  exists_contMDiffOn_restrict _ := ⟨Set.univ, Filter.univ_mem, trivialEndomorphism,
    (trivialEndomorphism (I := I) (B := B) (S := S)).contMDiff.contMDiffOn,
    fun p _ v ↦ (trivialVerticalStructure_apply p v).symm⟩
  exists_nodeChart x hx := (hx ⟨x, rfl⟩).elim

variable [CompactSpace S] [Nonempty S]

@[simp]
theorem NodalCurveFamily.trivial_proj : (NodalCurveFamily.trivial I B S).proj = Prod.fst :=
  (rfl)

@[simp]
theorem NodalCurveFamily.trivial_incl : (NodalCurveFamily.trivial I B S).incl = id :=
  (rfl)

/-- The vertical tangent vectors of the trivial family are those with zero component in `B`. -/
theorem NodalCurveFamily.mem_trivial_verticalSpace_iff {p : B × S}
    {v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p} :
    v ∈ (NodalCurveFamily.trivial I B S).verticalSpace p ↔ (v : E × ℂ).1 = 0 :=
  mem_ker_mfderiv_fst_iff

/-- The complex structure of the fibres of the trivial family is that of `S`: on a vertical
tangent vector it is multiplication by `i` on the component in `S`. -/
theorem NodalCurveFamily.trivial_verticalStructure_apply (p : B × S)
    (v : (NodalCurveFamily.trivial I B S).verticalSpace p) :
    ((NodalCurveFamily.trivial I B S).verticalStructure p v :
        TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) =
      ((0 : E), Complex.I • ((v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) : E × ℂ).2) :=
  (trivialVerticalStructure_apply p v).trans (trivialEndomorphism_apply (I := I) p _)

/-- The trivial family has every point smooth. -/
@[simp]
theorem NodalCurveFamily.trivial_smoothLocus :
    (NodalCurveFamily.trivial I B S).smoothLocus = Set.univ := by
  rw [NodalCurveFamily.smoothLocus_def, NodalCurveFamily.trivial_incl, Set.range_id]

/-- The trivial family has no nodes. -/
@[simp]
theorem NodalCurveFamily.trivial_nodes : (NodalCurveFamily.trivial I B S).nodes = ∅ := by
  rw [NodalCurveFamily.nodes_def, NodalCurveFamily.trivial_smoothLocus, Set.compl_univ]

end Trivial

end NodalCurveFamily

end SymplecticGeometry

end
