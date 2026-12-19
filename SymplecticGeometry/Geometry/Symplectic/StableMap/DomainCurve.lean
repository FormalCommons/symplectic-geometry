/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# Stable domain curves

The domain of a stable map of type `(g, n)` is a marked nodal curve in Tau Ceti's presentation by
flag pairs: finitely many compact connected Riemann surfaces, finitely many flag pairs glued to
nodes, and pairwise distinct marks, `n` of them ordered and `r` auxiliary, bundled as an object of
`TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)`. This file defines the set of
stable such curves up to isomorphism, and families of nodal curves over a manifold.

A curve is *stable of genus `g`* (`SymplecticGeometry.IsStableDomainCurve g C`) when it has
finitely many components and flag pairs, its components are Hausdorff, compact and connected
complex manifolds, the glued curve is connected, the dual graph with the component genera
`TauCeti.surfaceGenus` has arithmetic genus `g`, and the group of automorphisms fixing every mark
(`TauCeti.NodalGluing.AuxiliaryAut.ordered`) is finite. The conditions follow the pattern of the
existential in Tau Ceti's `TauCeti.effectiveClasses`, with the map dropped and with the finiteness
of the map's isotropy group (`TauCeti.NodalGluing.AuxiliaryAut.isotropy`) replaced by the
finiteness of the curve's own ordered automorphisms. So the domain of a stable map in
`effectiveClasses` need not be a stable curve: an unmarked sphere under a nonconstant map is not.

The set `SymplecticGeometry.curveModuli g n r` is the quotient of the stable curves by
isomorphism in the groupoid `unorderedAuxiliaryIsomorphismGroupoid`, whose arrows may permute
the auxiliary marks. So it is the set of points of `\bar M_{g,n+r} / S_r`, and of
`\bar M_{g,n}` when `r = 0`.

Stability is stated by the finiteness of the ordered automorphisms. For curves whose
components are all biholomorphic to the Riemann sphere, this is the stability of the dual graph
in the sense of `TauCeti.DualGraph.IsStable`
(`TauCeti.NodalGluing.AuxiliaryAut.finite_ordered_iff_isStable_dualGraph`, in
`SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.FiniteAutomorphisms`).

The charts of the Deligne–Mumford spaces are families of such curves over manifolds. The
structure `SymplecticGeometry.NodalCurveFamily I B X Y` is the underlying geometric object, a
family of nodal curves over a real manifold `B`, without marks: a proper surjection of a
topological space `X` onto `B`, smooth off a closed set of nodes, with a smooth family of complex
structures on the fibres. The smooth locus is a manifold `Y` with an open embedding into `X`, of
dimension `dim B + 2`, on which the projection is a submersion; the complex structure of the
fibres is the restriction, to the kernels of the differential of the projection, of a smooth
endomorphism field of the tangent bundle of `Y`. At each smooth point the relative antilinear
forms are the real linear maps on the vertical tangent space which are antilinear for this complex
structure (`SymplecticGeometry.NodalCurveFamily.antilinearForms`). The trivial family `B × S` of a
compact Riemann surface `S` is an example; the smoothness of its endomorphism field is proved as
in Tau Ceti's `TauCeti.ContMDiffAlmostComplexStructure.prodFamily`, with the zero endomorphism in
place of the complex structure of the base.

## Main definitions

* `SymplecticGeometry.IsStableDomainCurve g C`: the curve `C` is a stable domain curve of
  arithmetic genus `g`.
* `SymplecticGeometry.curveModuli g n r`: the stable curves of genus `g` with `n` ordered and `r`
  auxiliary marks, up to isomorphism.
* `SymplecticGeometry.curveModuli.mk`: the class of a stable curve.
* `SymplecticGeometry.NodalCurveFamily I B X Y`: a family of nodal curves over a manifold `B`, with
  total space `X` and smooth locus `Y`.
* `SymplecticGeometry.NodalCurveFamily.fibre`, `SymplecticGeometry.NodalCurveFamily.nodes`,
  `SymplecticGeometry.NodalCurveFamily.smoothLocus`: the fibre over a point, the nodes and the
  smooth locus.
* `SymplecticGeometry.NodalCurveFamily.verticalSpace`,
  `SymplecticGeometry.NodalCurveFamily.verticalStructure`: the vertical tangent space at a smooth
  point, the tangent space of the fibre, and its complex structure.
* `SymplecticGeometry.NodalCurveFamily.antilinearForms`: the relative antilinear forms at a smooth
  point, as a real vector space.
* `SymplecticGeometry.NodalCurveFamily.trivial`: the trivial family of a compact Riemann surface.

## Main results

* `SymplecticGeometry.curveModuli.mk_eq_mk_iff`: two stable curves have the same class exactly
  when they are isomorphic in the groupoid.
* `SymplecticGeometry.curveModuli.mk_eq_mk_of_hom`: an arrow of the groupoid does not change the
  class.
* `SymplecticGeometry.curveModuli.ind`: induction on the classes.
* `SymplecticGeometry.IsStableDomainCurve.arithmeticGenus_eq`: the arithmetic genus of a stable
  domain curve of genus `g` is `g`, for any choice of the finiteness and decidability instances.
* `SymplecticGeometry.NodalCurveFamily.isClosed_nodes`,
  `SymplecticGeometry.NodalCurveFamily.isOpen_smoothLocus`: the nodes form a closed set, and the
  smooth locus is open.
* `SymplecticGeometry.NodalCurveFamily.finrank_verticalSpace`: the vertical tangent spaces have
  real dimension two.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1 and Definition 9.2.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §3.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **A stable domain curve of arithmetic genus `g`.** The marked nodal curve `C` has finitely
many components and flag pairs; its components are Hausdorff, compact and connected complex
manifolds; its glued curve is connected; the dual graph, with the component genera
`TauCeti.surfaceGenus`, has arithmetic genus `g`; and it has finitely many automorphisms fixing
every mark. These follow the existential of Tau Ceti's `TauCeti.effectiveClasses`, with the map
dropped and the finiteness of its isotropy group replaced by that of the curve's own ordered
automorphisms; the domain of a stable map need not be a stable curve. -/
def IsStableDomainCurve {n r : ℕ} (g : ℕ)
    (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)) : Prop :=
  ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
    (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
    (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
    (_ : ConnectedSpace (GluedCurve C.data)),
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g ∧
      Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking)

section IsStableDomainCurve

variable {g n r : ℕ} {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}

/-- A curve is a stable domain curve of genus `g` exactly when, for some choice of the finiteness
and decidability instances, it satisfies the conditions of `IsStableDomainCurve`. -/
theorem isStableDomainCurve_iff : IsStableDomainCurve g C ↔
    ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
      (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
      (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
      (_ : ConnectedSpace (GluedCurve C.data)),
      (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g ∧
        Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) :=
  Iff.rfl

/-- **Building a stable domain curve** from instances on its components and its glued curve. -/
theorem IsStableDomainCurve.mk [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [∀ i, T2Space (C.X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i)]
    [∀ i, CompactSpace (C.X i)] [∀ i, ConnectedSpace (C.X i)]
    [ConnectedSpace (GluedCurve C.data)]
    (hg : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g)
    (hfin : Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking)) : IsStableDomainCurve g C :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, hg, hfin⟩

/-- The components of a stable domain curve are Hausdorff. -/
theorem IsStableDomainCurve.t2Space (h : IsStableDomainCurve g C) (i : C.ι) : T2Space (C.X i) := by
  obtain ⟨_, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a stable domain curve are complex manifolds. -/
theorem IsStableDomainCurve.isManifold (h : IsStableDomainCurve g C) (i : C.ι) :
    IsManifold 𝓘(ℂ) ∞ (C.X i) := by
  obtain ⟨_, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a stable domain curve are compact. -/
theorem IsStableDomainCurve.compactSpace (h : IsStableDomainCurve g C) (i : C.ι) :
    CompactSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a stable domain curve are connected. -/
theorem IsStableDomainCurve.connectedSpace (h : IsStableDomainCurve g C) (i : C.ι) :
    ConnectedSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The glued curve of a stable domain curve is connected. -/
theorem IsStableDomainCurve.connectedSpace_gluedCurve (h : IsStableDomainCurve g C) :
    ConnectedSpace (GluedCurve C.data) := by
  obtain ⟨_, _, _, _, _, _, _, _, h, -⟩ := h
  exact h

/-- **A stable domain curve of genus `g` has arithmetic genus `g`**, computed with any choice of
the finiteness and decidability instances on its components and flag pairs. -/
theorem IsStableDomainCurve.arithmeticGenus_eq [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag]
    [DecidableEq C.Flag] [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (h : IsStableDomainCurve g C) :
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hg, -⟩ := h
  convert hg

/-- A stable domain curve has finitely many automorphisms fixing every mark. -/
theorem IsStableDomainCurve.finite_ordered (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut.ordered 𝓘(ℂ) ∞ C.marking) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, hfin⟩ := h
  exact hfin

/-- A stable domain curve has finitely many automorphisms, the auxiliary marks being finitely
many (`TauCeti.NodalGluing.AuxiliaryIso.finite`). -/
theorem IsStableDomainCurve.finite_auxiliaryAut (h : IsStableDomainCurve g C) :
    Finite (AuxiliaryAut 𝓘(ℂ) ∞ C.marking) :=
  have := h.finite_ordered
  inferInstance

end IsStableDomainCurve

/-- The stable domain curves of genus `g` with `n` ordered and `r` auxiliary marks, as a full
subcategory of the groupoid `unorderedAuxiliaryIsomorphismGroupoid`. -/
abbrev StableDomainCurve (g n r : ℕ) : Type 1 :=
  (ObjectProperty.FullSubcategory
    (IsStableDomainCurve (n := n) (r := r) g : ObjectProperty
      (AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r))))

/-- **The stable domain curves up to isomorphism.** The stable domain curves of arithmetic genus
`g` with `n` ordered and `r` auxiliary marks, modulo the isomorphisms of
`unorderedAuxiliaryIsomorphismGroupoid`, which fix the ordered marks and may permute the
auxiliary ones. As a set, this is `\bar M_{g,n+r} / S_r`, and `\bar M_{g,n}` for `r = 0`. -/
def curveModuli (g n r : ℕ) : Type 1 :=
  Quotient (isIsomorphicSetoid (StableDomainCurve g n r))

namespace curveModuli

variable {g n r : ℕ} {C C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)}

/-- The class of a stable domain curve in `curveModuli g n r`. -/
def mk (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r))
    (hC : IsStableDomainCurve g C) : curveModuli g n r :=
  Quotient.mk _ ⟨C, hC⟩

/-- **Induction on the classes**: a property of the classes that holds for the class of every
stable domain curve holds for all of them. -/
@[elab_as_elim]
theorem ind {motive : curveModuli g n r → Prop} (h : ∀ C hC, motive (mk C hC))
    (x : curveModuli g n r) : motive x :=
  Quotient.ind (fun C ↦ h C.obj C.property) x

/-- Every class is the class of a stable domain curve. -/
theorem exists_mk_eq (x : curveModuli g n r) :
    ∃ C hC, mk (g := g) C hC = x :=
  ind (fun C hC ↦ ⟨C, hC, rfl⟩) x

/-- **The classes of two stable domain curves agree exactly when the curves are isomorphic** in
the groupoid `unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem mk_eq_mk_iff {hC : IsStableDomainCurve g C} {hC' : IsStableDomainCurve g C'} :
    mk C hC = mk C' hC' ↔ IsIsomorphic C C' := by
  refine Quotient.eq.trans ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ ↦ ?_⟩
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩

/-- **An arrow of the groupoid does not change the class**: an isomorphism of marked nodal curves
which fixes the ordered marks and permutes the auxiliary ones identifies their classes. -/
theorem mk_eq_mk_of_hom (hC : IsStableDomainCurve g C) (hC' : IsStableDomainCurve g C')
    (e : C ⟶ C') : mk C hC = mk C' hC' :=
  mk_eq_mk_iff.mpr ⟨asIso e⟩

end curveModuli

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
closed set). On `Y` the projection is a smooth submersion, so the vertical tangent spaces, the
kernels of its differential, have real dimension two (`NodalCurveFamily.finrank_verticalSpace`):
they are the tangent spaces of the fibres.

The complex structure of the fibres is given by a smooth endomorphism field
`verticalEndomorphism` of the tangent bundle of `Y` which preserves the vertical tangent spaces
and squares to `-1` on them; its restriction to them is `NodalCurveFamily.verticalStructure`.
Only that restriction is meaningful: the values on non-vertical vectors are an arbitrary
extension. This loses nothing, since a smooth complex structure on the vertical subbundle always
extends to such a field, by zero on a complement of the vertical subbundle. In the product
`B × V`, Tau Ceti's block structures (`TauCeti.ComplexStructureFamily.fiberBlock`) are of this
kind, with fibre structure their vertical block.

Hausdorffness and compactness of `X` are not fields; statements that need them take instance
arguments. The structure does not ask for the local model `zw = t` of Pardon's §9.1 at the nodes,
nor that the nodes be finitely many in each fibre. -/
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
  /-- Off the nodes, the projection is a smooth submersion. -/
  isSubmersion_proj_comp_incl : IsSubmersion (I.prod 𝓘(ℝ, ℂ)) I ∞ (proj ∘ incl)
  /-- A smooth endomorphism field of the tangent bundle of the smooth locus, whose restriction to
  the vertical tangent spaces is the complex structure of the fibres. -/
  verticalEndomorphism : ContMDiffSection (I.prod 𝓘(ℝ, ℂ)) ((E × ℂ) →L[ℝ] (E × ℂ)) ∞
    (fun y : Y ↦ TangentSpace (I.prod 𝓘(ℝ, ℂ)) y →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) y)
  /-- The endomorphism field preserves the vertical tangent spaces. -/
  mfderiv_verticalEndomorphism_eq_zero : ∀ y v,
    mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y v = 0 →
      mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y (verticalEndomorphism y v) = 0
  /-- On the vertical tangent spaces, the endomorphism field squares to `-1`. -/
  verticalEndomorphism_apply_apply : ∀ y v,
    mfderiv (I.prod 𝓘(ℝ, ℂ)) I (proj ∘ incl) y v = 0 →
      verticalEndomorphism y (verticalEndomorphism y v) = -v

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

/-- The fibres of the family are compact. -/
theorem isCompact_fibre (b : B) : IsCompact (F.fibre b) :=
  F.isProperMap_proj.isCompact_preimage isCompact_singleton

/-- The fibres of the family are nonempty. -/
theorem nonempty_fibre (b : B) : (F.fibre b).Nonempty :=
  F.surjective_proj b

/-- The projection is continuous. -/
theorem continuous_proj : Continuous F.proj :=
  F.isProperMap_proj.continuous

/-- The smooth locus of the family, the image of `F.incl` in the total space. -/
def smoothLocus : Set X :=
  Set.range F.incl

theorem smoothLocus_def : F.smoothLocus = Set.range F.incl :=
  (rfl)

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

/-- The vertical tangent space at a point `y` of the smooth locus: the kernel of the differential
of the projection. It is the tangent space at `y` of the fibre through `y`. -/
def verticalSpace (y : Y) : Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, ℂ)) y) :=
  LinearMap.ker (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).toLinearMap

theorem verticalSpace_def (y : Y) : F.verticalSpace y =
    LinearMap.ker (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).toLinearMap :=
  (rfl)

theorem mem_verticalSpace_iff {y : Y} {v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y} :
    v ∈ F.verticalSpace y ↔ mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y v = 0 :=
  LinearMap.mem_ker

/-- **The fibres are curves**: the vertical tangent spaces have real dimension two. -/
theorem finrank_verticalSpace [FiniteDimensional ℝ E] (y : Y) :
    Module.finrank ℝ (F.verticalSpace y) = 2 := by
  have hsurj := F.isSubmersion_proj_comp_incl.surjective_mfderiv (by simp) y
  have h := LinearMap.finrank_range_add_finrank_ker
    (mfderiv (I.prod 𝓘(ℝ, ℂ)) I (F.proj ∘ F.incl) y).toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  have h2 : Module.finrank ℝ (E × ℂ) = Module.finrank ℝ E + 2 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  -- The tangent spaces of `B` and `Y` are the model spaces `E` and `E × ℂ` only by definition.
  change Module.finrank ℝ E + Module.finrank ℝ (F.verticalSpace y) = Module.finrank ℝ (E × ℂ)
    at h
  omega

/-- **The complex structure along the fibres**: at a point `y` of the smooth locus, the restriction
of `F.verticalEndomorphism y` to the vertical tangent space, an almost complex structure on the
tangent space of the fibre through `y`. -/
def verticalStructure (y : Y) : AlmostComplexStructure (F.verticalSpace y) where
  toLinearMap := (F.verticalEndomorphism y).toLinearMap.restrict fun v hv ↦
    F.mem_verticalSpace_iff.2 (F.mfderiv_verticalEndomorphism_eq_zero y v
      (F.mem_verticalSpace_iff.1 hv))
  square_neg := by
    ext v
    simpa using F.verticalEndomorphism_apply_apply y v (F.mem_verticalSpace_iff.1 v.property)

@[simp]
theorem coe_verticalStructure_apply (y : Y) (v : F.verticalSpace y) :
    (F.verticalStructure y v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) y) = F.verticalEndomorphism y v :=
  (rfl)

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

theorem mem_antilinearForms_iff {y : Y} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {J' : W →ₗ[ℝ] W} {L : F.verticalSpace y →ₗ[ℝ] W} :
    L ∈ F.antilinearForms y J' ↔ ∀ v, L (F.verticalStructure y v) = -J' (L v) := by
  rw [antilinearForms_def, mem_complexAntilinearMaps]
  exact ⟨fun h v ↦ h.apply v, isComplexAntilinear_of_apply⟩

end NodalCurveFamily

section Trivial

variable [IsManifold I ∞ B] [FiniteDimensional ℝ E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

/-- The endomorphism field of `B × S` which is zero on the tangent vectors of `B` and the
complex structure of `S` on those of `S`. -/
private def trivialVerticalEndomorphism :
    ContMDiffSection (I.prod 𝓘(ℝ, ℂ)) ((E × ℂ) →L[ℝ] (E × ℂ)) ∞
      (fun p : B × S ↦ TangentSpace (I.prod 𝓘(ℝ, ℂ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) where
  toFun p := ContinuousLinearMap.prodMap 0
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S).toEndomorphism p.2)
  contMDiff_toFun := by
    refine (contMDiff_hom_bundle_iff (E₁ := TangentSpace (I.prod 𝓘(ℝ, ℂ)) (M := B × S))
      (E₂ := TangentSpace (I.prod 𝓘(ℝ, ℂ)) (M := B × S)) _).2 ?_
    have hsplit := contMDiff_equivTangentBundleProd (I := I) (M := B) (I' := 𝓘(ℝ, ℂ)) (M' := S)
      (n := ∞)
    have hB := (contMDiff_zeroSection ℝ (TangentSpace I (M := B)) (F := E) (IB := I)
      (n := ∞)).comp ((contMDiff_proj (TangentSpace I)).comp hsplit.fst)
    have hS := (SmoothAlmostComplexStructure.ofComplexManifold ℂ S).contMDiff_apply hsplit.snd
    exact contMDiff_equivTangentBundleProd_symm.comp (hB.prodMk hS)

/-- The endomorphism field of the trivial family is zero on the tangent vectors of `B` and
multiplication by `i` on those of `S`. -/
private theorem trivialVerticalEndomorphism_apply (p : B × S)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) :
    trivialVerticalEndomorphism p v = ((0 : E), Complex.I • (v : E × ℂ).2) := by
  -- The first component of `ContinuousLinearMap.prodMap 0 _` vanishes by definition.
  refine Prod.ext (rfl) ?_
  exact SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply (M := S) p.2 _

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
  isSubmersion_proj_comp_incl := isSubmersion_fst
  verticalEndomorphism := trivialVerticalEndomorphism
  mfderiv_verticalEndomorphism_eq_zero p v _ := by
    rw [Function.comp_id, TauCeti.mfderiv_fst_apply, trivialVerticalEndomorphism_apply]
    rfl
  verticalEndomorphism_apply_apply p v hv := by
    rw [Function.comp_id, TauCeti.mfderiv_fst_apply] at hv
    rw [trivialVerticalEndomorphism_apply, trivialVerticalEndomorphism_apply]
    rcases v with ⟨a, w⟩
    subst hv
    -- The negation of the tangent space of `B × S` is that of `E × ℂ` by definition only.
    refine Prod.ext neg_zero.symm ?_
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rfl

variable [CompactSpace S] [Nonempty S]

@[simp]
theorem NodalCurveFamily.trivial_proj : (NodalCurveFamily.trivial I B S).proj = Prod.fst :=
  (rfl)

@[simp]
theorem NodalCurveFamily.trivial_incl : (NodalCurveFamily.trivial I B S).incl = id :=
  (rfl)

/-- The complex structure of the fibres of the trivial family is that of `S`: its endomorphism
field is zero on the tangent vectors of `B` and multiplication by `i` on those of `S`. -/
theorem NodalCurveFamily.trivial_verticalEndomorphism_apply (p : B × S)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) :
    (NodalCurveFamily.trivial I B S).verticalEndomorphism p v =
      ((0 : E), Complex.I • (v : E × ℂ).2) :=
  trivialVerticalEndomorphism_apply p v

/-- The trivial family has no nodes. -/
@[simp]
theorem NodalCurveFamily.trivial_nodes : (NodalCurveFamily.trivial I B S).nodes = ∅ := by
  rw [NodalCurveFamily.nodes_def, NodalCurveFamily.smoothLocus_def, NodalCurveFamily.trivial_incl,
    Set.compl_empty_iff]
  exact Set.range_id

end Trivial

end NodalCurveFamily

end SymplecticGeometry

end
