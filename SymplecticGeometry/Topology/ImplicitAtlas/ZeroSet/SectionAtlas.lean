/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Core
public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.BoundaryChart
import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.InteriorChart

/-!
# The implicit atlas on the zeros of a section

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a smooth vector bundle with
finite-dimensional model fibre `F`, and `s` a `C¹` section of `V`. This file completes the
data and axioms `SymplecticGeometry.sectionZeroSetAtlasCore` of the atlas of `s` into an implicit
atlas with boundary, `SymplecticGeometry.sectionZeroSetAtlas`, on the zero set `{b | s b = 0}`,
of virtual dimension `dim B - dim F = (d + 1) - dim F`, whose boundary is the part of the zero set
over the boundary of `B` (Pardon, Definition 5.3.1 and Proposition 5.3.4).

## Main results

* `SymplecticGeometry.sectionZeroSetAtlas`: the atlas, with lemmas reading back each of its data
  as the definitions of `ZeroSet/Atlas.lean` and `ZeroSet/RegLocus.lean`.
* `SymplecticGeometry.isLocallyOrientable_sectionZeroSetAtlas`: it is locally orientable, since
  its isotropy groups are trivial.

The boundary axioms are those of `ZeroSet/Atlas.lean`. The local product model at a point over the
interior of `B` is `SectionThickeningIndex.exists_openPartialHomeomorph_of_mem_interior`, and at a
point over the boundary it is
`SectionThickeningIndex.exists_openPartialHomeomorph_halfSpace_of_mem_boundary`.

The assembly of the atlas and the lemmas reading back its data adapt Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.zeroSetAtlas`, `regLocus_zeroSetAtlas`,
`kuranishi_zeroSetAtlas` and `coe_footprintMap_zeroSetAtlas`, the same construction for a map on
an open subset of a vector space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1 and Proposition 5.3.4.
-/

public section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace SymplecticGeometry

open SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [T2Space B]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) B] [IsManifold (𝓡∂ (d + 1)) 1 B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : B → Type*}
  [TopologicalSpace (Bundle.TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡∂ (d + 1))]
  [DecidableEq (SectionThickeningIndex (𝓡∂ (d + 1)) F V)]
  {s : (b : B) → V b}

variable (s) in
/-- **The implicit atlas on the zeros of a section.** For a `C¹` section `s` of a smooth vector
bundle `V` with finite-dimensional model fibre `F` over a manifold `B` modelled on the half-space
`𝓡∂ (d + 1)`, the implicit atlas with boundary on the zero set `{b | s b = 0}`, of virtual
dimension `(d + 1) - dim F`, whose boundary is the set of zeros on the boundary of `B`. Its
indices `α` are the triples of an open set `U_α ⊆ B`, a space `ℝ^{n_α}` and a smooth bundle map
`λ_α : U_α × ℝ^{n_α} → V` (`SectionThickeningIndex`), its isotropy groups are trivial, the
thickening `X_I` is the zero set of `s + ∑_(α ∈ I) λ_α` over `⋂_(α ∈ I) U_α`, the Kuranishi maps
are the coordinates `e_α`, the footprint maps forget the coordinates outside `I`, the regular
locus of `X_I` is the set of points where the thickened section is transverse to zero and, over
the boundary of `B`, so is its restriction to the boundary (`SectionThickeningIndex.regLocus`),
and `∂X_I` is the part of `X_I` over the boundary of `B`.

This is Pardon's atlas (Definition 5.3.1) with three changes: Pardon asks the zero set to be
compact, which the atlas does not need; the obstruction spaces are the spaces `ℝ^n` rather than all
finite-dimensional spaces; and Pardon's regular loci do not ask for transversality along the
boundary, without which the local product model can fail over the boundary of `B`.

Milestone: *The zero set of a section as a space with an implicit atlas* (`Z9RRD`, `TDZSB@1`),
the atlas. -/
noncomputable def sectionZeroSetAtlas
    (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b ↦ Bundle.TotalSpace.mk' F b (s b))) :
    TauCeti.ImplicitAtlasWithBoundary (fun _ : SectionThickeningIndex (𝓡∂ (d + 1)) F V ↦ Unit)
      Obstruction (fun _ ↦ 1) (fun I ↦ thickening s I) (fun _ ↦ 1) {b | s b = 0}
      {y | y.val ∈ (𝓡∂ (d + 1)).boundary B} (((d + 1 : ℕ) : ℤ) - finrank ℝ F) where
  toCore := sectionZeroSetAtlasCore s hs
  boundary := boundary s
  isClosed_boundary := isClosed_boundary
  act_mem_boundary _ _ _ hx := hx
  boundary_empty := boundary_empty
  footprintMap_mem_boundary_iff _ _ := footprintMap_mem_boundary_iff
  exists_openPartialHomeomorph _ _ h x hx := by
    rcases (𝓡∂ (d + 1)).isInteriorPoint_or_isBoundaryPoint x.val.val.1 with hb | hb
    · exact Or.inl (exists_openPartialHomeomorph_of_mem_interior h x hx hs.contMDiffAt hb)
    · exact Or.inr (exists_openPartialHomeomorph_halfSpace_of_mem_boundary h x hx hs.contMDiffAt hb)

variable (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
  (fun b ↦ Bundle.TotalSpace.mk' F b (s b)))

/-- The data and axioms of the atlas of a section other than its boundaries and product model are
`SymplecticGeometry.sectionZeroSetAtlasCore`. -/
theorem toCore_sectionZeroSetAtlas :
    (sectionZeroSetAtlas s hs).toCore = sectionZeroSetAtlasCore s hs :=
  (rfl)

/-- The identification of `X_∅` with the zero set in the atlas of a section is
`SectionThickeningIndex.baseHomeomorph`. -/
@[simp]
theorem baseHomeomorph_sectionZeroSetAtlas :
    (sectionZeroSetAtlas s hs).baseHomeomorph = baseHomeomorph s :=
  (rfl)

/-- The Kuranishi map `s_α` of the atlas of a section is `SectionThickeningIndex.kuranishi`, the
coordinate `e_α`. -/
@[simp]
theorem kuranishi_sectionZeroSetAtlas (J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V))
    (α : J) (x : thickening s J) :
    (sectionZeroSetAtlas s hs).kuranishi J α x = kuranishi s J α x :=
  (rfl)

/-- The regular locus of the atlas of a section is `SectionThickeningIndex.regLocus`. -/
@[simp]
theorem regLocus_sectionZeroSetAtlas (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    (sectionZeroSetAtlas s hs).regLocus I = regLocus s I :=
  (rfl)

/-- The footprint map `ψ_IJ` of the atlas of a section keeps the base point and the coordinates
`e_I`, as `SectionThickeningIndex.footprintMap` does. -/
@[simp]
theorem coe_footprintMap_sectionZeroSetAtlas
    {I J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (sectionZeroSetAtlas s hs).kuranishi I J) :
    ((sectionZeroSetAtlas s hs).footprintMap h x : B × ((α : I) → Obstruction α.val)) =
      (x.val.val.1, Finset.restrict₂ (π := Obstruction) h x.val.val.2) :=
  coe_footprintMap h x

/-- The boundary `∂X_I` of the atlas of a section is `SectionThickeningIndex.boundary`, the part of
`X_I` over the boundary of `B`. -/
@[simp]
theorem boundary_sectionZeroSetAtlas (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    (sectionZeroSetAtlas s hs).boundary I = boundary s I :=
  (rfl)

/-- The atlas of a section is locally orientable, since its isotropy groups are trivial. -/
theorem isLocallyOrientable_sectionZeroSetAtlas : (sectionZeroSetAtlas s hs).IsLocallyOrientable :=
  TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_subsingleton _

end SymplecticGeometry

end
