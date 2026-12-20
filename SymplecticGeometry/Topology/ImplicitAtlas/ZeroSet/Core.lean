/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus

/-!
# The data and axioms of the atlas of a section

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a smooth vector bundle with
finite-dimensional model fibre `F`, and `s` a `C¹` section of `V`. This file assembles the
thickenings, Kuranishi maps, footprint maps and regular loci of the atlas of `s`
(`SymplecticGeometry.SectionThickeningIndex`) into a `TauCeti.ImplicitAtlas.Core` on the zero set
`{b | s b = 0}`, indexed by `SectionThickeningIndex (𝓡∂ (d + 1)) F V`, with trivial isotropy groups
(`SymplecticGeometry.sectionZeroSetAtlasCore`). It is Pardon's implicit atlas on the zero set of a
section (Definition 5.3.1) apart from its local product model over the regular loci, and except
that its regular loci `SectionThickeningIndex.regLocus` also ask for transversality along the
boundary over `∂B`.

The equivariance and freeness axioms hold because the groups are trivial, the regular loci are
open by `SectionThickeningIndex.isOpen_regLocus`, and the regular footprints cover the zero set
by the covering lemma `SectionThickeningIndex.exists_mk_zero_mem_regLocus_singleton`. The
lemmas `baseHomeomorph_sectionZeroSetAtlasCore`, `kuranishi_sectionZeroSetAtlasCore`,
`regLocus_sectionZeroSetAtlasCore` and `coe_footprintMap_sectionZeroSetAtlasCore` read each
datum back as the definitions of `ZeroSet/Atlas.lean` and `ZeroSet/RegLocus.lean`.

The boundary axioms of `TauCeti.ImplicitAtlasWithBoundary` for the boundaries
`SectionThickeningIndex.boundary` are `SectionThickeningIndex.isClosed_boundary`,
`SectionThickeningIndex.boundary_empty` and `SectionThickeningIndex.footprintMap_mem_boundary_iff`,
stated there for the same footprint maps; invariance under the trivial actions holds trivially.

The assembly adapts Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.toCore`, the same
construction for a map on an open subset of a vector space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1.
-/

public section

open Set Function Topology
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

-- Exposed so that `sectionZeroSetAtlas` (`ZeroSet/SectionAtlas.lean`) can pass the fields of this
-- structure to the chart theorems, which are stated for the definitions of `ZeroSet/Atlas.lean`.
variable (s) in
/-- **The data and axioms of the atlas of a section** `s` of `V`, other than its local product
model (Pardon, Definition 5.3.1): the `TauCeti.ImplicitAtlas.Core` on the zero set `{b | s b = 0}`
indexed by `SectionThickeningIndex (𝓡∂ (d + 1)) F V`, with trivial isotropy groups, obstruction
spaces `ℝ^{n_α}`, thickenings `X_I` (`SectionThickeningIndex.thickening`), Kuranishi maps the
coordinates `e_α`, footprint maps forgetting the coordinates outside `I`, and regular loci
`SectionThickeningIndex.regLocus`. Unlike Pardon's, these regular loci also ask, over the boundary
of `B`, for transversality along the boundary. -/
@[expose] noncomputable def sectionZeroSetAtlasCore
    (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b ↦ Bundle.TotalSpace.mk' F b (s b))) :
    TauCeti.ImplicitAtlas.Core (fun _ : SectionThickeningIndex (𝓡∂ (d + 1)) F V ↦ Unit)
      Obstruction (fun _ ↦ 1) (fun I ↦ thickening s I) (fun _ ↦ 1) {b | s b = 0} where
  baseHomeomorph := baseHomeomorph s
  kuranishi := kuranishi s
  continuous_kuranishi := continuous_kuranishi s
  kuranishi_act _ _ _ _ := rfl
  regLocus := regLocus s
  isOpen_regLocus := isOpen_regLocus hs
  act_mem_regLocus _ _ _ hx := hx
  footprintMap _ _ h := footprintMap s h
  continuous_footprintMap _ _ := continuous_footprintMap
  footprintMap_act _ _ _ _ _ _ := rfl
  footprintMap_self := footprintMap_self
  footprintMap_footprintMap _ _ _ := footprintMap_footprintMap
  kuranishi_footprintMap _ _ := kuranishi_footprintMap
  isOpen_range_footprintMap _ _ := isOpen_range_footprintMap
  range_footprintMap_inter _ _ _ := range_footprintMap_inter
  footprintMap_mem_range_iff _ _ _ := footprintMap_mem_range_iff
  isQuotientMap_footprintMap _ _ := isQuotientMap_footprintMap
  footprintMap_eq_footprintMap_iff _ _ h x y :=
    ⟨fun hxy ↦ ⟨1, rfl, by simpa using congrArg Subtype.val (footprintMap_injective h hxy)⟩,
      fun ⟨_, _, hxy⟩ ↦ congrArg _ (Subtype.ext (by simpa using hxy))⟩
  mem_regLocus_of_footprintMap_mem _ _ := mem_regLocus_of_footprintMap_mem
  eq_one_of_act_eq _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  exists_footprintMap_eq y := by
    obtain ⟨α, -, hx, hreg⟩ := exists_mk_zero_mem_regLocus_singleton y.property
      ((hs y.val).mdifferentiableAt one_ne_zero)
    exact ⟨{α}, ⟨⟨(y.val, 0), hx⟩, TauCeti.mem_kuranishiZeroSet.2 fun _ _ ↦ by simp⟩, hreg,
      Subtype.ext (by simp)⟩

variable (hs : ContMDiff (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
  (fun b ↦ Bundle.TotalSpace.mk' F b (s b)))

/-- The identification of `X_∅` with the zero set in the atlas of a section is
`SectionThickeningIndex.baseHomeomorph`. -/
@[simp]
theorem baseHomeomorph_sectionZeroSetAtlasCore :
    (sectionZeroSetAtlasCore s hs).baseHomeomorph = baseHomeomorph s :=
  (rfl)

/-- The Kuranishi map `s_α` of the atlas of a section is `SectionThickeningIndex.kuranishi`, the
coordinate `e_α`. -/
@[simp]
theorem kuranishi_sectionZeroSetAtlasCore (J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V))
    (α : J) (x : thickening s J) :
    (sectionZeroSetAtlasCore s hs).kuranishi J α x = kuranishi s J α x :=
  (rfl)

/-- The regular locus of the atlas of a section is `SectionThickeningIndex.regLocus`. -/
@[simp]
theorem regLocus_sectionZeroSetAtlasCore (I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)) :
    (sectionZeroSetAtlasCore s hs).regLocus I = regLocus s I :=
  (rfl)

/-- The footprint map `ψ_IJ` of the atlas of a section keeps the base point and the coordinates
`e_I`, as `SectionThickeningIndex.footprintMap` does. -/
@[simp]
theorem coe_footprintMap_sectionZeroSetAtlasCore
    {I J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (sectionZeroSetAtlasCore s hs).kuranishi I J) :
    ((sectionZeroSetAtlasCore s hs).footprintMap h x : B × ((α : I) → Obstruction α.val)) =
      (x.val.val.1, Finset.restrict₂ (π := Obstruction) h x.val.val.2) :=
  coe_footprintMap h x

end SymplecticGeometry

end
