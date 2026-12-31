/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Boundary
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.MappingCone
import TauCeti.Algebra.BigOperators.Finset.SDiff

/-!
# The absolute equivariant virtual complexes of a circle-equivariant implicit atlas

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a space `X` with an action
of the circle, and let `𝒮` be an `S¹`-equivariant structure on it
(`SymplecticGeometry.CircleEquivariantAtlas`). The equivariant partial virtual complex `R_IJ`
(`SymplecticGeometry.CircleEquivariantAtlas.partialVirtualComplex`) is relative to the boundary.
This file builds its absolute counterpart, as Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute` does for singular chains, from the
equivariant boundary complexes `N'_IJ` of `Circle/VirtualComplex/Boundary.lean`, and their flag
total, the absolute equivariant virtual complex, as Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute` does.

* **The absolute complexes.** `absolutePartialVirtualComplex` is the mapping cone
  `K ↦ cone (i_*)` (`CategoryTheory.NatTrans.mappingConeFunctor`) of the inclusion of the boundary
  chains `i_* : N'_IJ ⟶ R_IJ` (`boundaryPartialComplexInclusion`), a K-presheaf of cochain
  complexes on `X/S¹`. The inclusion of `R_IJ` in the cone is the restriction
  `partialVirtualComplexToAbsolute : R_IJ ⟶ cone (i_*)`, the first map of the short exact
  sequence `R_IJ ⟶ cone (i_*) ⟶ N'_IJ⟦1⟧`
  (`CategoryTheory.NatTrans.mappingConeInrShortComplex`). Where the boundary complex vanishes,
  the restriction is an isomorphism (`isIso_partialVirtualComplexToAbsolute_app_of_isZero`); so
  it is on every compact set when the boundary `∂X_J` of the thickening is empty
  (`isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`), and when the boundary `bd`
  of `X` is (`isIso_partialVirtualComplexToAbsolute_app_of_bd_eq_empty`).
* **The interval arrows.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison of boundary complexes
  multiplied by `|Γ_(J ∖ J')|⁻¹` is the interval arrow `boundaryPartialComplexArrow`, which
  commutes with the inclusions `i_*` and the interval arrows `partialVirtualComplexArrow`. The
  induced maps of mapping cones (`CategoryTheory.NatTrans.mappingConeFunctorMap`) are the
  interval arrows `absolutePartialVirtualComplexArrow` of the absolute complexes, which commute
  with the restrictions from the relative complexes.
* **The interval diagrams.** The boundary complexes and their arrows form the interval diagram
  `boundaryPartialComplexDiagram` on the subsets of `B`, and the inclusions `i_*` a map of
  interval diagrams `boundaryPartialComplexDiagramInclusion` to `partialVirtualDiagram`. Its cone
  diagram (`TopCat.KPresheaf.intervalDiagramMappingCone`) is the interval diagram
  `absolutePartialVirtualDiagram` of the absolute complexes and their arrows, and the inclusion of
  `partialVirtualDiagram` in it (`TopCat.KPresheaf.intervalDiagramMappingConeInr`) is the map of
  interval diagrams `partialVirtualDiagramToAbsolute` given by the restrictions. Building them as a
  cone diagram lets the flag total of the absolute diagram be compared with the mapping cone of the
  flag totals by `TopCat.KPresheaf.intervalDiagramTotalMappingConeIso`, with no identification
  as in the non-equivariant case
  (`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagramIsoMappingCone`).
* **The absolute virtual complex.** `absoluteVirtualComplex` is the flag total
  (`TopCat.KPresheaf.intervalDiagramTotal`) of `absolutePartialVirtualDiagram`, the equivariant
  virtual cochains `C_(S¹,vir)(−; B)`, and `virtualComplexToAbsolute` is the map of flag totals
  (`TopCat.KPresheaf.intervalDiagramTotalMap`) of `partialVirtualDiagramToAbsolute`, from the
  relative complex `virtualComplex` of `Circle/VirtualComplex/Basic.lean`. Both totals are formed at
  the degree `N = d + m_B + 1`, `m_B = dim E_B`, of the relative complex. Like the relative
  partial complexes, the boundary complexes and their cones vanish above `N`
  (`isStrictlyLE_boundaryPartialComplex_obj`, `isStrictlyLE_absolutePartialVirtualComplex_obj`):
  the cone has `N'_IJ` shifted by one, in degree `q` its term `N'^(q+1)_IJ`, which is zero for
  `q ≥ N`. So restricting the absolute partial complexes to chain degrees loses nothing.

The definitions and proofs of Tau Ceti's `absolutePartialVirtualComplex` (with
`absolutePartialVirtualComplex_obj` and `absolutePartialVirtualComplex_map`),
`partialVirtualComplexToAbsolute`,
`isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`, `boundaryPartialComplexArrow`
(with `boundaryPartialComplexArrow_self`,
`boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow` and
`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`) and
`partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow`, all in the namespace
`TauCeti.ImplicitAtlasWithBoundary`, are adapted here. The diagram `boundaryPartialComplexDiagram`
and the map `boundaryPartialComplexDiagramInclusion` follow the library's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexDiagram` and
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexDiagramInclusion`
(`SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram`). The definitions of
`absoluteVirtualComplex` (with `absoluteVirtualComplex_obj` and `absoluteVirtualComplex_map`) and
`virtualComplexToAbsolute` (with `virtualComplexToAbsolute_app`) are adapted from Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex` and
`TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`, with the truncation degree
`d + m_B + 1` in place of `d + m_B`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.4.2, with Definitions 4.2.5 and 4.2.6 and
  equation (4.2.6) for the non-equivariant complexes.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set
open TauCeti TauCeti.ImplicitAtlas Pointwise

universe u

namespace SymplecticGeometry

namespace CircleEquivariantAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-! ### The absolute complexes -/

section Complexes

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (k : Type u) [CommRing k]

/-- **The absolute equivariant partial virtual complex** of a circle-equivariant implicit atlas of
virtual dimension `d`, for `I ⊆ J ⊆ B` (Pardon, Definition 8.4.2): the mapping cone
`K ↦ cone (i_*)` of the inclusion `i_* : N'_IJ ⟶ R_IJ` of the equivariant boundary complex into
the equivariant partial virtual complex, a K-presheaf of cochain complexes on `X/S¹`. It is the
equivariant analogue of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`. -/
-- Exposed so that its values are definitionally mapping cones: the statement of
-- `partialVirtualComplexToAbsolute_app`, a map into them, typechecks only then.
@[expose]
def absolutePartialVirtualComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X)) :=
  NatTrans.mappingConeFunctor (𝒮.boundaryPartialComplexInclusion I hJB k)

/-- The value of the absolute equivariant partial virtual complex on a compact set `K` of `X/S¹` is
the mapping cone of the inclusion of the boundary chains on `K`. -/
@[simp]
theorem absolutePartialVirtualComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.absolutePartialVirtualComplex I hJB k).obj K =
      CochainComplex.mappingCone ((𝒮.boundaryPartialComplexInclusion I hJB k).app K) :=
  (rfl)

/-- The restrictions of the absolute equivariant partial virtual complex are the maps of mapping
cones induced by the restrictions of the boundary and relative complexes. -/
theorem absolutePartialVirtualComplex_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.absolutePartialVirtualComplex I hJB k).map h =
      CochainComplex.mappingCone.map _ _ ((𝒮.boundaryPartialComplex I hJB k).map h)
        ((𝒮.partialVirtualComplex I hJB k).map h)
        ((𝒮.boundaryPartialComplexInclusion I hJB k).naturality h).symm :=
  (rfl)

/-- The absolute equivariant partial virtual complexes are concentrated in the cochain degrees
`≤ d + m_B + 1`, `m_B = dim E_B`: in degree `q` the cone of `i_* : N'_IJ ⟶ R_IJ` is
`N'_IJ^(q+1) ⊞ R_IJ^q`, and both complexes are concentrated in these degrees
(`isStrictlyLE_boundaryPartialComplex_obj`, `isStrictlyLE_partialVirtualComplex_obj`). So the
degree bound `d + m_B + 1` of the relative virtual complex `virtualComplex` loses nothing of the
absolute complexes either. -/
instance isStrictlyLE_absolutePartialVirtualComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    CochainComplex.IsStrictlyLE ((𝒮.absolutePartialVirtualComplex I hJB k).obj K)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  NatTrans.isStrictlyLE_mappingConeFunctor_obj _ K

/-- **The restriction from the relative to the absolute equivariant partial complex**
`R_IJ ⟶ cone (i_*)`: the inclusion of `R_IJ` in the mapping cone, the first map of the short
exact sequence `R_IJ ⟶ cone (i_*) ⟶ N'_IJ⟦1⟧` of K-presheaves
(`CategoryTheory.NatTrans.mappingConeInr`, the first map of
`CategoryTheory.NatTrans.mappingConeInrShortComplex`). -/
def partialVirtualComplexToAbsolute :
    𝒮.partialVirtualComplex I hJB k ⟶ 𝒮.absolutePartialVirtualComplex I hJB k :=
  NatTrans.mappingConeInr (𝒮.boundaryPartialComplexInclusion I hJB k)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
/-- On a compact set `K` of `X/S¹`, the restriction from the relative to the absolute equivariant
partial complex is the inclusion `CochainComplex.mappingCone.inr` of `R_IJ(K)` in the mapping
cone. -/
theorem partialVirtualComplexToAbsolute_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    Eq (α := (𝒮.partialVirtualComplex I hJB k).obj K ⟶
        CochainComplex.mappingCone ((𝒮.boundaryPartialComplexInclusion I hJB k).app K))
      ((𝒮.partialVirtualComplexToAbsolute I hJB k).app K)
      (CochainComplex.mappingCone.inr ((𝒮.boundaryPartialComplexInclusion I hJB k).app K)) :=
  (rfl)

/-- The restriction `R_IJ ⟶ cone (i_*)` is an isomorphism on a compact set `K` of `X/S¹` where
the equivariant boundary complex `N'_IJ` vanishes: then the third term `N'_IJ(K)⟦1⟧` of the short
exact sequence `R_IJ ⟶ cone (i_*) ⟶ N'_IJ⟦1⟧` vanishes. -/
theorem isIso_partialVirtualComplexToAbsolute_app_of_isZero
    {K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ}
    (hK : IsZero ((𝒮.boundaryPartialComplex I hJB k).obj K)) :
    IsIso ((𝒮.partialVirtualComplexToAbsolute I hJB k).app K) :=
  ((NatTrans.shortExact_mappingConeInrShortComplex (𝒮.boundaryPartialComplexInclusion I hJB k)
    ).map_of_exact ((evaluation _ _).obj K)).isIso_f_iff.2
      ((shiftFunctor _ (1 : ℤ)).map_isZero hK)

/-- **For an empty boundary the relative and absolute equivariant complexes agree.** If the
boundary `∂X_J` of the thickening is empty, the restriction `R_IJ ⟶ cone (i_*)` is an isomorphism
on every compact set `K` of `X/S¹`. This is the equivariant analogue of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty`.
-/
theorem isIso_partialVirtualComplexToAbsolute_app_of_boundary_eq_empty (hJ : 𝒜.boundary J = ∅)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    IsIso ((𝒮.partialVirtualComplexToAbsolute I hJB k).app K) :=
  𝒮.isIso_partialVirtualComplexToAbsolute_app_of_isZero I hJB k
    (𝒮.isZero_boundaryPartialComplex_obj_of_boundary_eq_empty I hJB k hJ K)

/-- **For an atlas on a space without boundary the relative and absolute equivariant complexes
agree.** If `X` has empty boundary `bd`, as for an implicit atlas without boundary, the
restriction `R_IJ ⟶ cone (i_*)` is an isomorphism on every compact set `K` of `X/S¹`, although
the boundary `∂X_J` of the thickening need not be empty. -/
theorem isIso_partialVirtualComplexToAbsolute_app_of_bd_eq_empty (hbd : bd = ∅)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    IsIso ((𝒮.partialVirtualComplexToAbsolute I hJB k).app K) :=
  𝒮.isIso_partialVirtualComplexToAbsolute_app_of_isZero I hJB k
    (𝒮.isZero_boundaryPartialComplex_obj_of_bd_eq_empty I hJB k hbd K)

end Complexes

/-! ### The weighted interval arrows -/

section Arrows

variable {I J B : Finset A} (hJB : J ⊆ B) (k : Type u) [CommRing k]
  (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The interval arrow of equivariant boundary complexes** `N'_IJ ⟶ N'_I'J'`, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the comparison `boundaryPartialComplexMap` multiplied by
`|Γ_(J ∖ J')|⁻¹`, the weight of the interval arrow `partialVirtualComplexArrow`, as Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexArrow`. -/
def boundaryPartialComplexArrow {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplex I hJB k ⟶ 𝒮.boundaryPartialComplex I' (hJ'J.trans hJB) k :=
  (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J

theorem boundaryPartialComplexArrow_def {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J =
      (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J :=
  (rfl)

/-- The interval arrow of an equivariant boundary complex to itself is the identity. -/
@[simp]
theorem boundaryPartialComplexArrow_self (hIJ : I ⊆ J) :
    𝒮.boundaryPartialComplexArrow hJB k hΓ subset_rfl hIJ subset_rfl = 𝟙 _ := by
  simp [boundaryPartialComplexArrow_def]

/-- The interval arrows of equivariant boundary complexes compose, for
`I ⊆ I' ⊆ I'' ⊆ J'' ⊆ J' ⊆ J ⊆ B`: the comparisons compose and the weights multiply. -/
@[reassoc (attr := simp)]
theorem boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow {I' I'' J' J'' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') :
    𝒮.boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComplexArrow (hJ'J.trans hJB) k hΓ hI'I'' hI''J'' hJ''J' =
      𝒮.boundaryPartialComplexArrow hJB k hΓ (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) := by
  simp [boundaryPartialComplexArrow_def, smul_smul, ← Units.val_mul, ← mul_inv_rev,
    Finset.prod_sdiff_mul_prod_sdiff hJ'J hJ''J']

/-- **The inclusion of the boundary chains commutes with the interval arrows**, which carry the
same weight `|Γ_(J ∖ J')|⁻¹` on `N'` and on `R`. -/
@[reassoc]
theorem boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow {I' J' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplexInclusion I hJB k ≫
        𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J =
      𝒮.boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComplexInclusion I' (hJ'J.trans hJB) k := by
  rw [partialVirtualComplexArrow_def, boundaryPartialComplexArrow_def, Linear.comp_smul,
    Linear.smul_comp, boundaryPartialComplexInclusion_comp_partialVirtualComplexMap]

/-- **The interval arrow of absolute equivariant partial complexes**
`cone (i_*)_IJ ⟶ cone (i_*)_I'J'`, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the map of mapping cones
(`CategoryTheory.NatTrans.mappingConeFunctorMap`) induced by the interval arrows
`N'_IJ ⟶ N'_I'J'` and `R_IJ ⟶ R_I'J'`, both weighted by `|Γ_(J ∖ J')|⁻¹`, which commute with the
inclusions of the boundary chains
(`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`). -/
def absolutePartialVirtualComplexArrow {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.absolutePartialVirtualComplex I hJB k ⟶
      𝒮.absolutePartialVirtualComplex I' (hJ'J.trans hJB) k :=
  NatTrans.mappingConeFunctorMap _ _
    (𝒮.boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J)

theorem absolutePartialVirtualComplexArrow_def {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.absolutePartialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J =
      NatTrans.mappingConeFunctorMap _ _
        (𝒮.boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hJB k hΓ hII' hI'J'
          hJ'J) :=
  (rfl)

/-- On a compact set `K` of `X/S¹`, the interval arrow of absolute equivariant partial complexes
is the map of mapping cones induced by the interval arrows of the boundary and relative
complexes. -/
theorem absolutePartialVirtualComplexArrow_app {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.absolutePartialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J).app K =
      CochainComplex.mappingCone.map _ _
        ((𝒮.boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J).app K)
        ((𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J).app K)
        (NatTrans.congr_app
          (𝒮.boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow hJB k hΓ hII' hI'J'
            hJ'J) K) := by
  rw [absolutePartialVirtualComplexArrow_def, NatTrans.mappingConeFunctorMap_app]

/-- **The interval arrow of an absolute equivariant partial complex to itself is the
identity.** -/
@[simp]
theorem absolutePartialVirtualComplexArrow_self (hIJ : I ⊆ J) :
    𝒮.absolutePartialVirtualComplexArrow hJB k hΓ subset_rfl hIJ subset_rfl = 𝟙 _ := by
  simp only [absolutePartialVirtualComplexArrow_def, boundaryPartialComplexArrow_self,
    partialVirtualComplexArrow_self]
  exact NatTrans.mappingConeFunctorMap_id _

/-- **The interval arrows of absolute equivariant partial complexes compose**, for
`I ⊆ I' ⊆ I'' ⊆ J'' ⊆ J' ⊆ J ⊆ B`, as those of the boundary and relative complexes do. -/
@[reassoc (attr := simp)]
theorem absolutePartialVirtualComplexArrow_comp_absolutePartialVirtualComplexArrow
    {I' I'' J' J'' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') :
    𝒮.absolutePartialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.absolutePartialVirtualComplexArrow (hJ'J.trans hJB) k hΓ hI'I'' hI''J'' hJ''J' =
      𝒮.absolutePartialVirtualComplexArrow hJB k hΓ (hII'.trans hI'I'') hI''J''
        (hJ''J'.trans hJ'J) := by
  rw [absolutePartialVirtualComplexArrow_def, absolutePartialVirtualComplexArrow_def,
    absolutePartialVirtualComplexArrow_def]
  refine (NatTrans.mappingConeFunctorMap_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  · exact 𝒮.boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J
      hI'I'' hI''J'' hJ''J'
  · exact 𝒮.partialVirtualComplexArrow_comp_partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J
      hI'I'' hI''J'' hJ''J'

/-- **The restriction from the relative to the absolute equivariant partial complexes commutes
with the interval arrows**: the inclusion `R_IJ ⟶ cone (i_*)_IJ` followed by the interval arrow
of the absolute complexes is the interval arrow of the relative complexes followed by the
inclusion `R_I'J' ⟶ cone (i_*)_I'J'`. -/
@[reassoc]
theorem partialVirtualComplexToAbsolute_comp_absolutePartialVirtualComplexArrow
    {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplexToAbsolute I hJB k ≫
        𝒮.absolutePartialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J =
      𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.partialVirtualComplexToAbsolute I' (hJ'J.trans hJB) k := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexToAbsolute_app,
    partialVirtualComplexToAbsolute_app, absolutePartialVirtualComplexArrow_app]
  exact CochainComplex.mappingCone.inr_desc _ _ _ _

end Arrows

/-! ### The interval diagrams -/

section Diagram

variable (B : Finset A) (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The interval diagram of equivariant boundary complexes** of a finite set `B` of indices: the
equivariant boundary complex `N'_IJ` on each interval `I ⊆ J` of subsets of `B`, and the weighted
interval arrow `N'_IJ ⟶ N'_I'J'` on each inclusion of intervals `I ⊆ I' ⊆ J' ⊆ J`. -/
-- Exposed so that its values are definitionally the boundary complexes: the statement of
-- `boundaryPartialComplexDiagram_map`, a map between values, typechecks only then.
@[expose]
def boundaryPartialComplexDiagram :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
        (TopCat.of (MulAction.orbitRel.Quotient Circle X))) where
  obj x := 𝒮.boundaryPartialComplex x.unop.fst.val x.unop.snd.property k
  map {x y} f := 𝒮.boundaryPartialComplexArrow x.unop.snd.property k hΓ
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).2
  map_id _ := 𝒮.boundaryPartialComplexArrow_self _ k hΓ _
  map_comp _ _ :=
    (𝒮.boundaryPartialComplexArrow_comp_boundaryPartialComplexArrow _ k hΓ _ _ _ _ _ _).symm

@[simp]
theorem boundaryPartialComplexDiagram_obj (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒮.boundaryPartialComplexDiagram B k hΓ).obj x =
      𝒮.boundaryPartialComplex x.unop.fst.val x.unop.snd.property k :=
  (rfl)

theorem boundaryPartialComplexDiagram_map {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    (𝒮.boundaryPartialComplexDiagram B k hΓ).map f =
      𝒮.boundaryPartialComplexArrow x.unop.snd.property k hΓ
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 :=
  (rfl)

/-- **The inclusion of the boundary chains as a map of interval diagrams**: on each interval
`I ⊆ J` of subsets of `B`, the inclusion `i_* : N'_IJ ⟶ R_IJ` of the equivariant boundary complex
in the equivariant partial virtual complex, which commutes with the weighted interval arrows
(`boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow`). -/
-- Exposed so that the cone diagram of this map has, by definition, the absolute complexes as
-- values: the statement of `absolutePartialVirtualDiagram_obj` typechecks only then.
@[expose]
def boundaryPartialComplexDiagramInclusion :
    𝒮.boundaryPartialComplexDiagram B k hΓ ⟶ 𝒮.partialVirtualDiagram B k hΓ where
  app x := 𝒮.boundaryPartialComplexInclusion x.unop.fst.val x.unop.snd.property k
  naturality _ _ _ :=
    (𝒮.boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow _ k hΓ _ _ _).symm

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
theorem boundaryPartialComplexDiagramInclusion_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒮.boundaryPartialComplex x.unop.fst.val x.unop.snd.property k ⟶
        𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k)
      ((𝒮.boundaryPartialComplexDiagramInclusion B k hΓ).app x)
      (𝒮.boundaryPartialComplexInclusion x.unop.fst.val x.unop.snd.property k) :=
  (rfl)

/-- **The interval diagram of absolute equivariant partial virtual complexes** of a finite set `B`
of indices: the cone diagram (`TopCat.KPresheaf.intervalDiagramMappingCone`) of the inclusion of
the boundary chains `boundaryPartialComplexDiagramInclusion`. Its value on an interval `I ⊆ J` of
subsets of `B` is the absolute equivariant partial virtual complex `cone (i_*)_IJ`, and its arrow
on an inclusion of intervals `I ⊆ I' ⊆ J' ⊆ J` is the weighted interval arrow
`absolutePartialVirtualComplexArrow`. This is the equivariant analogue of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram`. -/
-- Exposed so that its values are definitionally the absolute partial complexes: the statement of
-- `partialVirtualDiagramToAbsolute_app`, a map into these values, typechecks only then.
@[expose]
def absolutePartialVirtualDiagram :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
        (TopCat.of (MulAction.orbitRel.Quotient Circle X))) :=
  TopCat.KPresheaf.intervalDiagramMappingCone (𝒮.boundaryPartialComplexDiagramInclusion B k hΓ)

@[simp]
theorem absolutePartialVirtualDiagram_obj (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒮.absolutePartialVirtualDiagram B k hΓ).obj x =
      𝒮.absolutePartialVirtualComplex x.unop.fst.val x.unop.snd.property k :=
  (rfl)

theorem absolutePartialVirtualDiagram_map {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    (𝒮.absolutePartialVirtualDiagram B k hΓ).map f =
      𝒮.absolutePartialVirtualComplexArrow x.unop.snd.property k hΓ
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 :=
  (rfl)

/-- **The restriction from the relative to the absolute equivariant partial complexes as a map of
interval diagrams**: the inclusion `TopCat.KPresheaf.intervalDiagramMappingConeInr` of the
partial virtual diagram into the cone diagram of the boundary chains, which on each interval
`I ⊆ J` of subsets of `B` is the inclusion `R_IJ ⟶ cone (i_*)_IJ`. -/
def partialVirtualDiagramToAbsolute :
    𝒮.partialVirtualDiagram B k hΓ ⟶ 𝒮.absolutePartialVirtualDiagram B k hΓ :=
  TopCat.KPresheaf.intervalDiagramMappingConeInr _

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
/-- The component of the restriction from the relative to the absolute equivariant partial
complexes at an interval `I ⊆ J` of subsets of `B` is the inclusion `R_IJ ⟶ cone (i_*)_IJ`. -/
theorem partialVirtualDiagramToAbsolute_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k ⟶
        𝒮.absolutePartialVirtualComplex x.unop.fst.val x.unop.snd.property k)
      ((𝒮.partialVirtualDiagramToAbsolute B k hΓ).app x)
      (𝒮.partialVirtualComplexToAbsolute x.unop.fst.val x.unop.snd.property k) := by
  ext K : 2
  rw [partialVirtualComplexToAbsolute_app]
  -- The component at `x` of the inclusion of the boundary chains is
  -- `boundaryPartialComplexInclusion` (`boundaryPartialComplexDiagramInclusion_app`); `rw`
  -- cannot use this lemma, since the type of `mappingCone.inr` depends on it.
  exact TopCat.KPresheaf.intervalDiagramMappingConeInr_app_app _ x K


/-! ### The absolute equivariant virtual complex -/

/-- **The absolute equivariant virtual complex** `C_(S¹,vir)(−; B)` of a circle-equivariant
implicit atlas with boundary of virtual dimension `d`, for a finite set `B` of indices (Pardon,
Definition 8.4.2): the K-presheaf of cochain complexes on `X/S¹` whose value on a compact set `K`
is the flag total (`TopCat.KPresheaf.intervalDiagramTotal`) of the interval diagram
`absolutePartialVirtualDiagram` of the absolute equivariant partial complexes
`cone (i_*)_IJ(K)`, `I ⊆ J ⊆ B`, with the weighted interval arrows, as Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex` is formed from singular chains. As for
the relative complex `virtualComplex`, the total is formed in the chain degrees `d + m_B + 1 - q`,
`m_B = dim E_B`, one above Tau Ceti's `d + m_B`, and extended back to the cochain degrees `q ∈ ℤ`;
the absolute partial complexes vanish above `d + m_B + 1`
(`isStrictlyLE_absolutePartialVirtualComplex_obj`), so restricting them to chain degrees loses
nothing.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the absolute equivariant
virtual cochains. -/
-- Exposed so that its values and restrictions are definitionally the extended totals
-- (`absoluteVirtualComplex_obj`, `absoluteVirtualComplex_map`).
@[expose]
def absoluteVirtualComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X)) :=
  TopCat.KPresheaf.intervalDiagramTotal (𝒮.absolutePartialVirtualDiagram B k hΓ)
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)

/-- The absolute equivariant virtual complex of a compact set `K` of `X/S¹` is the total of the
diagram of absolute equivariant partial complexes of `K` in chain degrees, extended to cochain
degrees. -/
@[simp]
theorem absoluteVirtualComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.absoluteVirtualComplex B k hΓ).obj K =
      ((TopCat.KPresheaf.intervalDiagramRestriction (𝒮.absolutePartialVirtualDiagram B k hΓ)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)).obj K).total.extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

/-- The restrictions of the absolute equivariant virtual complex are induced on the totals by the
restrictions of the absolute equivariant partial complexes. -/
theorem absoluteVirtualComplex_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.absoluteVirtualComplex B k hΓ).map h =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap
          ((TopCat.KPresheaf.intervalDiagramRestriction (𝒮.absolutePartialVirtualDiagram B k hΓ)
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)).map h))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

/-- **The restriction from the relative to the absolute equivariant virtual complex**
`C_(S¹,vir)(− rel ∂; B) ⟶ C_(S¹,vir)(−; B)`: the map of flag totals
(`TopCat.KPresheaf.intervalDiagramTotalMap`) induced by the map of interval diagrams
`partialVirtualDiagramToAbsolute`, whose components are the inclusions `R_IJ ⟶ cone (i_*)_IJ`.
Both totals are formed at the same degree `d + m_B + 1`. This is the equivariant analogue of Tau
Ceti's `TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`. -/
def virtualComplexToAbsolute : 𝒮.virtualComplex B k hΓ ⟶ 𝒮.absoluteVirtualComplex B k hΓ :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.partialVirtualDiagramToAbsolute B k hΓ)

theorem virtualComplexToAbsolute_def :
    𝒮.virtualComplexToAbsolute B k hΓ =
      TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.partialVirtualDiagramToAbsolute B k hΓ) :=
  (rfl)

/-- On a compact set `K` of `X/S¹`, the restriction from the relative to the absolute equivariant
virtual complex is the map of extended totals induced by the inclusions `R_IJ(K) ⟶ cone (i_*)_IJ(K)`
in chain degrees. -/
theorem virtualComplexToAbsolute_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.virtualComplexToAbsolute B k hΓ).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((TopCat.KPresheaf.intervalDiagramRestrictionMap
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
          (𝒮.partialVirtualDiagramToAbsolute B k hΓ)).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  TopCat.KPresheaf.intervalDiagramTotalMap_app _ _ K
end Diagram

end CircleEquivariantAtlas

end SymplecticGeometry

end
