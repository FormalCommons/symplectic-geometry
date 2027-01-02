/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.RegLocus
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Basic
public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace
import TauCeti.Topology.Constructions.Pi

/-!
# The positive part of a deformation space as a product, and its slice at `t = 1_I`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ B` finite sets of indices. Pardon's
deformation space `D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationSpace`) consists of the
triples `(e, t, x) ∈ E_B × ℝ^B × X_J` with `t ≥ 0` vanishing off `I`, `s_α(x) = t_α e_α` for
`α ∈ J`, and `ψ_SJ(x) ∈ X_S^reg` for `S = {α | t_α > 0}`.

This file studies the open part `D⁺ ⊆ D_(I,J,B)` where `t_α > 0` for every `α ∈ I`
(`TauCeti.ImplicitAtlas.Core.deformationSpacePos`, open by
`TauCeti.ImplicitAtlas.Core.isOpen_deformationSpacePos`). On `D⁺` the set `S` of positive indices
is exactly `I` (`TauCeti.ImplicitAtlas.Core.positiveIndices_eq_of_mem_deformationSpacePos`), so the
conditions on `x` say that `s_(J ∖ I)(x) = 0` and `ψ_IJ(x) ∈ X_I^reg`: `x` lies in the slice
`Y_IJ = regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`
(`TauCeti.ImplicitAtlasWithBoundary.mem_regLocusSlice_of_mem_deformationSpacePos`; the
regularity condition is moved from `S` to `I` by
`TauCeti.ImplicitAtlas.Core.footprintMap_mem_regLocus_congr`). The equations at `α ∈ I` determine
`e_α = t_α⁻¹ s_α(x)`, and the coordinates `e_α`, `α ∈ B ∖ I`, are free. Hence the homeomorphism

  `D⁺ ≃ₜ ℝ_{>0}^I × E_(B ∖ I) × Y_IJ`,  `(e, t, x) ↦ (t|_I, e|_(B ∖ I), x)`

(`TauCeti.ImplicitAtlasWithBoundary.deformationSpacePosHomeomorph`). The action of `Γ_B` on
`D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationAction`) preserves `D⁺`
(`TauCeti.ImplicitAtlas.Core.smul_mem_deformationSpacePos`), and the homeomorphism
intertwines it with the action of `Γ_B` that is trivial on `t`, given by the representations on
`E_(B ∖ I)`, and given on `Y_IJ` through `Γ_B → Γ_J` by the action of `Γ_J` on `X_J^reg`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSpacePosHomeomorph_smul`).

Fixing the parameter at `t = 1_I` gives the slice
`E_(B ∖ I) × Y_IJ → D_(I,J,B)`, `(e', x) ↦ (e' + s_I(x), 1_I, x)`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice`, with `deformationSlice_apply` and
`val_deformationSlice_apply`), where `e' + s_I(x)` has coordinates `s_α(x)` for `α ∈ I` and `e'_α`
for `α ∈ B ∖ I`. It is `Γ_B`-equivariant for the actions above, the one on its domain being
`TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction`
(`TauCeti.ImplicitAtlasWithBoundary.deformationSlice_smul`). A point `(e', x)` goes to the support
`Z_K` of `K ⊆ X` exactly when `e' = 0` and `x` is a zero of `s_J` whose footprint lies in `K`: the
preimage of `Z_K` is `{0} × L_K`, with `L_K` the points of `W_IJ = regZeroSetSlice hIJ` over `K`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceSupport`, with
`TauCeti.ImplicitAtlasWithBoundary.mem_regLocusSliceSupport`;
`TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`). Over a
point `p ∈ X` this set is finite
(`TauCeti.ImplicitAtlasWithBoundary.finite_preimage_deformationSlice_deformationSupport_singleton`,
with a `Finite` instance), since the zeros of `s_J` over `p` are.
More generally, the point of `D⁺` with coordinates `(t, e', x)` lies in `Z_K` exactly when
`e' = 0` and `x` is a zero of `s_J` with footprint in `K`, whatever `t`
(`val_deformationSpacePosHomeomorph_symm_mem_deformationSupport_iff`),
so moving a point of `D⁺` along its parameter does not change whether it lies in `Z_K`
(`val_deformationSpacePosHomeomorph_symm_snd_mem_deformationSupport_iff`).

This is the first step of the computation of the stalks of the virtual complexes on the slice
`t|_I = 1` rather than, as Pardon does, by duality on `D_(I,J,B)` and the Künneth formula for the
factor `ℝ_{>0}^I`.

An implicit atlas `𝒜` without boundary has the same slice,
`TauCeti.ImplicitAtlas.deformationSlice`: that of `𝒜` viewed as an implicit atlas with empty
boundary, read in the deformation space of `𝒜`.
The two views have the same core only propositionally, so their deformation spaces and supports
are compared by `TauCeti.ImplicitAtlas.deformationSpace_toImplicitAtlasWithBoundary` and
`TauCeti.ImplicitAtlas.deformationSupport_toImplicitAtlasWithBoundary`. This slice is again
`Γ_B`-equivariant (`TauCeti.ImplicitAtlas.deformationSlice_smul`), and the preimage of the support
of `K ⊆ X` is again `{0} × L_K`
(`TauCeti.ImplicitAtlas.preimage_deformationSlice_deformationSupport`).

The boundary atlas `𝒜.boundaryAtlas` is an implicit atlas of virtual dimension `d - 1` on `∂X`.
The domain of its slice is `E_(B ∖ I)` times the slice of the boundary atlas, the points of `Y_IJ`
on `∂X_J` up to the inclusion `regLocusSliceBoundaryAtlasInclusion`
(`regLocusBoundaryHomeomorph_preimage_regLocusSlice`).
Composed with Tau Ceti's homeomorphism `deformationBoundaryHomeomorph` onto the physical boundary
`∂ₓD_(I,J,B) ⊆ D_(I,J,B)`, it is the slice of `𝒜` restricted along the inclusion of slices
`regLocusSliceBoundaryAtlasInclusion`
(`coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice`).

The points of `E_(B ∖ I) × Y_IJ` whose second coordinate lies on `∂X_J` form the boundary slice
`N` (`deformationSliceBoundary`), the preimage under the slice of `∂ₓD_(I,J,B)`; it is invariant
under `Γ_B` (`smul_mem_deformationSliceBoundary_iff`). The inclusion of slices identifies
`E_(B ∖ I)` times the slice of the boundary atlas with `N`
(`deformationSliceBoundaryHomeomorph`), and through this homeomorphism the slice of `𝒜` on `N`,
with values in `∂ₓD_(I,J,B)`, is the slice of the boundary atlas followed by
`deformationBoundaryHomeomorph`
(`restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph`).
Both homeomorphisms are `Γ_B`-equivariant (`deformationBoundaryHomeomorph_smul`,
`deformationSliceBoundaryHomeomorph_smul`), and both are homeomorphisms of pairs over `K ∩ ∂X`:
they pull the supports of `K ⊆ X`, on `∂ₓD_(I,J,B)` and on the boundary slice, back to those of
`K ∩ ∂X` for the boundary atlas (`preimage_deformationBoundaryHomeomorph_deformationSupport`,
`preimage_deformationSliceBoundaryHomeomorph_deformationSupport`). In particular the inclusion of
slices sends a point into `L_K` exactly when the point lies in the set `L_(K ∩ ∂X)` of the
boundary atlas (`regLocusSliceBoundaryAtlasInclusion_mem_regLocusSliceSupport_iff`).

The definitions of `D⁺` and the lemmas that do not use the slice `Y_IJ` hold for any
`TauCeti.ImplicitAtlas.Core`; the slice and the homeomorphism need an atlas with boundary.

The inverse of the homeomorphism and the proofs about it adapt private declarations of Tau Ceti's
`TauCeti/Topology/ImplicitAtlas/DeformationSpace/Chart.lean`, specialized to `S = I` and without
a chart: `extendObstruction` adapts `chartInv`, `extendObstruction_mem_deformationSpace` adapts
`chartInv_mem_deformationSpace`, and the fields `left_inv`, `right_inv` and `continuous_invFun`
of `deformationSpacePosHomeomorph` adapt `chartInv_chartFwd`, `chartFwd_chartInv` and
`continuousOn_chartInv`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  3.2.3 (the boundary atlas) and 4.2.1 (the deformation spaces and their physical boundary),
  and the proof of Lemma 4.3.1 (the part where the parameters `t_α`, `α ∈ I`, are positive, and
  the solution for `e_α` there).
-/

public section

noncomputable section

open Set Topology

universe w

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- Whether the footprint `ψ_SJ(x)` of a point `x ∈ Z_SJ` is regular depends only on the set `S`:
for `S = I` it is regular exactly when `ψ_IJ(x)` is. -/
theorem footprintMap_mem_regLocus_congr {S I J : Finset A} (hS : S ⊆ J) (hI : I ⊆ J)
    {x : T J} (hxS : x ∈ kuranishiZeroSet 𝒜.kuranishi S J)
    (hxI : x ∈ kuranishiZeroSet 𝒜.kuranishi I J) (h : S = I) :
    𝒜.footprintMap hS ⟨x, hxS⟩ ∈ 𝒜.regLocus S ↔ 𝒜.footprintMap hI ⟨x, hxI⟩ ∈ 𝒜.regLocus I := by
  subst h
  rfl

/-- The positive part `D⁺` of the deformation space `D_(I,J,B)`, for `I ⊆ J ⊆ B`: the points
`(e, t, x)` with `t_α > 0` for every `α ∈ I`. -/
def deformationSpacePos {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Set (𝒜.deformationSpace I hJB) :=
  {p | ∀ α : I, 0 < p.val.2.1 ⟨α, hJB (hIJ α.property)⟩}

variable {𝒜}

@[simp]
theorem mem_deformationSpacePos {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    {p : 𝒜.deformationSpace I hJB} :
    p ∈ 𝒜.deformationSpacePos hIJ hJB ↔ ∀ α : I, 0 < p.val.2.1 ⟨α, hJB (hIJ α.property)⟩ :=
  Iff.rfl

/-- A point of `D_(I,J,B)` lies outside the positive part `D⁺` exactly when it lies on a face:
its parameter `t_α` vanishes for some `α ∈ I`, since `t ≥ 0` on `D_(I,J,B)`. -/
theorem notMem_deformationSpacePos_iff {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    {p : 𝒜.deformationSpace I hJB} :
    p ∉ 𝒜.deformationSpacePos hIJ hJB ↔ ∃ α : I, p.val.2.1 ⟨α, hJB (hIJ α.property)⟩ = 0 := by
  simp only [mem_deformationSpacePos, not_forall, not_lt]
  exact exists_congr fun α ↦ ⟨fun h ↦ h.antisymm ((mem_deformationSpace.1 p.property).1 _),
    fun h ↦ h.le⟩

variable (𝒜) in
/-- The positive part `D⁺` is open in `D_(I,J,B)`. -/
theorem isOpen_deformationSpacePos {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    IsOpen (𝒜.deformationSpacePos hIJ hJB) := by
  simp only [deformationSpacePos, ofPred_forall]
  exact isOpen_iInter_of_finite fun α ↦ isOpen_lt continuous_const (by fun_prop)

/-- On the positive part `D⁺ ⊆ D_(I,J,B)`, the parameter `t` is positive exactly at the indices
of `I`. -/
theorem positiveIndices_eq_of_mem_deformationSpacePos {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} {p : 𝒜.deformationSpace I hJB} (hp : p ∈ 𝒜.deformationSpacePos hIJ hJB) :
    positiveIndices p.val.2.1 = I :=
  (positiveIndices_subset (mem_deformationSpace.1 p.property).2.1).antisymm fun α h ↦
    mem_positiveIndices.2 ⟨_, hp ⟨α, h⟩⟩

/-- The action of `Γ_B` on `D_(I,J,B)` preserves the positive part `D⁺`, since it does not change
the parameter `t`. -/
theorem smul_mem_deformationSpacePos {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) {p : 𝒜.deformationSpace I hJB}
    (hp : p ∈ 𝒜.deformationSpacePos hIJ hJB) : g • p ∈ 𝒜.deformationSpacePos hIJ hJB := by
  simpa [deformationSpacePos, deformationSpace_smul_def] using hp

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable {𝒜}

/-- The point `x` of a point `(e, t, x)` of `D⁺` lies in the slice `regLocusSlice hIJ` of
`X_J^reg` over `X_I^reg`. -/
theorem mem_regLocusSlice_of_mem_deformationSpacePos {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} {p : 𝒜.deformationSpace I hJB} (hp : p ∈ 𝒜.deformationSpacePos hIJ hJB) :
    𝒜.deformationSpaceToRegLocus I hJB p ∈ 𝒜.regLocusSlice hIJ := by
  obtain ⟨-, -, -, hS, hxS, hreg⟩ := mem_deformationSpace.1 p.property
  have hxI := mem_kuranishiZeroSet_of_mem_deformationSpace (Finset.Subset.refl I) p.property
  rw [deformationSpaceToRegLocus_apply]
  exact 𝒜.mem_regLocusSlice.2 ⟨hxI, (𝒜.footprintMap_mem_regLocus_congr hS hIJ hxS hxI
    (positiveIndices_eq_of_mem_deformationSpacePos hp)).1 hreg⟩

/-- The obstruction coordinate `e ∈ E_B` of the point of `D⁺` with coordinates `(t, e', x)`:
`t_α⁻¹ s_α(x)` for `α ∈ I`, and `e'_α` for `α ∈ B ∖ I`. -/
private def extendObstruction {I J B : Finset A} (hIJ : I ⊆ J) (t : I → Ioi (0 : ℝ))
    (e' : (α : ↥(B \ I)) → E α) (x : T J) (α : B) : E α :=
  if h : α.val ∈ I then (t ⟨α, h⟩ : ℝ)⁻¹ • 𝒜.kuranishi J ⟨α, hIJ h⟩ x
  else e' ⟨α, Finset.mem_sdiff.2 ⟨α.property, h⟩⟩

private theorem extendObstruction_mem_deformationSpace {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (t : I → Ioi (0 : ℝ)) (e' : (α : ↥(B \ I)) → E α)
    (x : 𝒜.regLocusSlice hIJ) :
    (extendObstruction (𝒜 := 𝒜) (B := B) hIJ t e' x,
      Finset.extendByZero₂ (π := fun _ ↦ ℝ) B (fun α ↦ (t α : ℝ)), (x : T J)) ∈
        𝒜.deformationSpace I hJB := by
  obtain ⟨hxI, hreg⟩ := 𝒜.mem_regLocusSlice.1 x.property
  have hs : ∀ α : J, 𝒜.kuranishi J α (x : T J) =
      Finset.extendByZero₂ (π := fun _ ↦ ℝ) B (fun α ↦ (t α : ℝ)) ⟨α, hJB α.property⟩ •
        extendObstruction (𝒜 := 𝒜) hIJ t e' x ⟨α, hJB α.property⟩ := fun α ↦ by
    by_cases hα : α.val ∈ I
    · simp [extendObstruction, hα, smul_smul, (t _).property.out.ne']
    · simpa [extendObstruction, hα] using mem_kuranishiZeroSet.1 hxI α hα
  have hpos : positiveIndices (Finset.extendByZero₂ (π := fun _ ↦ ℝ) B fun α ↦ (t α : ℝ)) = I := by
    ext α
    simp only [mem_positiveIndices, Finset.extendByZero₂_pos_iff (π := fun _ ↦ ℝ)]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨hJB (hIJ h), h, (t ⟨α, h⟩).property.out⟩⟩
  exact mem_deformationSpace_of_footprintMap_mem hIJ hJB
    (Finset.extendByZero₂_nonneg (π := fun _ ↦ ℝ) fun α ↦ (t α).property.out.le)
    (fun _ h ↦ Finset.extendByZero₂_of_notMem _ _ h) hs
    ((𝒜.footprintMap_mem_regLocus_congr _ hIJ _ hxI hpos).2 hreg)

variable (𝒜) in
/-- **The positive part of the deformation space is a product.** For `I ⊆ J ⊆ B`, the
homeomorphism `D⁺ ≃ₜ ℝ_{>0}^I × E_(B ∖ I) × Y_IJ`, `(e, t, x) ↦ (t|_I, e|_(B ∖ I), x)`, onto the
product with the slice `Y_IJ = regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`. Its inverse sends
`(t, e', x)` to the point with `e_α = t_α⁻¹ s_α(x)` for `α ∈ I`, `e_α = e'_α` for `α ∈ B ∖ I`,
and parameter `t` extended by zero. -/
def deformationSpacePosHomeomorph {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSpacePos hIJ hJB ≃ₜ
      (I → Ioi (0 : ℝ)) × ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ where
  toFun p :=
    (fun α ↦ ⟨p.val.val.2.1 ⟨α, hJB (hIJ α.property)⟩, p.property α⟩,
      Finset.restrict₂ Finset.sdiff_subset p.val.val.1,
      ⟨_, mem_regLocusSlice_of_mem_deformationSpacePos p.property⟩)
  invFun q :=
    ⟨⟨_, extendObstruction_mem_deformationSpace hIJ hJB q.1 q.2.1 q.2.2⟩, fun α ↦ by
      simpa using (q.1 α).property.out⟩
  left_inv p := by
    obtain ⟨⟨⟨e, t, x⟩, hp⟩, hpos⟩ := p
    replace hp := mem_deformationSpace.1 hp
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun α ↦ ?_)
      (Prod.ext ?_ (coe_deformationSpaceToRegLocus_apply _))))
    · by_cases hα : α.val ∈ I
      · have hs := hp.2.2.1 ⟨α, hIJ hα⟩
        simp only at hs
        simp only [extendObstruction, hα, ↓reduceDIte, coe_deformationSpaceToRegLocus_apply, hs,
          smul_smul]
        rw [inv_mul_cancel₀ (hpos ⟨α, hα⟩).ne', one_smul]
      · simp [extendObstruction, hα, Finset.restrict₂]
    · exact Finset.extendByZero₂_restrict₂ (hIJ.trans hJB) hp.2.1
  right_inv q := by
    obtain ⟨t, e', x⟩ := q
    refine Prod.ext (funext fun α ↦ Subtype.ext ?_) (Prod.ext (funext fun α ↦ ?_)
      (Subtype.ext (Subtype.ext (coe_deformationSpaceToRegLocus_apply _))))
    · simp
    · simp [extendObstruction, (Finset.mem_sdiff.1 α.property).2]
  continuous_toFun := by
    have hp : Continuous fun p : 𝒜.deformationSpacePos hIJ hJB ↦ p.val.val :=
      continuous_subtypeVal.comp continuous_subtypeVal
    refine (continuous_pi fun α ↦ ?_).prodMk
      (((Finset.continuous_restrict₂ _).comp hp.fst).prodMk ?_)
    · exact ((continuous_apply _).comp hp.snd.fst).subtype_mk _
    · exact ((𝒜.deformationSpaceToRegLocus I hJB).continuous.comp
        continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have hx : Continuous fun q : (I → Ioi (0 : ℝ)) × ((α : ↥(B \ I)) → E α) ×
        𝒜.regLocusSlice hIJ ↦ (q.2.2 : T J) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd.snd)
    have ht : Continuous fun q : (I → Ioi (0 : ℝ)) × ((α : ↥(B \ I)) → E α) ×
        𝒜.regLocusSlice hIJ ↦ fun α ↦ (q.1 α : ℝ) :=
      continuous_pi fun α ↦ continuous_subtypeVal.comp ((continuous_apply α).comp continuous_fst)
    refine ((Continuous.prodMk (continuous_pi fun α ↦ ?_)
      (((Finset.continuous_extendByZero₂ (π := fun _ ↦ ℝ) B).comp ht).prodMk hx)).subtype_mk
        _).subtype_mk _
    unfold extendObstruction
    by_cases hα : α.val ∈ I
    · simp only [hα, ↓reduceDIte]
      exact (((continuous_apply _).comp ht).inv₀ fun q ↦ (q.1 _).property.out.ne').smul
        ((𝒜.continuous_kuranishi J _).comp hx)
    · simp only [hα, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_snd.fst

@[simp]
theorem coe_deformationSpacePosHomeomorph_apply_fst {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (p : 𝒜.deformationSpacePos hIJ hJB) (α : I) :
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB p).1 α : ℝ) =
      p.val.val.2.1 ⟨α, hJB (hIJ α.property)⟩ :=
  (rfl)

@[simp]
theorem deformationSpacePosHomeomorph_apply_snd_fst {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (p : 𝒜.deformationSpacePos hIJ hJB) :
    (𝒜.deformationSpacePosHomeomorph hIJ hJB p).2.1 =
      Finset.restrict₂ Finset.sdiff_subset p.val.val.1 :=
  (rfl)

@[simp]
theorem coe_deformationSpacePosHomeomorph_apply_snd_snd {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (p : 𝒜.deformationSpacePos hIJ hJB) :
    (((𝒜.deformationSpacePosHomeomorph hIJ hJB p).2.2 : 𝒜.regLocus J) : T J) = p.val.val.2.2 :=
  coe_deformationSpaceToRegLocus_apply _

/-- The inverse of `deformationSpacePosHomeomorph`: the point `(e, t, x)` of `D⁺` with
coordinates `(t', e', x)` has `e_α = t'_α⁻¹ s_α(x)` for `α ∈ I`, `e_α = e'_α` for `α ∈ B ∖ I`,
and `t` the extension of `t'` by zero. -/
theorem val_deformationSpacePosHomeomorph_symm_apply {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (q : (I → Ioi (0 : ℝ)) × ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm q).val.val =
      (fun α : B ↦ if h : α.val ∈ I then (q.1 ⟨α, h⟩ : ℝ)⁻¹ • 𝒜.kuranishi J ⟨α, hIJ h⟩ q.2.2
          else q.2.1 ⟨α, Finset.mem_sdiff.2 ⟨α.property, h⟩⟩,
        Finset.extendByZero₂ (π := fun _ ↦ ℝ) B (fun α ↦ (q.1 α : ℝ)), (q.2.2 : T J)) :=
  (rfl)

/-- **The product decomposition of `D⁺` is `Γ_B`-equivariant.** For `g ∈ Γ_B`, acting on
`D_(I,J,B)` by `TauCeti.ImplicitAtlas.Core.deformationAction`, the coordinates of `g • p` are
those of `p` with `t` unchanged, `g` acting on `E_(B ∖ I)` by the representations, and its
restriction to `Γ_J` acting on the slice `regLocusSlice hIJ ⊆ X_J^reg`. -/
theorem deformationSpacePosHomeomorph_smul {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : 𝒜.deformationSpacePos hIJ hJB) :
    𝒜.deformationSpacePosHomeomorph hIJ hJB ⟨g • p.val, smul_mem_deformationSpacePos g p.property⟩ =
      ((𝒜.deformationSpacePosHomeomorph hIJ hJB p).1,
        Representation.externalPi (fun α : ↥(B \ I) ↦ ρ α) (Finset.restrict₂ Finset.sdiff_subset g)
          (𝒜.deformationSpacePosHomeomorph hIJ hJB p).2.1,
        (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          (Finset.restrict₂ hJB g) (𝒜.deformationSpacePosHomeomorph hIJ hJB p).2.2) := by
  refine Prod.ext (funext fun α ↦ Subtype.ext ?_) (Prod.ext (funext fun α ↦ ?_)
    (Subtype.ext (Subtype.ext ?_)))
  · simp [deformationSpace_smul_def]
  · simp [deformationSpace_smul_def, Finset.restrict₂]
  · simp [deformationSpace_smul_def]

variable (𝒜) in
/-- **The slice of the deformation space at `t = 1_I`.** For `I ⊆ J ⊆ B`, the continuous map
`E_(B ∖ I) × Y_IJ → D_(I,J,B)`, `(e', x) ↦ (e' + s_I(x), 1_I, x)`, from the product with the slice
`Y_IJ = regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`: the inverse of
`deformationSpacePosHomeomorph` at the parameter `t = 1_I`, followed by the inclusion of the
positive part `D⁺` into `D_(I,J,B)`. Here `e' + s_I(x)` is the point of `E_B` with coordinates
`s_α(x)` for `α ∈ I` and `e'_α` for `α ∈ B ∖ I`. -/
def deformationSlice {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    C(((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ, 𝒜.deformationSpace I hJB) where
  toFun q := ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm (fun _ ↦ ⟨1, one_pos⟩, q)).val
  continuous_toFun := continuous_subtypeVal.comp
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm.continuous.comp
      (continuous_const.prodMk continuous_id))

/-- The slice of the deformation space at `t = 1_I` is the inverse of
`deformationSpacePosHomeomorph` at `t = 1_I`, read in `D_(I,J,B)`. -/
theorem deformationSlice_apply {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    𝒜.deformationSlice hIJ hJB q =
      ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm (fun _ ↦ ⟨1, one_pos⟩, q)).val :=
  (rfl)

/-- The slice of the deformation space at `t = 1_I` sends `(e', x)` to the point `(e, t, x)` of
`D_(I,J,B)` with `e_α = s_α(x)` for `α ∈ I`, `e_α = e'_α` for `α ∈ B ∖ I`, and `t = 1_I` extended
by zero. -/
theorem val_deformationSlice_apply {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    (𝒜.deformationSlice hIJ hJB q).val =
      (fun α : B ↦ if h : α.val ∈ I then 𝒜.kuranishi J ⟨α, hIJ h⟩ q.2
          else q.1 ⟨α, Finset.mem_sdiff.2 ⟨α.property, h⟩⟩,
        Finset.extendByZero₂ (π := fun _ ↦ ℝ) B (fun _ : I ↦ (1 : ℝ)), (q.2 : T J)) := by
  rw [deformationSlice_apply, val_deformationSpacePosHomeomorph_symm_apply]
  simp

variable (𝒜) in
/-- **The action of `Γ_B` on the domain of the slice** `E_(B ∖ I) × Y_IJ`, for `I ⊆ J ⊆ B`: the
product of the action on `E_(B ∖ I)` by the representations and of the action on the slice
`Y_IJ = regLocusSlice hIJ ⊆ X_J^reg` by `Γ_J` through the restriction `Γ_B → Γ_J`, where `Γ_J`
acts on `Y_IJ` by the restriction `MonoidHom.restrictHomeomorph` of its action on `X_J^reg`.
The slice `deformationSlice` is equivariant for it (`deformationSlice_smul`). -/
-- A definition and not an instance: the action needs `J ⊆ B`, which the type does not record.
@[instance_reducible]
def deformationSliceMulAction {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    MulAction ((α : B) → Γ α) (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  letI : MulAction ((α : B) → Γ α) ((α : ↥(B \ I)) → E α) := MulAction.compHom _
    ((Representation.externalPi fun α : ↥(B \ I) ↦ ρ α).comp
      (Finset.restrict₂MonoidHom Γ Finset.sdiff_subset))
  letI : MulAction ((α : B) → Γ α) (𝒜.regLocusSlice hIJ) := MulAction.compHom _
    (((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)).comp
      (Finset.restrict₂MonoidHom Γ hJB))
  Prod.mulAction

/-- An element `g` of `Γ_B` acts on `E_(B ∖ I) × Y_IJ` by the representation on the first factor
and by the action of its restriction to `Γ_J` on the second. -/
theorem deformationSliceMulAction_smul_def {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    g • q =
      (Representation.externalPi (fun α : ↥(B \ I) ↦ ρ α) (Finset.restrict₂ Finset.sdiff_subset g)
          q.1,
        (𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
          (Finset.restrict₂ hJB g) q.2) :=
  -- Both factors act through `Finset.restrict₂MonoidHom`, which is not exposed, so its value is
  -- rewritten to `Finset.restrict₂`; the rest is the definition of the action.
  Prod.ext
    (congrArg (fun g' ↦ Representation.externalPi (fun α : ↥(B \ I) ↦ ρ α) g' q.1)
      (congrFun (Finset.coe_restrict₂MonoidHom Γ Finset.sdiff_subset) g))
    (congrArg (fun g' ↦ (𝒜.regLocusAct J).restrictHomeomorph _
      (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g' q.2)
      (congrFun (Finset.coe_restrict₂MonoidHom Γ hJB) g))

variable (𝒜) in
/-- Each element of `Γ_B` acts continuously on `E_(B ∖ I) × Y_IJ`: by a linear map of the
finite-dimensional space `E_(B ∖ I)` and by a homeomorphism of `Y_IJ`, the restriction of a
homeomorphism of `X_J^reg`. -/
theorem continuousConstSMul_deformationSliceMulAction {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    ContinuousConstSMul ((α : B) → Γ α) (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  ⟨fun g ↦ by
    simp only [deformationSliceMulAction_smul_def]
    exact (LinearMap.continuous_of_finiteDimensional _ |>.comp continuous_fst).prodMk
      (((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
        (Finset.restrict₂ hJB g)).continuous.comp continuous_snd)⟩

/-- **The slice of the deformation space is `Γ_B`-equivariant.** For `g ∈ Γ_B`, acting on
`E_(B ∖ I) × Y_IJ` by `deformationSliceMulAction` and on `D_(I,J,B)` by
`TauCeti.ImplicitAtlas.Core.deformationAction`, the slice at `t = 1_I` intertwines the two
actions. -/
theorem deformationSlice_smul {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    𝒜.deformationSlice hIJ hJB (g • q) = g • 𝒜.deformationSlice hIJ hJB q := by
  have h := 𝒜.deformationSpacePosHomeomorph_smul g
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm (fun _ ↦ ⟨1, one_pos⟩, q))
  rw [Homeomorph.apply_symm_apply] at h
  rw [deformationSliceMulAction_smul_def, deformationSlice_apply, deformationSlice_apply, ← h,
    Homeomorph.symm_apply_apply]

/-- **The support in the positive part does not depend on the parameter.** The point of `D⁺`
with coordinates `(t, e', x)` lies in the support `Z_K ⊆ D_(I,J,B)` of `K ⊆ X` exactly when
`e' = 0` and `x` is a zero of `s_J` whose footprint lies in `K`, whatever `t ∈ ℝ_{>0}^I`. -/
theorem val_deformationSpacePosHomeomorph_symm_mem_deformationSupport_iff {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B} {K : Set X} (t : I → Ioi (0 : ℝ))
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm (t, q)).val ∈ 𝒜.deformationSupport I hJB K ↔
      q.1 = 0 ∧ ∃ hx : (q.2 : T J) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ J,
        𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset J) ⟨_, hx⟩) ∈ K := by
  rw [mem_deformationSupport, val_deformationSpacePosHomeomorph_symm_apply]
  refine ⟨fun ⟨he, hx, hK⟩ ↦ ⟨funext fun α ↦ ?_, hx, hK⟩, fun ⟨he, hx, hK⟩ ↦
    ⟨funext fun α ↦ ?_, hx, hK⟩⟩
  · simpa [(Finset.mem_sdiff.1 α.property).2] using
      congrFun he ⟨α, Finset.sdiff_subset α.property⟩
  · by_cases h : α.val ∈ I
    · simp [h, mem_kuranishiZeroSet.1 hx _ (Finset.notMem_empty _)]
    · simp [h, he]

/-- Moving a point of the positive part `D⁺` along its parameter `t ∈ ℝ_{>0}^I`, with its
coordinates `(e', x)` fixed, does not change whether it lies in the support `Z_K`. -/
theorem val_deformationSpacePosHomeomorph_symm_snd_mem_deformationSupport_iff {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B} {K : Set X} (t : I → Ioi (0 : ℝ))
    (p : 𝒜.deformationSpacePos hIJ hJB) :
    ((𝒜.deformationSpacePosHomeomorph hIJ hJB).symm
        (t, (𝒜.deformationSpacePosHomeomorph hIJ hJB p).2)).val ∈ 𝒜.deformationSupport I hJB K ↔
      p.val ∈ 𝒜.deformationSupport I hJB K := by
  conv_rhs => rw [← (𝒜.deformationSpacePosHomeomorph hIJ hJB).symm_apply_apply p]
  rw [val_deformationSpacePosHomeomorph_symm_mem_deformationSupport_iff,
    val_deformationSpacePosHomeomorph_symm_mem_deformationSupport_iff]

variable (𝒜) in
/-- **The set `L_K` of the slice.** For `I ⊆ J` and `K ⊆ X`, the set `L_K ⊆ Y_IJ` of the slice
`regLocusSlice hIJ` of `X_J^reg` over `X_I^reg`: the image under `regZeroSetSliceInclusion hIJ` of
the points of `W_IJ = regZeroSetSlice hIJ ⊆ Z_J` whose footprint in `X` lies in `K`. -/
def regLocusSliceSupport {I J : Finset A} (hIJ : I ⊆ J) (K : Set X) :
    Set (𝒜.regLocusSlice hIJ) :=
  𝒜.regZeroSetSliceInclusion hIJ ''
    ((fun z : 𝒜.regZeroSetSlice hIJ ↦ (𝒜.regZeroSetFootprint J z.val : X)) ⁻¹' K)

theorem regLocusSliceSupport_def {I J : Finset A} (hIJ : I ⊆ J) (K : Set X) :
    𝒜.regLocusSliceSupport hIJ K = 𝒜.regZeroSetSliceInclusion hIJ ''
      ((fun z : 𝒜.regZeroSetSlice hIJ ↦ (𝒜.regZeroSetFootprint J z.val : X)) ⁻¹' K) :=
  (rfl)

@[simp]
theorem mem_regLocusSliceSupport {I J : Finset A} {hIJ : I ⊆ J} {K : Set X}
    {x : 𝒜.regLocusSlice hIJ} :
    x ∈ 𝒜.regLocusSliceSupport hIJ K ↔
      ∃ z : 𝒜.regZeroSetSlice hIJ, (𝒜.regZeroSetFootprint J z.val : X) ∈ K ∧
        𝒜.regZeroSetSliceInclusion hIJ z = x := by
  simp only [regLocusSliceSupport_def, mem_image, mem_preimage]

/-- A point `regZeroSetSliceInclusion hIJ z` of the slice lies in `L_K` exactly when the footprint
of `z` in `X` lies in `K`, since the inclusion is injective. -/
@[simp high]
theorem regZeroSetSliceInclusion_mem_regLocusSliceSupport_iff {I J : Finset A} {hIJ : I ⊆ J}
    {K : Set X} {z : 𝒜.regZeroSetSlice hIJ} :
    𝒜.regZeroSetSliceInclusion hIJ z ∈ 𝒜.regLocusSliceSupport hIJ K ↔
      (𝒜.regZeroSetFootprint J z.val : X) ∈ K := by
  rw [regLocusSliceSupport_def]
  refine Function.Injective.mem_set_image ?_
  intro a b h
  exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

theorem regLocusSliceSupport_mono {I J : Finset A} (hIJ : I ⊆ J) :
    Monotone (𝒜.regLocusSliceSupport hIJ) :=
  fun _ _ h ↦ by
    rw [regLocusSliceSupport_def, regLocusSliceSupport_def]
    exact image_mono (preimage_mono h)

/-- **The support in the slice.** The preimage of the support `Z_K ⊆ D_(I,J,B)` of `K ⊆ X` under
the slice at `t = 1_I` is `{0} × L_K`, where `L_K = regLocusSliceSupport hIJ K` is the image of
the points of `W_IJ = regZeroSetSlice hIJ ⊆ Z_J` whose footprint in `X` lies in `K`. -/
theorem preimage_deformationSlice_deformationSupport {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K =
      {0} ×ˢ 𝒜.regLocusSliceSupport hIJ K := by
  ext ⟨e', x⟩
  rw [mem_preimage, deformationSlice_apply,
    val_deformationSpacePosHomeomorph_symm_mem_deformationSupport_iff]
  simp only [mem_prod, mem_singleton_iff, mem_regLocusSliceSupport]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hx, hK⟩ ↦ ⟨⟨⟨x.val, 𝒜.mem_regZeroSet.2 hx⟩,
      𝒜.mem_regZeroSetSlice.2 x.property⟩, by simpa using hK,
      Subtype.ext (𝒜.coe_regZeroSetSliceInclusion_apply hIJ _)⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨by simpa using 𝒜.mem_regZeroSet.1 z.val.property, by simpa using hz⟩

/-- **The support in the slice over a point is finite.** For a point `p ∈ X`, the preimage
`{0} × L_p` of the support `Z_{p} ⊆ D_(I,J,B)` under the slice at `t = 1_I` is a finite set: the
zeros of `s_J` over `p` form a finite set (`finite_setOf_regZeroSetFootprint_eq`). -/
theorem finite_preimage_deformationSlice_deformationSupport_singleton {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) :
    (𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB {p}).Finite := by
  rw [preimage_deformationSlice_deformationSupport, regLocusSliceSupport_def]
  refine (finite_singleton _).prod (Finite.image _ ?_)
  refine ((𝒜.finite_setOf_regZeroSetFootprint_eq J p).preimage
    Subtype.val_injective.injOn).subset fun z hz ↦ ?_
  simpa using hz

instance {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (p : X) :
    Finite (𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB {p}) :=
  (finite_preimage_deformationSlice_deformationSupport_singleton hIJ hJB p).to_subtype

end TauCeti.ImplicitAtlasWithBoundary

namespace TauCeti.ImplicitAtlas

open ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-! ### Implicit atlases seen as implicit atlases with empty boundary -/

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same deformation
spaces. -/
theorem deformationSpace_toImplicitAtlasWithBoundary (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    𝒜.toImplicitAtlasWithBoundary.deformationSpace I hJB = 𝒜.deformationSpace I hJB := by
  rw [toCore_toImplicitAtlasWithBoundary]

/-- An implicit atlas, seen as an implicit atlas with empty boundary, has the same supports in its
deformation spaces: the support `Z_K` of `K ⊆ X` in `D_(I,J,B)` for the atlas with empty boundary
is the preimage of the support for `𝒜` under the inclusion of the equal deformation spaces. -/
theorem deformationSupport_toImplicitAtlasWithBoundary (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Set X) :
    𝒜.toImplicitAtlasWithBoundary.deformationSupport I hJB K =
      inclusion (𝒜.deformationSpace_toImplicitAtlasWithBoundary I hJB).subset ⁻¹'
        𝒜.deformationSupport I hJB K := by
  ext p
  simp only [mem_preimage, mem_deformationSupport, kuranishi_toImplicitAtlasWithBoundary,
    baseHomeomorph_toImplicitAtlasWithBoundary, footprintMap_toImplicitAtlasWithBoundary]

/-! ### The slice of an implicit atlas -/

/-- **The slice of the deformation space of an implicit atlas at `t = 1_I`.** For `I ⊆ J ⊆ B`, the
continuous map `E_(B ∖ I) × Y_IJ → D_(I,J,B)`, `(e', x) ↦ (e' + s_I(x), 1_I, x)`: the slice
`TauCeti.ImplicitAtlasWithBoundary.deformationSlice` of `𝒜` seen as an implicit atlas with empty
boundary, followed by the inclusion of its deformation space into the equal deformation space of
`𝒜` (`deformationSpace_toImplicitAtlasWithBoundary`). -/
def deformationSlice {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    C(((α : ↥(B \ I)) → E α) × 𝒜.toImplicitAtlasWithBoundary.regLocusSlice hIJ,
      𝒜.deformationSpace I hJB) :=
  (ContinuousMap.inclusion (𝒜.deformationSpace_toImplicitAtlasWithBoundary I hJB).subset).comp
    (𝒜.toImplicitAtlasWithBoundary.deformationSlice hIJ hJB)

/-- The slice of an implicit atlas is that of the atlas seen as an implicit atlas with empty
boundary, followed by the inclusion of deformation spaces. -/
theorem coe_deformationSlice {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ⇑(𝒜.deformationSlice hIJ hJB) =
      inclusion (𝒜.deformationSpace_toImplicitAtlasWithBoundary I hJB).subset ∘
        𝒜.toImplicitAtlasWithBoundary.deformationSlice hIJ hJB :=
  (rfl)

variable {𝒜}

/-- The slice of an implicit atlas is, in the ambient product, the slice of the atlas seen as an
implicit atlas with empty boundary. -/
theorem val_deformationSlice_apply {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    (𝒜.deformationSlice hIJ hJB q).val =
      (𝒜.toImplicitAtlasWithBoundary.deformationSlice hIJ hJB q).val := by
  rw [coe_deformationSlice, Function.comp_apply, coe_inclusion]

/-- **The slice of an implicit atlas is `Γ_B`-equivariant**, for the action
`TauCeti.ImplicitAtlasWithBoundary.deformationSliceMulAction` on its domain and for the action of
`Γ_B` on the deformation space `D_(I,J,B)` of `𝒜`. -/
theorem deformationSlice_smul {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α)
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    letI := 𝒜.toImplicitAtlasWithBoundary.deformationSliceMulAction hIJ hJB
    𝒜.deformationSlice hIJ hJB (g • q) = g • 𝒜.deformationSlice hIJ hJB q := by
  refine Subtype.ext ?_
  rw [val_deformationSlice_apply, ImplicitAtlasWithBoundary.deformationSlice_smul,
    deformationSpace_smul_def, deformationSpace_smul_def, val_deformationAction_apply,
    val_deformationAction_apply, val_deformationSlice_apply]

/-- **The support in the slice of an implicit atlas.** The preimage of the support
`Z_K ⊆ D_(I,J,B)` of `K ⊆ X` under the slice at `t = 1_I` is `{0} × L_K`, with
`L_K = regLocusSliceSupport hIJ K` the image in the slice of the points of `regZeroSetSlice hIJ`
whose footprint in `X` lies in `K`, as for
`TauCeti.ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport`. -/
theorem preimage_deformationSlice_deformationSupport {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K =
      {0} ×ˢ 𝒜.toImplicitAtlasWithBoundary.regLocusSliceSupport hIJ K := by
  rw [← ImplicitAtlasWithBoundary.preimage_deformationSlice_deformationSupport hIJ hJB,
    deformationSupport_toImplicitAtlasWithBoundary, coe_deformationSlice, preimage_comp]

end TauCeti.ImplicitAtlas

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}

open ImplicitAtlas.Core

/-! ### The slice of the boundary atlas -/

/-- **The slice of the boundary atlas is the restriction of the slice of `𝒜`.** For `I ⊆ J ⊆ B`,
the slice `TauCeti.ImplicitAtlas.deformationSlice` of the boundary atlas `𝒜.boundaryAtlas` at
`t = 1_I`, followed by Tau Ceti's homeomorphism `deformationBoundaryHomeomorph` onto the physical
boundary `∂ₓD_(I,J,B)` and read in `D_(I,J,B)`, is the slice `deformationSlice` of `𝒜` on
`E_(B ∖ I)` times the image of the slice of the boundary atlas under
`regLocusSliceBoundaryAtlasInclusion`. -/
theorem coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice {I J B : Finset A}
    {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (q : ((α : ↥(B \ I)) → E α) ×
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    (𝒜.deformationBoundaryHomeomorph I hJB (𝒜.boundaryAtlas.deformationSlice hIJ hJB q) :
        𝒜.deformationSpace I hJB) =
      𝒜.deformationSlice hIJ hJB (q.1, 𝒜.regLocusSliceBoundaryAtlasInclusion hIJ q.2) := by
  refine Subtype.ext ?_
  rw [val_deformationBoundaryHomeomorph, val_deformationBoundaryInclusion,
    ImplicitAtlas.val_deformationSlice_apply, val_deformationSlice_apply,
    val_deformationSlice_apply]
  simp [coe_regLocusSliceBoundaryAtlasInclusion_apply, coe_regLocusBoundaryAtlasInclusion_apply]

/-- **Tau Ceti's homeomorphism onto the physical boundary is `Γ_B`-equivariant**: the
homeomorphism `deformationBoundaryHomeomorph` from the deformation space of the boundary atlas
onto `∂ₓD_(I,J,B)` intertwines the actions of `Γ_B`, as the inclusion
`deformationBoundaryInclusion` does. -/
theorem deformationBoundaryHomeomorph_smul {I J B : Finset A} {hJB : J ⊆ B} (g : (α : B) → Γ α)
    (p : 𝒜.boundaryAtlas.deformationSpace I hJB) :
    𝒜.deformationBoundaryHomeomorph I hJB (g • p) = g • 𝒜.deformationBoundaryHomeomorph I hJB p :=
  Subtype.ext <| by
    rw [SubMulAction.val_smul, val_deformationBoundaryHomeomorph,
      val_deformationBoundaryHomeomorph, deformationSpace_smul_def, deformationSpace_smul_def,
      deformationBoundaryInclusion_deformationAction]

/-- **The supports on the physical boundary are those of the boundary atlas.** The preimage under
`deformationBoundaryHomeomorph` of the support `Z_K ∩ ∂ₓD_(I,J,B)` of `K ⊆ X` is the support of
`K ∩ ∂X` in the deformation space of the boundary atlas. -/
theorem preimage_deformationBoundaryHomeomorph_deformationSupport (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationBoundaryHomeomorph I hJB ⁻¹' (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K) =
      𝒜.boundaryAtlas.deformationSupport I hJB (Subtype.val ⁻¹' K) := by
  ext p
  rw [mem_preimage, mem_preimage, val_deformationBoundaryHomeomorph,
    deformationBoundaryInclusion_mem_deformationSupport_iff]

/-- **The sets `L_K` of the slices of the boundary atlas.** For `I ⊆ J` and `K ⊆ X`, a point `x'`
of the slice of the boundary atlas at `(I, J)` is sent by `regLocusSliceBoundaryAtlasInclusion`
into the set `L_K = regLocusSliceSupport hIJ K ⊆ Y_IJ` exactly when `x'` lies in the set
`L_(K ∩ ∂X)` of the boundary atlas, its `regLocusSliceSupport` at the preimage of `K` in `∂X`.
For compact `K`, written with `deformationSliceZeroSupportHom`, this is
`preimage_regLocusSliceBoundaryAtlasInclusion_deformationSliceZeroSupportHom`. -/
theorem regLocusSliceBoundaryAtlasInclusion_mem_regLocusSliceSupport_iff
    {I J : Finset A} (hIJ : I ⊆ J) (K : Set X)
    (x : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    𝒜.regLocusSliceBoundaryAtlasInclusion hIJ x ∈ 𝒜.regLocusSliceSupport hIJ K ↔
      x ∈ 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceSupport hIJ
        (Subtype.val ⁻¹' K) := by
  -- Compare the supports of both slices at `(0, x')`, with `B = J`.
  have h := congrArg (fun s ↦ ((0 : (α : ↥(J \ I)) → E α), x) ∈ s)
    (𝒜.boundaryAtlas.preimage_deformationSlice_deformationSupport hIJ subset_rfl
      (Subtype.val ⁻¹' K))
  have h' := congrArg (fun s ↦ ((0 : (α : ↥(J \ I)) → E α),
    𝒜.regLocusSliceBoundaryAtlasInclusion hIJ x) ∈ s)
    (preimage_deformationSlice_deformationSupport (𝒜 := 𝒜) hIJ subset_rfl K)
  simp only [mem_preimage, mem_prod, mem_singleton_iff, true_and, eq_iff_iff] at h h'
  rw [← h, ← h', ← preimage_deformationBoundaryHomeomorph_deformationSupport, mem_preimage,
    mem_preimage, coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice]

/-! ### The boundary slice -/

variable (𝒜) in
/-- **The boundary slice** `N ⊆ E_(B ∖ I) × Y_IJ`: the points `(e', x)` with `x ∈ ∂X_J`
(`mem_deformationSliceBoundary`), that is, the preimage under the slice `deformationSlice` of the
physical boundary `∂ₓD_(I,J,B)` of the deformation space. -/
def deformationSliceBoundary {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    Set (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationBoundary I hJB

/-- The boundary slice is the preimage under the slice of the physical boundary
`∂ₓD_(I,J,B)`. -/
theorem deformationSliceBoundary_def {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.deformationSliceBoundary hIJ hJB =
      𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationBoundary I hJB :=
  (rfl)

/-- A point `(e', x)` of `E_(B ∖ I) × Y_IJ` lies in the boundary slice exactly when `x` lies on
the boundary `∂X_J`. -/
@[simp]
theorem mem_deformationSliceBoundary {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    {q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ} :
    q ∈ 𝒜.deformationSliceBoundary hIJ hJB ↔ ((q.2 : 𝒜.regLocus J) : T J) ∈ 𝒜.boundary J := by
  rw [deformationSliceBoundary_def, mem_preimage, SetLike.mem_coe, mem_deformationBoundary,
    val_deformationSlice_apply]

/-- The slice maps the boundary slice into the physical boundary `∂ₓD_(I,J,B)`. -/
theorem mapsTo_deformationSlice_deformationSliceBoundary {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    MapsTo (𝒜.deformationSlice hIJ hJB) (𝒜.deformationSliceBoundary hIJ hJB)
      (𝒜.deformationBoundary I hJB) :=
  fun _ hq ↦ hq

/-- The boundary slice is invariant under the action `deformationSliceMulAction` of `Γ_B`, as the
slice is equivariant and `∂ₓD_(I,J,B)` is invariant. -/
theorem smul_mem_deformationSliceBoundary_iff {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    g • q ∈ 𝒜.deformationSliceBoundary hIJ hJB ↔ q ∈ 𝒜.deformationSliceBoundary hIJ hJB := by
  rw [deformationSliceBoundary_def, mem_preimage, mem_preimage, deformationSlice_smul,
    SetLike.mem_coe, SetLike.mem_coe, SubMulAction.smul_mem_iff']

variable (𝒜) in
/-- **The boundary slice as a `SubMulAction`** of `deformationSliceMulAction`: the boundary slice
`N ⊆ E_(B ∖ I) × Y_IJ` is invariant under `Γ_B` (`smul_mem_deformationSliceBoundary_iff`). -/
def deformationSliceBoundarySubMulAction {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    SubMulAction ((α : B) → Γ α) (((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  ⟨𝒜.deformationSliceBoundary hIJ hJB, fun g q hq ↦
    (smul_mem_deformationSliceBoundary_iff g q).2 hq⟩

/-- The underlying set of the boundary slice as a `SubMulAction` is the boundary slice. -/
@[simp]
theorem coe_deformationSliceBoundarySubMulAction {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    (𝒜.deformationSliceBoundarySubMulAction hIJ hJB : Set _) =
      𝒜.deformationSliceBoundary hIJ hJB :=
  (rfl)

/-- A point lies in the boundary slice as a `SubMulAction` if and only if it lies in the
boundary slice. -/
@[simp]
theorem mem_deformationSliceBoundarySubMulAction_iff {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} {q : ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ} :
    (letI := 𝒜.deformationSliceMulAction hIJ hJB;
      q ∈ 𝒜.deformationSliceBoundarySubMulAction hIJ hJB) ↔
      q ∈ 𝒜.deformationSliceBoundary hIJ hJB :=
  Iff.rfl

variable (𝒜) in
/-- **The action of `Γ_B` on the boundary slice**, the restriction of `deformationSliceMulAction`
to the invariant subset `N ⊆ E_(B ∖ I) × Y_IJ`, as the `SubMulAction`
`deformationSliceBoundarySubMulAction`. -/
-- A definition and not an instance, as `deformationSliceMulAction` is.
@[instance_reducible]
def deformationSliceBoundaryMulAction {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    MulAction ((α : B) → Γ α) (𝒜.deformationSliceBoundary hIJ hJB) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  (𝒜.deformationSliceBoundarySubMulAction hIJ hJB).mulAction

/-- An element of `Γ_B` acts on a point of the boundary slice as it acts on the point of
`E_(B ∖ I) × Y_IJ`. -/
theorem coe_deformationSliceBoundaryMulAction_smul {I J B : Finset A} {hIJ : I ⊆ J}
    {hJB : J ⊆ B} (g : (α : B) → Γ α) (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    letI := 𝒜.deformationSliceMulAction hIJ hJB
    letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
    ((g • q : 𝒜.deformationSliceBoundary hIJ hJB) :
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) = g • (q : _) :=
  (rfl)

/-- The slice restricted to the boundary slice, with values in the physical boundary
`∂ₓD_(I,J,B)`, is `Γ_B`-equivariant. -/
theorem restrictMapsTo_deformationSlice_smul {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (q : 𝒜.deformationSliceBoundary hIJ hJB) :
    letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
    (𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB) (g • q) =
      g • (𝒜.deformationSlice hIJ hJB).restrictMapsTo
        (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB) q :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  Subtype.ext <| by
    rw [SubMulAction.val_smul, ContinuousMap.coe_restrictMapsTo_apply,
      ContinuousMap.coe_restrictMapsTo_apply, coe_deformationSliceBoundaryMulAction_smul,
      deformationSlice_smul]

variable (𝒜) in
/-- Each element of `Γ_B` acts continuously on the boundary slice, as it does on
`E_(B ∖ I) × Y_IJ`. -/
theorem continuousConstSMul_deformationSliceBoundaryMulAction {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
    ContinuousConstSMul ((α : B) → Γ α) (𝒜.deformationSliceBoundary hIJ hJB) :=
  letI := 𝒜.deformationSliceMulAction hIJ hJB
  haveI := 𝒜.continuousConstSMul_deformationSliceMulAction hIJ hJB
  SubMulAction.continuousConstSMul (𝒜.deformationSliceBoundarySubMulAction hIJ hJB)

/-- The boundary slice is the product of `E_(B ∖ I)` with the range of the inclusion of slices
`regLocusSliceBoundaryAtlasInclusion` of the slice of the boundary atlas. -/
theorem univ_prod_range_regLocusSliceBoundaryAtlasInclusion {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B) :
    (univ : Set ((α : ↥(B \ I)) → E α)) ×ˢ range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ) =
      𝒜.deformationSliceBoundary hIJ hJB := by
  ext q
  rw [mem_prod, range_regLocusSliceBoundaryAtlasInclusion,
    range_regLocusBoundaryAtlasInclusion, mem_deformationSliceBoundary]
  simp

variable (𝒜) in
/-- **The boundary slice is `E_(B ∖ I)` times the slice of the boundary atlas.** The
homeomorphism from `E_(B ∖ I)` times the slice of `𝒜.boundaryAtlas` onto the boundary slice
given by the product of the identity and the inclusion of slices
`regLocusSliceBoundaryAtlasInclusion`, a topological embedding with image the boundary slice. -/
def deformationSliceBoundaryHomeomorph {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ ≃ₜ
      𝒜.deformationSliceBoundary hIJ hJB :=
  (Topology.IsEmbedding.id.prodMap
      (𝒜.isEmbedding_regLocusSliceBoundaryAtlasInclusion hIJ)).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [range_prodMap, range_id]
      exact 𝒜.univ_prod_range_regLocusSliceBoundaryAtlasInclusion hIJ hJB))

/-- The homeomorphism onto the boundary slice sends `(e', y)` to
`(e', regLocusSliceBoundaryAtlasInclusion hIJ y)`. -/
@[simp]
theorem coe_deformationSliceBoundaryHomeomorph_apply {I J B : Finset A} (hIJ : I ⊆ J)
    (hJB : J ⊆ B)
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB q :
        ((α : ↥(B \ I)) → E α) × 𝒜.regLocusSlice hIJ) =
      (q.1, 𝒜.regLocusSliceBoundaryAtlasInclusion hIJ q.2) :=
  (rfl)

/-- **The slice on the boundary slice is the slice of the boundary atlas.** The slice restricted
to the boundary slice, with values in the physical boundary `∂ₓD_(I,J,B)`, composed with
`deformationSliceBoundaryHomeomorph`, is the slice `TauCeti.ImplicitAtlas.deformationSlice` of
the boundary atlas followed by Tau Ceti's homeomorphism `deformationBoundaryHomeomorph`. -/
theorem restrictMapsTo_deformationSlice_comp_deformationSliceBoundaryHomeomorph {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    ((𝒜.deformationSlice hIJ hJB).restrictMapsTo
          (𝒜.mapsTo_deformationSlice_deformationSliceBoundary hIJ hJB)).comp
        (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).toContinuousMap =
      (𝒜.deformationBoundaryHomeomorph I hJB).toContinuousMap.comp
        (𝒜.boundaryAtlas.deformationSlice hIJ hJB) := by
  ext q : 2
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_restrictMapsTo_apply,
    Homeomorph.coe_toContinuousMap, coe_deformationSliceBoundaryHomeomorph_apply,
    ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice]

/-- **The homeomorphism onto the boundary slice is `Γ_B`-equivariant**, for the action
`deformationSliceMulAction` of the boundary atlas on `E_(B ∖ I)` times its slice, by the
representations on `E_(B ∖ I)` and through `Γ_B → Γ_J` on the slice, and for the action
`deformationSliceBoundaryMulAction` on the boundary slice. -/
theorem deformationSliceBoundaryHomeomorph_smul {I J B : Finset A} {hIJ : I ⊆ J} {hJB : J ⊆ B}
    (g : (α : B) → Γ α)
    (q : ((α : ↥(B \ I)) → E α) × 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice hIJ) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSliceMulAction hIJ hJB
    letI := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
    𝒜.deformationSliceBoundaryHomeomorph hIJ hJB (g • q) =
      g • 𝒜.deformationSliceBoundaryHomeomorph hIJ hJB q := by
  let := 𝒜.deformationSliceMulAction hIJ hJB
  let := 𝒜.deformationSliceBoundaryMulAction hIJ hJB
  refine Subtype.ext ?_
  rw [coe_deformationSliceBoundaryMulAction_smul, coe_deformationSliceBoundaryHomeomorph_apply,
    coe_deformationSliceBoundaryHomeomorph_apply, deformationSliceMulAction_smul_def,
    deformationSliceMulAction_smul_def]
  refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
  simp

/-- **The supports on the boundary slice are those of the boundary atlas.** The preimage under
`deformationSliceBoundaryHomeomorph` of the support `{0} × L_K` of `K ⊆ X` on the boundary slice,
the preimage under the slice of `Z_K`, is the preimage under the slice of the boundary atlas of
the support of `K ∩ ∂X` in its deformation space. -/
theorem preimage_deformationSliceBoundaryHomeomorph_deformationSupport {I J B : Finset A}
    (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationSliceBoundaryHomeomorph hIJ hJB ⁻¹'
        (Subtype.val ⁻¹' (𝒜.deformationSlice hIJ hJB ⁻¹' 𝒜.deformationSupport I hJB K)) =
      𝒜.boundaryAtlas.deformationSlice hIJ hJB ⁻¹'
        𝒜.boundaryAtlas.deformationSupport I hJB (Subtype.val ⁻¹' K) := by
  ext q
  rw [mem_preimage, mem_preimage, mem_preimage, coe_deformationSliceBoundaryHomeomorph_apply,
    ← coe_deformationBoundaryHomeomorph_boundaryAtlas_deformationSlice,
    ← preimage_deformationBoundaryHomeomorph_deformationSupport, mem_preimage, mem_preimage,
    mem_preimage]

end TauCeti.ImplicitAtlasWithBoundary

end
