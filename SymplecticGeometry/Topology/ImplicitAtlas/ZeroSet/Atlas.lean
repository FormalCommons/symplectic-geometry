/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Data.Finset.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import TauCeti.Topology.ImplicitAtlas.Basic
import SymplecticGeometry.Algebra.BigOperators.Subset
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# The thickenings of the zero set of a section

Let `B` be a smooth manifold, possibly with boundary, `V → B` a smooth vector bundle with model
fibre `F`, and `s` a section of `V`. This file builds the topological data of Pardon's implicit
atlas on the zero set `{b | s b = 0}` (Pardon, Definition 5.3.1).

* An index `α : SectionThickeningIndex IB F V` is an open set `U_α ⊆ B`, a natural number
  `n_α` and a smooth bundle map `λ_α` from the trivial bundle `U_α × ℝ^{n_α}` to `V` over `U_α`,
  given as a family of continuous linear maps `ℝ^{n_α} →L V b` that vanishes off `U_α` and is
  smooth on `U_α` applied to each vector. Its obstruction space is
  `SectionThickeningIndex.Obstruction α = EuclideanSpace ℝ (Fin n_α)`.
* For a finite set `I` of indices, the thickened section
  `s_I(b, e) = s b + ∑_(α ∈ I) λ_α(b)(e_α)` (`SectionThickeningIndex.thickenedSection`) on
  `B × ∏_(α ∈ I) ℝ^{n_α}`, and the thickening `X_I` (`SectionThickeningIndex.thickening`), its
  zero set over `⋂_(α ∈ I) U_α`.
* The Kuranishi maps `X_I → ℝ^{n_α}` (`SectionThickeningIndex.kuranishi`), the coordinates
  `e_α`, and the footprint maps `ψ_IJ : Z_IJ → X_I` (`SectionThickeningIndex.footprintMap`),
  which forget the coordinates outside `I`. A footprint map is injective, its image is the open
  set of points of `X_I` over `⋂_(α ∈ J) U_α` (`SectionThickeningIndex.range_footprintMap`), and
  it is a quotient map onto it.
* The identification `SectionThickeningIndex.baseHomeomorph` of `X_∅` with the zero set of `s`.
* The boundaries `∂X_I` (`SectionThickeningIndex.boundary`), the points of `X_I` over the boundary
  `ModelWithCorners.boundary` of `B`.
* In a trivialization `e` of `V`: the bundle maps `b ↦ e_b ∘ λ_α(b)` are continuous on
  `U_α ∩ e.baseSet` (`SectionThickeningIndex.continuousOn_continuousLinearMapAt_comp_map`), and
  the fibre coordinate of `s_I` is that of `s` plus `∑_(α ∈ I) e_b(λ_α(b)(e_α))`
  (`SectionThickeningIndex.trivialization_thickenedSection_snd`).
* For a trivialization `e` of `V` in its atlas and a linear map `L : ℝ^n → F`, the index
  `SectionThickeningIndex.ofTrivialization e L` with `U = e.baseSet` and `λ(b) = e_b⁻¹ ∘ L`,
  onto `V b` over `U` exactly when `L` is onto
  (`SectionThickeningIndex.surjective_ofTrivialization_map_iff`).
  When `F` is finite-dimensional, every point lies in the domain of an index that is onto the
  fibre there (`SectionThickeningIndex.exists_mem_domain_surjective_map`).

These are the data of the atlas of the section; its regular loci and its axioms are built on top
of them. The construction, and the proofs about the footprint maps, adapt those of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData` for a map on an open subset of a vector space:
`TauCeti.ImplicitAtlas.ThickeningData.thickenedSection_extendByZero₂`,
`TauCeti.ImplicitAtlas.ThickeningData.restrict₂_mem_thickening`,
`TauCeti.ImplicitAtlas.ThickeningData.continuous_footprintMap`,
`TauCeti.ImplicitAtlas.ThickeningData.range_footprintMap`,
`TauCeti.ImplicitAtlas.ThickeningData.range_footprintMap_inter`,
`TauCeti.ImplicitAtlas.ThickeningData.footprintMap_injective`,
`TauCeti.ImplicitAtlas.ThickeningData.isQuotientMap_footprintMap` and
`TauCeti.ImplicitAtlas.ThickeningData.baseHomeomorph`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 5.3.1.
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (Bundle.TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V]

variable (IB F V) in
/-- An **index of the atlas of a section** of `V` (Pardon, Definition 5.3.1): an open set
`U_α ⊆ B` (`domain`), a natural number `n_α` (`rank`) and a smooth bundle map
`λ_α : U_α × ℝ^{n_α} → V|_{U_α}` (`map`). The bundle map is a family of continuous linear maps
`ℝ^{n_α} →L V b` whose section `b ↦ λ_α(b)(e)` of `V` is smooth on `U_α` for each `e`. Pardon
allows any finite-dimensional obstruction space; here it is `ℝ^{n_α}`, to which every such space
is isomorphic.
Only its values over `U_α` enter the thickenings, so it is normalised to vanish off `U_α`. -/
@[ext]
structure SectionThickeningIndex where
  /-- The open set `U_α` over which the index thickens. -/
  domain : Set B
  isOpen_domain : IsOpen domain
  /-- The dimension `n_α` of the obstruction space `ℝ^{n_α}`. -/
  rank : ℕ
  /-- The linear maps `λ_α(b) : ℝ^{n_α} → V b`, for `b ∈ U_α`. -/
  map : (b : B) → EuclideanSpace ℝ (Fin rank) →L[ℝ] V b
  contMDiffOn_map : ∀ e, ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞
    (fun b ↦ Bundle.TotalSpace.mk' F b (map b e)) domain
  map_eq_zero_of_notMem : ∀ b ∉ domain, map b = 0

namespace SectionThickeningIndex

/-- The obstruction space `ℝ^{n_α}` of an index. -/
abbrev Obstruction (α : SectionThickeningIndex IB F V) : Type :=
  EuclideanSpace ℝ (Fin α.rank)

variable (s : (b : B) → V b)

/-- The **thickened section** `s_I(b, e) = s b + ∑_(α ∈ I) λ_α(b)(e_α)` on
`B × ∏_(α ∈ I) ℝ^{n_α}`, with values in the fibre of `V` over `b`. -/
def thickenedSection (I : Finset (SectionThickeningIndex IB F V))
    (p : B × ((α : I) → Obstruction α.val)) : V p.1 :=
  s p.1 + ∑ α : I, α.val.map p.1 (p.2 α)

/-- The thickened section at `(b, e)` is `s b + ∑_(α ∈ I) λ_α(b)(e_α)`. -/
theorem thickenedSection_apply (I : Finset (SectionThickeningIndex IB F V))
    (p : B × ((α : I) → Obstruction α.val)) :
    thickenedSection s I p = s p.1 + ∑ α : I, α.val.map p.1 (p.2 α) :=
  (rfl)

/-- At the empty index set the thickened section is `s` itself. -/
@[simp]
theorem thickenedSection_empty (p : B × ((α : (∅ : Finset (SectionThickeningIndex IB F V))) →
    Obstruction α.val)) : thickenedSection s ∅ p = s p.1 := by
  simp [thickenedSection]

/-- The **thickening** `X_I`: the points `(b, e)` with `b ∈ ⋂_(α ∈ I) U_α` at which the thickened
section vanishes. -/
def thickening (I : Finset (SectionThickeningIndex IB F V)) :
    Set (B × ((α : I) → Obstruction α.val)) :=
  {p | (∀ α : I, p.1 ∈ α.val.domain) ∧ thickenedSection s I p = 0}

variable {s} in
/-- A point lies in the thickening when its base point lies in every `U_α`, `α ∈ I`, and the
thickened section vanishes there. -/
@[simp]
theorem mem_thickening {I : Finset (SectionThickeningIndex IB F V)}
    {p : B × ((α : I) → Obstruction α.val)} :
    p ∈ thickening s I ↔ (∀ α : I, p.1 ∈ α.val.domain) ∧ thickenedSection s I p = 0 :=
  Iff.rfl

variable {s} in
/-- The point `(b, 0)` lies in `X_I` when `s b = 0` and `b ∈ U_α` for every `α ∈ I`. -/
theorem mk_zero_mem_thickening {I : Finset (SectionThickeningIndex IB F V)} {b : B}
    (hb : ∀ α : I, b ∈ α.val.domain) (hs0 : s b = 0) :
    ((b, 0) : B × ((α : I) → Obstruction α.val)) ∈ thickening s I :=
  mem_thickening.2 ⟨hb, by simp [thickenedSection_apply, hs0]⟩

/-- The Kuranishi map `X_J → ℝ^{n_α}`, `α ∈ J`, the coordinate `e_α`. -/
def kuranishi (J : Finset (SectionThickeningIndex IB F V)) (α : J) (x : thickening s J) :
    Obstruction α.val :=
  x.val.2 α

/-- The Kuranishi map is the coordinate `e_α`. -/
@[simp]
theorem kuranishi_apply (J : Finset (SectionThickeningIndex IB F V)) (α : J)
    (x : thickening s J) : kuranishi s J α x = x.val.2 α :=
  (rfl)

/-- The Kuranishi maps are continuous. -/
theorem continuous_kuranishi (J : Finset (SectionThickeningIndex IB F V)) (α : J) :
    Continuous (kuranishi s J α) :=
  (continuous_apply α).comp continuous_subtypeVal.snd

/-! ### Extension by zero -/

/-- Extending the obstruction coordinates by zero does not change the thickened section. -/
@[simp]
theorem thickenedSection_extendByZero₂ [DecidableEq (SectionThickeningIndex IB F V)]
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) (b : B)
    (e : (α : I) → Obstruction α.val) :
    thickenedSection s J (b, Finset.extendByZero₂ J e) = thickenedSection s I (b, e) := by
  simp only [thickenedSection]
  congr 1
  refine ((Finset.sum_congr rfl fun α _ ↦ ?_).trans
    (Finset.sum_coe_sort_of_subset h fun α hαI ↦ ?_)).symm
  · simp
  · simp [Finset.extendByZero₂_of_notMem e α hαI]

variable {s}

/-- Forgetting the coordinates `e_(J \ I)` of a point of `X_J` at which they vanish gives a
point of `X_I`. -/
theorem restrict₂_mem_thickening {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    {p : B × ((α : J) → Obstruction α.val)} (hp : p ∈ thickening s J)
    (hz : ∀ α : J, α.val ∉ I → p.2 α = 0) :
    (p.1, Finset.restrict₂ (π := Obstruction) h p.2) ∈ thickening s I := by
  classical
  refine ⟨fun α ↦ hp.1 ⟨α.val, h α.property⟩, ?_⟩
  rw [← thickenedSection_extendByZero₂ s h, Finset.extendByZero₂_restrict₂ h hz]
  exact hp.2

/-- Extending the coordinates of a point of `X_I` by zero gives a point of `X_J`, when its base
point lies in `U_α` for every `α ∈ J`. -/
theorem extendByZero₂_mem_thickening [DecidableEq (SectionThickeningIndex IB F V)]
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    {q : B × ((α : I) → Obstruction α.val)} (hq : q ∈ thickening s I)
    (hJ : ∀ α : J, q.1 ∈ α.val.domain) :
    (q.1, Finset.extendByZero₂ J q.2) ∈ thickening s J :=
  ⟨hJ, (thickenedSection_extendByZero₂ s h q.1 q.2).trans hq.2⟩

/-! ### The footprint maps -/

variable (s) in
/-- The footprint map `ψ_IJ : Z_IJ → X_I`, forgetting the coordinates `e_(J \ I)`, which vanish
on `Z_IJ`. -/
def footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) : thickening s I :=
  ⟨(x.val.val.1, Finset.restrict₂ (π := Obstruction) h x.val.val.2),
    restrict₂_mem_thickening h x.val.property fun α hα ↦
      TauCeti.mem_kuranishiZeroSet.1 x.property α hα⟩

/-- The footprint map keeps the base point and the coordinates `e_I`. -/
@[simp]
theorem coe_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) :
    (footprintMap s h x : B × ((α : I) → Obstruction α.val)) =
      (x.val.val.1, Finset.restrict₂ (π := Obstruction) h x.val.val.2) :=
  (rfl)

/-- The footprint maps are continuous. -/
theorem continuous_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) :
    Continuous (footprintMap s h) := by
  have hc : Continuous fun x : TauCeti.kuranishiZeroSet (kuranishi s) I J ↦ x.val.val :=
    continuous_subtypeVal.comp continuous_subtypeVal
  exact (hc.fst.prodMk (continuous_pi fun α ↦
    (continuous_apply (⟨α.val, h α.property⟩ : J)).comp hc.snd)).subtype_mk _

/-- The footprint map `ψ_II` is the identity. -/
@[simp]
theorem footprintMap_self (I : Finset (SectionThickeningIndex IB F V)) (x : thickening s I) :
    footprintMap s (subset_refl I) ⟨x, TauCeti.mem_kuranishiZeroSet_self (kuranishi s) x⟩ = x :=
  (rfl)

/-- The cocycle condition `ψ_IJ ∘ ψ_JK = ψ_IK` on the common domain. -/
theorem footprintMap_footprintMap {I J K : Finset (SectionThickeningIndex IB F V)}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (x : TauCeti.kuranishiZeroSet (kuranishi s) J K)
    (hx : footprintMap s hJK x ∈ TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx' : x.val ∈ TauCeti.kuranishiZeroSet (kuranishi s) I K) :
    footprintMap s hIJ ⟨footprintMap s hJK x, hx⟩ = footprintMap s (hIJ.trans hJK) ⟨x, hx'⟩ :=
  (rfl)

/-- The Kuranishi maps are compatible with the footprint maps: `s_α ∘ ψ_IJ = s_α` for `α ∈ I`. -/
theorem kuranishi_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) (α : I) :
    kuranishi s I α (footprintMap s h x) = kuranishi s J ⟨α, h α.property⟩ x :=
  (rfl)

/-- The image `U_IJ` of the footprint map `ψ_IJ` is the set of points of `X_I` lying over
`⋂_(α ∈ J) U_α`. -/
theorem range_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) :
    range (footprintMap s h) = {y | ∀ α : J, y.val.1 ∈ α.val.domain} := by
  classical
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩ α
    exact x.val.property.1 α
  · refine ⟨⟨⟨_, extendByZero₂_mem_thickening h y.property hy⟩,
      TauCeti.mem_kuranishiZeroSet.2 fun α hα ↦ Finset.extendByZero₂_of_notMem _ α hα⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl (Finset.restrict₂_extendByZero₂ h _))

/-- The image `U_IJ` of the footprint map is open. -/
theorem isOpen_range_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) :
    IsOpen (range (footprintMap s h)) := by
  rw [range_footprintMap h]
  have : {y : thickening s I | ∀ α : J, y.val.1 ∈ α.val.domain} =
      (fun y : thickening s I ↦ y.val.1) ⁻¹' ⋂ α : J, α.val.domain := by
    ext
    simp
  rw [this]
  exact (isOpen_iInter_of_finite fun α : J ↦ α.val.isOpen_domain).preimage
    continuous_subtypeVal.fst

/-- `U_IJ₁ ∩ U_IJ₂ = U_I(J₁ ∪ J₂)`. -/
theorem range_footprintMap_inter [DecidableEq (SectionThickeningIndex IB F V)]
    {I J₁ J₂ : Finset (SectionThickeningIndex IB F V)} (h₁ : I ⊆ J₁) (h₂ : I ⊆ J₂) :
    range (footprintMap s h₁) ∩ range (footprintMap s h₂) =
      range (footprintMap s (h₁.trans (Finset.subset_union_left (s₂ := J₂)))) := by
  simp only [range_footprintMap]
  ext
  simp only [mem_inter_iff, mem_ofPred_eq, Subtype.forall, Finset.mem_union]
  exact ⟨fun h α hα ↦ hα.elim (h.1 α) (h.2 α), fun h ↦
    ⟨fun α hα ↦ h α (Or.inl hα), fun α hα ↦ h α (Or.inr hα)⟩⟩

/-- `ψ_IJ⁻¹(U_IK) = U_JK ∩ Z_IJ`. -/
theorem footprintMap_mem_range_iff {I J K : Finset (SectionThickeningIndex IB F V)}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) :
    footprintMap s hIJ x ∈ range (footprintMap s (hIJ.trans hJK)) ↔
      x.val ∈ range (footprintMap s hJK) := by
  simp only [range_footprintMap, mem_ofPred_eq, coe_footprintMap]

/-- The footprint map `ψ_IJ` is injective: the coordinates it forgets vanish on `Z_IJ`. -/
theorem footprintMap_injective {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) :
    Injective (footprintMap s h) := by
  classical
  intro x y hxy
  have h₁ := congrArg (fun z : thickening s I ↦ z.val.1) hxy
  have h₂ := congrArg (fun z : thickening s I ↦ Finset.extendByZero₂ J z.val.2) hxy
  simp only [coe_footprintMap] at h₁ h₂
  rw [Finset.extendByZero₂_restrict₂ (f := x.val.val.2) h fun α hα ↦
      TauCeti.mem_kuranishiZeroSet.1 x.property α hα,
    Finset.extendByZero₂_restrict₂ (f := y.val.val.2) h fun α hα ↦
      TauCeti.mem_kuranishiZeroSet.1 y.property α hα] at h₂
  exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))

/-- The inverse of the footprint map on its image, extending by zero. -/
private def footprintMapInv [DecidableEq (SectionThickeningIndex IB F V)]
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (y : range (footprintMap s h)) : TauCeti.kuranishiZeroSet (kuranishi s) I J :=
  ⟨⟨(y.val.val.1, Finset.extendByZero₂ J y.val.val.2), extendByZero₂_mem_thickening h
      y.val.property ((range_footprintMap h).subset y.property)⟩,
    TauCeti.mem_kuranishiZeroSet.2 fun α hα ↦ Finset.extendByZero₂_of_notMem _ α hα⟩

/-- The footprint map is a quotient map onto its image: extension by zero is a continuous
inverse. -/
theorem isQuotientMap_footprintMap {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J) :
    IsQuotientMap (rangeFactorization (footprintMap s h)) := by
  classical
  exact IsQuotientMap.of_inverse (f := footprintMapInv h)
    ((((continuous_subtypeVal.comp continuous_subtypeVal).fst.prodMk
      ((Finset.continuous_extendByZero₂ J).comp
        (continuous_subtypeVal.comp continuous_subtypeVal).snd)).subtype_mk _).subtype_mk _)
    (continuous_footprintMap h).rangeFactorization
    fun _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (Finset.restrict₂_extendByZero₂ h _)))

/-! ### The thickening at the empty index set -/

/-- The thickening `X_∅` is the zero set of `s`. -/
noncomputable def baseHomeomorph (s : (b : B) → V b) :
    thickening s (∅ : Finset (SectionThickeningIndex IB F V)) ≃ₜ {b | s b = 0} where
  toFun p := ⟨p.val.1, by
    have h := p.property.2
    simp only [thickenedSection_empty] at h
    exact h⟩
  invFun b := ⟨(b.val, 0), ⟨fun α ↦ (Finset.notMem_empty _ α.property).elim,
    by
      simp only [thickenedSection_empty]
      exact b.property⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (funext fun α ↦ (Finset.notMem_empty _ α.property).elim))
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal.fst
  continuous_invFun := continuous_induced_rng.2 (continuous_subtypeVal.prodMk continuous_const)

/-- The identification of `X_∅` with the zero set keeps the base point. -/
@[simp]
theorem coe_baseHomeomorph_apply
    (p : thickening s (∅ : Finset (SectionThickeningIndex IB F V))) :
    (baseHomeomorph s p : B) = p.val.1 :=
  (rfl)

/-- The inverse identification of the zero set with `X_∅` puts the zero obstruction over `b`. -/
@[simp]
theorem coe_baseHomeomorph_symm_apply (b : {b | s b = 0}) :
    ((baseHomeomorph (IB := IB) (F := F) s).symm b :
      B × ((α : (∅ : Finset (SectionThickeningIndex IB F V))) → Obstruction α.val)) =
      (b.val, 0) :=
  (rfl)

/-! ### The boundaries -/

variable (s) in
/-- The **boundary** `∂X_I` of the thickening: its points over the boundary of `B`. -/
def boundary (I : Finset (SectionThickeningIndex IB F V)) : Set (thickening s I) :=
  {x | x.val.1 ∈ IB.boundary B}

/-- A point lies in `∂X_I` when its base point lies in the boundary of `B`. -/
@[simp]
theorem mem_boundary {I : Finset (SectionThickeningIndex IB F V)} {x : thickening s I} :
    x ∈ boundary s I ↔ x.val.1 ∈ IB.boundary B :=
  Iff.rfl

/-- The boundary `∂X_I` is closed, since the boundary of the `C¹` manifold `B` is. -/
theorem isClosed_boundary [IsManifold IB 1 B] (I : Finset (SectionThickeningIndex IB F V)) :
    IsClosed (boundary s I) :=
  (IB.isClosed_boundary (M := B) one_ne_zero).preimage continuous_subtypeVal.fst

/-- The identification of `X_∅` with the zero set takes `∂X_∅` to the points of the zero set on
the boundary of `B`. -/
theorem boundary_empty :
    boundary s (∅ : Finset (SectionThickeningIndex IB F V)) =
      baseHomeomorph s ⁻¹' {y | y.val ∈ IB.boundary B} :=
  (rfl)

/-- `ψ_IJ⁻¹(∂X_I) = Z_IJ ∩ ∂X_J`: the footprint map keeps the base point. -/
theorem footprintMap_mem_boundary_iff {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) :
    footprintMap s h x ∈ boundary s I ↔ x.val ∈ boundary s J :=
  Iff.rfl

/-! ### In a trivialization of `V` -/

variable [VectorBundle ℝ F V]

/-- In a trivialization `e` of `V`, the bundle map `λ_α` read in `e`, `b ↦ e_b ∘ λ_α(b)`, is
continuous on `U_α ∩ e.baseSet`. -/
theorem continuousOn_continuousLinearMapAt_comp_map (α : SectionThickeningIndex IB F V)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] :
    ContinuousOn (fun b ↦ (e.continuousLinearMapAt ℝ b).comp (α.map b))
      (α.domain ∩ e.baseSet) := by
  refine continuousOn_clm_apply.2 fun w ↦ ?_
  have h : ContinuousOn (fun b ↦ (e ⟨b, α.map b w⟩).2) (α.domain ∩ e.baseSet) :=
    (e.continuousOn.comp ((α.contMDiffOn_map w).continuousOn.mono inter_subset_left)
      fun b hb ↦ e.mem_source.2 hb.2).snd
  refine h.congr fun b hb ↦ ?_
  simp [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb.2]

/-- In a trivialization `e` of `V`, the maps `b ↦ e_b ∘ λ_α(b)` of the indices `α ∈ I`, summed
over the coordinates of `∏_(α ∈ I) ℝ^{n_α}`, form a map that is continuous at each point of
`⋂_(α ∈ I) U_α ∩ e.baseSet`. -/
theorem continuousAt_sum_continuousLinearMapAt_comp_map_comp_proj
    {I : Finset (SectionThickeningIndex IB F V)}
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] {b : B} (hb : ∀ α : I, b ∈ α.val.domain) (hbe : b ∈ e.baseSet) :
    ContinuousAt (fun b ↦ ∑ α : I, ((e.continuousLinearMapAt ℝ b).comp (α.val.map b)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun α : I ↦ Obstruction α.val) α)) b :=
  tendsto_finsetSum _ fun α _ ↦ ((continuousOn_continuousLinearMapAt_comp_map α.val e).continuousAt
    (Filter.inter_mem (α.val.isOpen_domain.mem_nhds (hb α)) (e.open_baseSet.mem_nhds hbe))).clm_comp
    continuousAt_const

/-- Over the base set of a trivialization `e` of `V`, the fibre coordinate in `e` of the thickened
section at `(b, v)` is that of `s` at `b` plus `∑_(α ∈ I) e_b(λ_α(b)(v_α))`. -/
theorem trivialization_thickenedSection_snd
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] {I : Finset (SectionThickeningIndex IB F V)}
    {p : B × ((α : I) → Obstruction α.val)} (hp : p.1 ∈ e.baseSet) :
    (e ⟨p.1, thickenedSection s I p⟩).2 =
      (e ⟨p.1, s p.1⟩).2 + ∑ α : I, e.continuousLinearMapAt ℝ p.1 (α.val.map p.1 (p.2 α)) := by
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, thickenedSection_apply, map_add,
    map_sum, e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp]

/-! ### The index of a trivialization -/

section OfTrivialization

variable [ContMDiffVectorBundle ∞ F V IB] {n : ℕ}

-- Exposed so that its rank is `n` by definition, which the statements of
-- `ofTrivialization_map`, `ofTrivialization_map_apply` and `ofTrivialization_map_apply'` need in
-- order to type-check.
/-- The **index of a trivialization**: for a trivialization `e` of `V` in its atlas and a
continuous linear map `L : ℝ^n → F`, the index with domain `U = e.baseSet`, rank `n` and bundle
map `λ(b) = e_b⁻¹ ∘ L`, which vanishes off `U` since `e.symmL` does. -/
@[expose] noncomputable def ofTrivialization
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
    [MemTrivializationAtlas e] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) :
    SectionThickeningIndex IB F V where
  domain := e.baseSet
  isOpen_domain := e.open_baseSet
  rank := n
  map b := (e.symmL ℝ b).comp L
  contMDiffOn_map _ := e.contMDiffOn_section_symmL subset_rfl contMDiffOn_const
  map_eq_zero_of_notMem b hb := by
    ext v
    simp [e.symmL_apply_of_notMem hb]

variable (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → B))
  [MemTrivializationAtlas e] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F)

/-- The domain of the index of a trivialization is its base set. -/
@[simp]
theorem ofTrivialization_domain : (ofTrivialization (IB := IB) e L).domain = e.baseSet :=
  (rfl)

/-- The rank of the index of a trivialization `e` and a map `L : ℝ^n → F` is `n`. -/
@[simp]
theorem ofTrivialization_rank : (ofTrivialization (IB := IB) e L).rank = n :=
  (rfl)

-- Not `@[simp]`: stated in the type of its right-hand side, it closes its own statement under
-- `simp only`, but as a simp lemma it would rewrite the left-hand sides of the simp lemmas
-- `ofTrivialization_map_apply` and `ofTrivialization_map_apply'` before they apply.
/-- The bundle map of the index of a trivialization `e` and a map `L` is `b ↦ e_b⁻¹ ∘ L`. -/
theorem ofTrivialization_map (b : B) :
    Eq (α := EuclideanSpace ℝ (Fin n) →L[ℝ] V b) ((ofTrivialization (IB := IB) e L).map b)
      ((e.symmL ℝ b).comp L) :=
  (rfl)

/-- The bundle map of the index of a trivialization `e` and a map `L` takes `v` to `e_b⁻¹(L v)`. -/
@[simp]
theorem ofTrivialization_map_apply (b : B) (v : EuclideanSpace ℝ (Fin n)) :
    (ofTrivialization (IB := IB) e L).map b v = e.symmL ℝ b (L v) :=
  (rfl)

-- `ofTrivialization_map_apply` with `v` in the obstruction space, so that simp also rewrites
-- when `v` has type `Obstruction` or `EuclideanSpace ℝ (Fin rank)`: seeing that `rank` is `n`
-- unfolds `ofTrivialization`, which simp does not do. This form does not apply to
-- `v : EuclideanSpace ℝ (Fin n)`, so both are simp lemmas. Its priority is low so that
-- `map_zero`, `map_add` and `map_smul` act on the bundle map first: once this lemma has fired,
-- the argument of `L` has type `Obstruction`, and those lemmas no longer apply to `L`.
/-- The bundle map of the index of a trivialization `e` and a map `L` takes a vector `v` of its
obstruction space to `e_b⁻¹(L v)`. -/
@[simp low]
theorem ofTrivialization_map_apply' (b : B) (v : (ofTrivialization (IB := IB) e L).Obstruction) :
    (ofTrivialization (IB := IB) e L).map b v = e.symmL ℝ b (L v) :=
  (rfl)

/-- At a point `b` of the base set of `e`, the bundle map of the index of `e` and `L` is onto
`V b` exactly when `L` is onto `F`. -/
theorem surjective_ofTrivialization_map_iff {b : B} (hb : b ∈ e.baseSet) :
    Surjective ((ofTrivialization (IB := IB) e L).map b) ↔ Surjective L := by
  have h : ⇑((ofTrivialization (IB := IB) e L).map b) =
      (e.continuousLinearEquivAt ℝ b hb).symm ∘ L :=
    funext fun v : EuclideanSpace ℝ (Fin n) ↦ by
      rw [ofTrivialization_map_apply, ← e.symm_continuousLinearEquivAt_eq' hb, comp_apply,
        ContinuousLinearEquiv.coe_coe]
  rw [h]
  exact Surjective.of_comp_iff' (e.continuousLinearEquivAt ℝ b hb).symm.bijective L

end OfTrivialization

variable [ContMDiffVectorBundle ∞ F V IB] in
/-- **Every point is covered by an index that is onto the fibre.** If the model fibre `F` is
finite-dimensional, every point `b` of `B` lies in the domain `U_α` of an index `α` whose bundle
map `λ_α(b)` is onto `V b`: the index of the trivialization of `V` at `b` and of a linear
isomorphism `ℝ^{dim F} ≃ F`. -/
theorem exists_mem_domain_surjective_map [FiniteDimensional ℝ F] (b : B) :
    ∃ α : SectionThickeningIndex IB F V, b ∈ α.domain ∧ Surjective (α.map b) := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨ofTrivialization (trivializationAt F V b) L.toContinuousLinearMap,
    mem_baseSet_trivializationAt F V b, ?_⟩
  rw [surjective_ofTrivialization_map_iff _ _ (mem_baseSet_trivializationAt F V b)]
  exact L.surjective

end SectionThickeningIndex

end SymplecticGeometry

end
