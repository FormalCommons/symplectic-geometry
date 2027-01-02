/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Local diffeomorphisms at a point and their local inverses

A map `f` is a `C^n` local diffeomorphism at `x` when it agrees, on the source of some `C^n`
partial diffeomorphism containing `x`, with that partial diffeomorphism. Mathlib's
`IsLocalDiffeomorphAt` is defined this way, but its body is not exposed to other modules, which
only see the chosen local inverse `Λ = IsLocalDiffeomorphAt.localInverse`. Tau Ceti's
`IsLocalDiffeomorphAt.eqOn_localInverse_symm` says that `f` agrees with `Λ.symm` on the target of
`Λ`. So `Λ.symm` is a partial diffeomorphism that `f` agrees with (the converse is Tau Ceti's
`TauCeti.isLocalDiffeomorphAt_of_eqOn`), and `f` is a local diffeomorphism at every point of the
target of `Λ`, not only at `x`.

## Main results

* `IsLocalDiffeomorphAt.isLocalDiffeomorphOn_localInverse_target`: a local diffeomorphism `f` at
  `x` is a local diffeomorphism on the target of `hf.localInverse`.
* `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_symm_coe`: the inverse of the differential
  of a local diffeomorphism `f` at `x` is the differential of its local inverse at `f x`.
* `IsLocalDiffeomorphAt.tendsto_localInverse`: the local inverse of a local diffeomorphism `f`
  at `x` tends to `x` at `f x`.
* `IsLocalDiffeomorphAt.image_mem_nhds`: a local diffeomorphism `f` at `x` sends every
  neighbourhood of `x` onto a neighbourhood of `f x`.
* `IsLocalDiffeomorphAt.comp_iff_left`: composing on the left with a local diffeomorphism at the
  image point, a map continuous at `x` is a local diffeomorphism at `x` exactly when the composite
  is. It is the left-hand partner of Tau Ceti's `IsLocalDiffeomorphAt.comp_iff_right`, and
  combines Tau Ceti's `IsLocalDiffeomorphAt.of_comp_left` with Mathlib's
  `IsLocalDiffeomorphAt.comp`.
* `IsLocalDiffeomorphAt.comp_mdifferentiableAt_iff`: composing on the left with a local
  diffeomorphism at the image point, a map continuous at a point is differentiable there exactly
  when the composite is. It is the differentiable counterpart of Tau Ceti's
  `IsLocalDiffeomorphAt.comp_contMDiffAt_iff`, and follows the proof of Tau Ceti's
  `IsLocalDiffeomorphAt.comp_contMDiffWithinAt_iff`.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eqOn`: a local diffeomorphism `Φ : M → E` at `x`
  agrees, on its source, with a chart of the maximal atlas of `M` that contains `x` and lies
  inside any given neighbourhood of `x`. It restricts the chart that Tau Ceti's
  `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eventuallyEq` pulls back from the identity chart
  of `E`.
* `IsLocalDiffeomorphAt.exists_tendsto_eventually_eq_comp`: a map that tends to `f x` along a
  filter and is eventually differentiable, such as a curve, lifts through a local diffeomorphism
  `f` at `x` to a map that tends to `x` and is eventually differentiable.
* `IsLocalDiffeomorphAt.exists_contMDiffAt_transition`: two maps that agree wherever two local
  diffeomorphisms into a common manifold do are related, near a point, by a map smooth there, as
  the transition maps of a gluing must be.
* `isLocalDiffeomorph_id`: the identity of a manifold is a local diffeomorphism.
* `isOpen_setOfPred_isLocalDiffeomorphAt`: the points at which a map is a local diffeomorphism
  form an open set, by Tau Ceti's `IsLocalDiffeomorphAt.eventually`.
* `isLocalDiffeomorphAt_smul_iff`: a map that commutes with actions of a group by `C^n` maps is a
  local diffeomorphism at `g • x` exactly when it is one at `x`. It composes with Tau Ceti's
  diffeomorphisms `Diffeomorph.constSmul` and applies Tau Ceti's
  `Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff` and
  `Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff`.
* `ContinuousLinearEquiv.isLocalDiffeomorph`: a continuous linear equivalence of normed spaces
  is a local diffeomorphism, for every `n`; `isLocalDiffeomorph_neg` is the case of negation.
* `TauCeti.isLocalDiffeomorphAt_of_bijective_mfderiv`: the inverse function theorem with a
  bijective differential, for a source modelled on a finite-dimensional space. It adapts Tau
  Ceti's holomorphic `MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv` to real `C^n`
  maps, applying Tau Ceti's `TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq` to the equivalence that
  the bijection gives.
* `IsLocalDiffeomorph.coe_image`, `IsLocalDiffeomorph.mem_image_iff`: the open image of a local
  diffeomorphism, Mathlib's `IsLocalDiffeomorph.image`, is its range, as a set and pointwise.
  Mathlib states this only for the underlying carrier, as `IsLocalDiffeomorph.image_coe`.
* `ModelWithCorners.isLocalDiffeomorphAt_coe`: a model with corners is a local diffeomorphism at
  every point that it sends into the interior of its range.
* `PartialDiffeomorph.contMDiffAt`: a partial diffeomorphism is `C^n` at each point of its
  source.
* `PartialDiffeomorph.contMDiffAt_of_contDiffAt_comp_symm`: for a partial diffeomorphism `Φ` onto
  an open subset of a normed space, a map `g` is `C^m` at a point of the source of `Φ` when
  `g ∘ Φ.symm` is `C^m` at its image, for `m ≤ n`. It applies Tau Ceti's
  `IsLocalDiffeomorphAt.contMDiffAt_comp_iff` to `Φ.symm`.
* `PartialDiffeomorph.contDiffOn_comp_symm`: in the other direction, a map that is `C^k` on a set
  `U`, `k ≤ n`, read in such a partial diffeomorphism `Φ`, is `C^k` on the points of the target of
  `Φ` that `Φ.symm` sends into `U`.
* `PartialDiffeomorph.symm_symm`: the inverse of the inverse of `Φ` is `Φ`.
* `PartialDiffeomorph.symm_source`, `PartialDiffeomorph.symm_target`: the inverse of `Φ` has the
  target of `Φ` as its source, and the source of `Φ` as its target.
* `PartialDiffeomorph.isCompact_image_of_subset_source`: a partial diffeomorphism sends compact
  subsets of its source to compact sets; it is
  `OpenPartialHomeomorph.isCompact_image_of_subset_source` applied to `Φ.toOpenPartialHomeomorph`.
* `PartialDiffeomorph.isOpen_inter_preimage`: the points of the source of a partial
  diffeomorphism that it sends into an open set form an open set; it is
  `OpenPartialHomeomorph.isOpen_inter_preimage` applied to `Φ.toOpenPartialHomeomorph`.
* `PartialDiffeomorph.isOpen_inter_preimage_symm`: likewise, the points of the target that
  `Φ.symm` sends into an open set form an open set.
* `Diffeomorph.toPartialDiffeomorph_trans_source`, `Diffeomorph.coe_toPartialDiffeomorph_trans`:
  a diffeomorphism `φ` read as a partial diffeomorphism, followed by a partial diffeomorphism
  `Ψ`, has source `φ ⁻¹' Ψ.source` and is the map `Ψ ∘ φ`.
* `Diffeomorph.trans_toPartialDiffeomorph_source`, `Diffeomorph.coe_trans_toPartialDiffeomorph`:
  a partial diffeomorphism `Φ` followed by a diffeomorphism `ψ`, read as a partial
  diffeomorphism, has the source of `Φ` and is the map `ψ ∘ Φ`.
-/

public section

open Set Function
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} {f : M → N} {x : M}

namespace IsLocalDiffeomorphAt

/-- A local diffeomorphism `f` at `x` is a local diffeomorphism at every point of the target of
its local inverse. -/
theorem isLocalDiffeomorphOn_localInverse_target (hf : IsLocalDiffeomorphAt I J n f x) :
    IsLocalDiffeomorphOn I J n f hf.localInverse.target := fun z ↦
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := hf.localInverse.symm) (by simp)
    (by simpa using hf.eqOn_localInverse_symm)

/-- The inverse of the differential of a local diffeomorphism `f` at `x`, as a continuous linear
equivalence, is the differential of the local inverse of `f` at `f x`. Mathlib states the forward
map, as `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe`; Tau Ceti's
`IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_symm_apply` states this pointwise, for the
inverse of any partial diffeomorphism that agrees with `f` on its source, which contains `x`. -/
@[simp]
theorem mfderivToContinuousLinearEquiv_symm_coe (hf : IsLocalDiffeomorphAt I J n f x)
    (hn : n ≠ 0) :
    ((hf.mfderivToContinuousLinearEquiv hn).symm : TangentSpace J (f x) →L[𝕜] TangentSpace I x) =
      mfderiv J I hf.localInverse (f x) :=
  (rfl)

open Filter Topology in
/-- The local inverse of a local diffeomorphism `f` at `x` tends to `x` at `f x`. -/
theorem tendsto_localInverse (hf : IsLocalDiffeomorphAt I J n f x) :
    Tendsto hf.localInverse (𝓝 (f x)) (𝓝 x) := by
  simpa [hf.localInverse_left_inv hf.localInverse_mem_target] using
    hf.continuousAt_localInverse.tendsto

open Filter Topology in
/-- A local diffeomorphism `f` at `x` sends every neighbourhood of `x` onto a neighbourhood of
`f x`. -/
theorem image_mem_nhds (hf : IsLocalDiffeomorphAt I J n f x) {s : Set M} (hs : s ∈ 𝓝 x) :
    f '' s ∈ 𝓝 (f x) := by
  filter_upwards [hf.tendsto_localInverse hs, hf.localInverse_eventuallyEq_right] with y hy hy'
  exact ⟨_, hy, hy'⟩

/-- **Composing with a local diffeomorphism on the left.** If `g` is a `C^n` local diffeomorphism
at `f x` and `f` is continuous at `x`, then `g ∘ f` is a `C^n` local diffeomorphism at `x` exactly
when `f` is one at `x`. -/
theorem comp_iff_left {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*}
    [TopologicalSpace G'] {K : ModelWithCorners 𝕜 F' G'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace G' P] {g : N → P} (hg : IsLocalDiffeomorphAt J K n g (f x))
    (hf : ContinuousAt f x) :
    IsLocalDiffeomorphAt I K n (g ∘ f) x ↔ IsLocalDiffeomorphAt I J n f x :=
  ⟨fun h ↦ h.of_comp_left hg hf, fun h ↦ h.comp (hg := hg)⟩

/-- Let `f` be a `C^n` local diffeomorphism at `g y`, with `n ≠ 0`, and let `g` be continuous at
`y`. Then `f ∘ g` is differentiable at `y` exactly when `g` is: near `y`, `g` is the local
inverse of `f` composed with `f ∘ g`. -/
theorem comp_mdifferentiableAt_iff {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
    {K : ModelWithCorners 𝕜 F' G'} {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
    {g : P → M} {y : P} (hf : IsLocalDiffeomorphAt I J n f (g y)) (hn : n ≠ 0)
    (hg : ContinuousAt g y) :
    MDifferentiableAt K J (f ∘ g) y ↔ MDifferentiableAt K I g y :=
  ⟨fun hfg ↦ ((hf.mdifferentiableAt_localInverse hn).comp y hfg).congr_of_eventuallyEq
    (hf.localInverse_eventuallyEq_left.comp_tendsto hg).symm,
    fun h ↦ (hf.mdifferentiableAt hn).comp y h⟩

open Filter Topology in
/-- **Lifting through a local diffeomorphism.** Let `f` be a `C^n` local diffeomorphism at `x`,
with `n ≠ 0`, and let `γ : P → N` tend to `f x` along a filter `l` and be differentiable at the
points of some member of `l`. Then some `c : P → M` tends to `x` along `l` and, at the points of
some member of `l`, is differentiable and has `γ = f ∘ c`: the local inverse of `f` composed
with `γ`. -/
theorem exists_tendsto_eventually_eq_comp (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {G' : Type*} [TopologicalSpace G']
    {K : ModelWithCorners 𝕜 F' G'} {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
    {l : Filter P} {γ : P → N} (hγ : Tendsto γ l (𝓝 (f x)))
    (hγd : ∀ᶠ t in l, MDifferentiableAt K J γ t) :
    ∃ c : P → M, Tendsto c l (𝓝 x) ∧ ∀ᶠ t in l, MDifferentiableAt K I c t ∧ γ t = f (c t) := by
  refine ⟨hf.localInverse ∘ γ, ?_, ?_⟩
  · exact hf.tendsto_localInverse.comp hγ
  · filter_upwards [hγd, hγ.eventually (hf.localInverse_open_source.mem_nhds
      hf.localInverse_mem_source)] with t hdt hst
    exact ⟨((hf.contMDiffOn_localInverse.contMDiffAt
      (hf.localInverse_open_source.mem_nhds hst)).mdifferentiableAt hn).comp t hdt,
      (hf.localInverse_right_inv hst).symm⟩

open Topology in
/-- **Transition maps through local diffeomorphisms.** Let `f : M → N` and `g : M' → N` be `C^n`
local diffeomorphisms at `x` and `y`, with `f x = g y`, and let `φ : M → X` and `ψ : M' → X` be
maps with `φ u = ψ v` whenever `f u = g v`. Then some map `T : M → M'`, `C^n` at `x`, has
`ψ ∘ T = φ` near `x`: the local inverse of `g` at `y` composed with `f`. -/
theorem exists_contMDiffAt_transition (hf : IsLocalDiffeomorphAt I J n f x) {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H M'] {g : M' → N} {y : M'}
    (hg : IsLocalDiffeomorphAt I J n g y) (hxy : f x = g y) {X : Type*} {φ : M → X}
    {ψ : M' → X} (h : ∀ u v, f u = g v → φ u = ψ v) :
    ∃ T : M → M', ContMDiffAt I I n T x ∧ ψ ∘ T =ᶠ[𝓝 x] φ := by
  refine ⟨hg.localInverse ∘ f, ?_, ?_⟩
  · have h₁ := hg.contMDiffAt_localInverse
    rw [← hxy] at h₁
    exact h₁.comp x hf.contMDiffAt
  · have h₂ := hg.localInverse_eventuallyEq_right
    rw [← hxy] at h₂
    filter_upwards [hf.contMDiffAt.continuousAt.eventually h₂] with u hu
    exact (h u _ hu.symm).symm

end IsLocalDiffeomorphAt

section MaximalAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) n M]
  {Φ : M → E} {x : M} {W : Set M}

/-- A `C^n` local diffeomorphism `Φ : M → E` at `x`, for `M` modelled on `E`, is a chart near `x`:
for every neighbourhood `W` of `x`, some chart `e` of the maximal `C^n` atlas of `M` has `x` in
its source, its source inside `W`, and agrees with `Φ` on its source. -/
theorem IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eqOn
    (hΦ : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n Φ x) (hW : W ∈ 𝓝 x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, x ∈ e.source ∧ e.source ⊆ W ∧
      EqOn e Φ e.source := by
  obtain ⟨e', he', hxe', heq⟩ := hΦ.exists_mem_maximalAtlas_eventuallyEq
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(𝕜, E)) (n := n) (Φ x)) (mem_chart_source E (Φ x))
  -- Restrict `e'` to an open neighbourhood of `x` inside `W` on which it agrees with `Φ`.
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.1 (Filter.inter_mem hW heq)
  refine ⟨e'.restr U, restr_mem_maximalAtlas _ he' hUo, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [e'.restr_source' U hUo]
    exact ⟨hxe', hxU⟩
  · rw [e'.restr_source' U hUo]
    exact fun y hy ↦ (hUsub hy.2).1
  · rw [e'.restr_source' U hUo] at hy
    simpa using (hUsub hy.2).2

end MaximalAtlas

namespace IsLocalDiffeomorph

/-- The open image `hf.image` of a local diffeomorphism `f` is the range of `f`. -/
@[simp]
theorem coe_image (hf : IsLocalDiffeomorph I J n f) : (hf.image : Set N) = range f := by
  rw [← TopologicalSpace.Opens.carrier_eq_coe, hf.image_coe]

/-- A point lies in the open image `hf.image` of a local diffeomorphism `f` exactly when it lies
in the range of `f`. -/
@[simp]
theorem mem_image_iff (hf : IsLocalDiffeomorph I J n f) {y : N} : y ∈ hf.image ↔ y ∈ range f := by
  rw [← SetLike.mem_coe, hf.coe_image]

end IsLocalDiffeomorph

namespace SymplecticGeometry

/-- The identity of a manifold is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_id : IsLocalDiffeomorph I I n (id : M → M) := by
  rw [← Diffeomorph.coe_refl I M n]
  exact Diffeomorph.isLocalDiffeomorph _

variable (I J n f) in
/-- The set of points at which a map is a `C^n` local diffeomorphism is open. -/
theorem isOpen_setOfPred_isLocalDiffeomorphAt : IsOpen {x | IsLocalDiffeomorphAt I J n f x} :=
  isOpen_iff_mem_nhds.2 fun _ h ↦ h.eventually

/-- **Local diffeomorphy of an equivariant map is invariant under the group.** If `f` commutes
with actions of a group `G` on `M` and on `N` by `C^n` maps, then `f` is a `C^n` local
diffeomorphism at `g • x` exactly when it is one at `x`: the actions of `g` are diffeomorphisms. -/
theorem isLocalDiffeomorphAt_smul_iff {G : Type*} [Group G] [MulAction G M] [MulAction G N]
    [ContMDiffConstSMul I n G M] [ContMDiffConstSMul J n G N]
    (hf : ∀ (g : G) y, f (g • y) = g • f y) (g : G) :
    IsLocalDiffeomorphAt I J n f (g • x) ↔ IsLocalDiffeomorphAt I J n f x := by
  have hT : f ∘ Diffeomorph.constSmul I n g = Diffeomorph.constSmul J n g ∘ f :=
    funext fun y ↦ by simp only [comp_apply, Diffeomorph.constSmul_apply, hf]
  have h := (Diffeomorph.constSmul I n g).isLocalDiffeomorphAt_comp_diffeomorph_iff (K := J)
    (f := f) (x := x) le_rfl
  rw [hT, (Diffeomorph.constSmul J n g).isLocalDiffeomorphAt_diffeomorph_comp_iff le_rfl] at h
  rwa [Diffeomorph.constSmul_apply, Iff.comm] at h

end SymplecticGeometry

/-- A continuous linear equivalence of normed spaces is a `C^n` local diffeomorphism, for every
`n`. -/
theorem ContinuousLinearEquiv.isLocalDiffeomorph (A : E ≃L[𝕜] E') :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E') n A :=
  fun _ ↦ TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := A.toPartialDiffeomorph) (by simp)
    fun _ _ ↦ by simp

namespace SymplecticGeometry

/-- Negation of a normed space is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_neg : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n (Neg.neg : E → E) :=
  (ContinuousLinearEquiv.neg 𝕜 (M := E)).isLocalDiffeomorph

end SymplecticGeometry

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
  [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The inverse function theorem for manifolds**, bijective form: a map from a manifold modelled
on a finite-dimensional space, `C^n` on an open set `s` with `1 ≤ n`, whose differential at an
interior point `x` of `s` is bijective, is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv [FiniteDimensional 𝕂 E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hIx : I.IsInteriorPoint x)
    (hn : 1 ≤ n) (hbij : Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  have := FiniteDimensional.completeSpace 𝕂 E
  exact isLocalDiffeomorphAt_of_mfderiv_eq hf hs hx hIx hn
    (e := (LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hbij).toContinuousLinearEquiv)
    (by ext; simp)

end TauCeti

/-- A model with corners `I` is a `C^n` local diffeomorphism from its model space to the model
vector space at every point that it sends into the interior of its range. -/
theorem ModelWithCorners.isLocalDiffeomorphAt_coe {x : H} (hx : I x ∈ interior (range I)) :
    IsLocalDiffeomorphAt I 𝓘(𝕜, E) n I x := by
  have h := TauCeti.isLocalDiffeomorphAt_extChartAt (I := I) (n := n) (mem_extChartAt_source x)
    (by simpa [extChartAt_self_eq] using hx)
  simpa [extChartAt_self_eq] using h

/-- A `C^n` partial diffeomorphism is `C^n` at each point of its source. It is the `C^n`
counterpart of Mathlib's `PartialDiffeomorph.mdifferentiableAt`. -/
protected theorem PartialDiffeomorph.contMDiffAt (Φ : PartialDiffeomorph I J M N n) {x : M}
    (hx : x ∈ Φ.source) : ContMDiffAt I J n Φ x :=
  Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)

/-- If `Φ` is a `C^n` partial diffeomorphism from `M` onto an open subset of a normed space `G`,
`m ≤ n`, and `g ∘ Φ.symm` is `C^m` at `Φ x` for a point `x` of the source, then `g` is `C^m`
at `x`. -/
theorem PartialDiffeomorph.contMDiffAt_of_contDiffAt_comp_symm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m : WithTop ℕ∞}
    {g : M → F} (Φ : PartialDiffeomorph I 𝓘(𝕜, G) M G n) (hm : m ≤ n) (hx : x ∈ Φ.source)
    (hg : ContDiffAt 𝕜 m (g ∘ Φ.symm) (Φ x)) :
    ContMDiffAt I 𝓘(𝕜, F) m g x :=
  Φ.left_inv hx ▸ ((Φ.symm.isLocalDiffeomorphAt _ _ _ (Φ.map_source hx)).contMDiffAt_comp_iff
    hm).1 hg.contMDiffAt

/-- If `Φ` is a `C^n` partial diffeomorphism from `M` onto an open subset of a normed space `G`
and `k ≤ n`, a map `g` that is `C^k` on `U` gives a map `g ∘ Φ.symm` that is `C^k` on the points
of the target of `Φ` that `Φ.symm` sends into `U`. -/
theorem PartialDiffeomorph.contDiffOn_comp_symm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : WithTop ℕ∞}
    {g : M → F} {U : Set M} (Φ : PartialDiffeomorph I 𝓘(𝕜, G) M G n) (hk : k ≤ n)
    (hg : ContMDiffOn I 𝓘(𝕜, F) k g U) :
    ContDiffOn 𝕜 k (g ∘ Φ.symm) (Φ.target ∩ Φ.symm ⁻¹' U) :=
  contMDiffOn_iff_contDiffOn.1
    (hg.comp ((Φ.symm.contMDiffOn.mono inter_subset_left).of_le hk) fun _ hz ↦ hz.2)

/-- The inverse of the inverse of a partial diffeomorphism is the partial diffeomorphism itself. -/
@[simp]
theorem PartialDiffeomorph.symm_symm (Φ : PartialDiffeomorph I J M N n) : Φ.symm.symm = Φ :=
  (rfl)

/-- The source of the inverse of a partial diffeomorphism is its target. -/
theorem PartialDiffeomorph.symm_source (Φ : PartialDiffeomorph I J M N n) :
    Φ.symm.source = Φ.target :=
  (rfl)

/-- The target of the inverse of a partial diffeomorphism is its source. -/
theorem PartialDiffeomorph.symm_target (Φ : PartialDiffeomorph I J M N n) :
    Φ.symm.target = Φ.source :=
  (rfl)

/-- The image of a compact subset of the source of a partial diffeomorphism is compact. -/
theorem PartialDiffeomorph.isCompact_image_of_subset_source (Φ : PartialDiffeomorph I J M N n)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ Φ.source) : IsCompact (Φ '' K) := by
  simpa using Φ.toOpenPartialHomeomorph.isCompact_image_of_subset_source hK (by simpa using hKs)

/-- The points of the source of a partial diffeomorphism `Φ` that `Φ` sends into an open set `s`
form an open set. -/
theorem PartialDiffeomorph.isOpen_inter_preimage (Φ : PartialDiffeomorph I J M N n) {s : Set N}
    (hs : IsOpen s) : IsOpen (Φ.source ∩ Φ ⁻¹' s) :=
  Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hs

/-- The points of the target of a partial diffeomorphism `Φ` that `Φ.symm` sends into an open set
`s` form an open set. -/
theorem PartialDiffeomorph.isOpen_inter_preimage_symm (Φ : PartialDiffeomorph I J M N n)
    {s : Set M} (hs : IsOpen s) : IsOpen (Φ.target ∩ Φ.symm ⁻¹' s) :=
  Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hs

section DiffeomorphTrans

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {K : ModelWithCorners 𝕜 F G} {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-- A diffeomorphism `φ`, read as a partial diffeomorphism and followed by a partial
diffeomorphism `Ψ`, has as source the preimage under `φ` of the source of `Ψ`.
Not a simp lemma: simp proves it, by Tau Ceti's `Diffeomorph.toPartialDiffeomorph_toPartialEquiv`.
-/
theorem Diffeomorph.toPartialDiffeomorph_trans_source (φ : M ≃ₘ^n⟮I, J⟯ N)
    (Ψ : PartialDiffeomorph J K N P n) :
    (φ.toPartialDiffeomorph.trans Ψ).source = φ ⁻¹' Ψ.source := by
  simp

/-- A diffeomorphism `φ`, read as a partial diffeomorphism and followed by a partial
diffeomorphism `Ψ`, is the composite `Ψ ∘ φ` as a map.
Not a simp lemma: simp proves it, by Tau Ceti's `Diffeomorph.toPartialDiffeomorph_toPartialEquiv`.
-/
theorem Diffeomorph.coe_toPartialDiffeomorph_trans (φ : M ≃ₘ^n⟮I, J⟯ N)
    (Ψ : PartialDiffeomorph J K N P n) :
    ⇑(φ.toPartialDiffeomorph.trans Ψ) = Ψ ∘ φ := by
  rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]

/-- A partial diffeomorphism `Φ`, followed by a diffeomorphism `ψ` read as a partial
diffeomorphism, has the same source as `Φ`.
Not a simp lemma: simp proves it, by Tau Ceti's `Diffeomorph.toPartialDiffeomorph_toPartialEquiv`.
-/
theorem Diffeomorph.trans_toPartialDiffeomorph_source (Φ : PartialDiffeomorph I J M N n)
    (ψ : N ≃ₘ^n⟮J, K⟯ P) : (Φ.trans ψ.toPartialDiffeomorph).source = Φ.source := by
  simp

/-- A partial diffeomorphism `Φ`, followed by a diffeomorphism `ψ` read as a partial
diffeomorphism, is the composite `ψ ∘ Φ` as a map.
Not a simp lemma: simp proves it, by Tau Ceti's `Diffeomorph.toPartialDiffeomorph_toPartialEquiv`.
-/
theorem Diffeomorph.coe_trans_toPartialDiffeomorph (Φ : PartialDiffeomorph I J M N n)
    (ψ : N ≃ₘ^n⟮J, K⟯ P) : ⇑(Φ.trans ψ.toPartialDiffeomorph) = ψ ∘ Φ := by
  rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]

end DiffeomorphTrans

end
