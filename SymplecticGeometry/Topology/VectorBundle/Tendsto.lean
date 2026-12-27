/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Limits of fibrewise operations in vector bundles

Let `b : α → B` be a map into the base of a topological vector bundle `E`, and let `s a`, `t a`
be vectors of the fibres `E (b a)`. This file shows that the fibrewise sum, the fibrewise
difference, and the application of fibrewise linear maps pass to limits along any filter on `α`,
as points of the total spaces. These are the filter versions of Tau Ceti's
`ContinuousAt.add_totalSpace` and `ContinuousWithinAt.sub_totalSpace`, and of Mathlib's
`ContinuousWithinAt.clm_bundle_apply`, and their proofs follow those: the limits are read in the
trivializations at the limit point, where the operations become those of the model fibres. For
sums and differences this reading is Tau Ceti's `Bundle.Trivialization.tendsto_mk_nhds_mk_iff`;
for the application of linear maps, the bundle of linear maps is read through Mathlib's
`hom_trivializationAt_apply` and `ContinuousLinearMap.inCoordinates_eq`.

## Main results

* `Filter.Tendsto.add_totalSpace`, `Filter.Tendsto.sub_totalSpace`: limits of fibrewise sums and
  differences.
* `Filter.Tendsto.clm_bundle_apply`: limits of fibrewise linear maps applied to vectors.
* `Bundle.eq_of_tendsto_mk_nhds_mk`: limits of the same points of the total space over the same
  base point are equal, without a Hausdorff base.
* `Bundle.tendsto_prod_mk_apply_of_forall_tendsto`: fibrewise linear maps from a
  finite-dimensional space that converge on each vector converge jointly in the vector. Read in
  the trivialization at the limit point, convergence on each vector is convergence in operator
  norm (Tau Ceti's `ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional`).
-/

public section

open Bundle Filter
open scoped Topology

namespace Filter.Tendsto

section Add

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {α : Type*} {l : Filter α} {b : α → B} {s t : ∀ a, E (b a)} {b₀ : B} {s₀ t₀ : E b₀}

variable (𝕜) in
include 𝕜 in
/-- **The fibrewise sum passes to limits.** If `(b a, s a)` and `(b a, t a)` tend to `(b₀, s₀)`
and `(b₀, t₀)` in the total space of a vector bundle along a filter, then `(b a, s a + t a)`
tends to `(b₀, s₀ + t₀)`. -/
theorem add_totalSpace
    (hs : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a)) l (𝓝 (TotalSpace.mk' F b₀ s₀)))
    (ht : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (t a)) l (𝓝 (TotalSpace.mk' F b₀ t₀))) :
    Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a + t a)) l
      (𝓝 (TotalSpace.mk' F b₀ (s₀ + t₀))) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b₀
  rw [(trivializationAt F E b₀).tendsto_mk_nhds_mk_iff 𝕜 hb] at hs ht ⊢
  exact ⟨hs.1, by simpa only [map_add] using hs.2.add ht.2⟩

end Add

section Sub

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {α : Type*} {l : Filter α} {b : α → B} {s t : ∀ a, E (b a)} {b₀ : B} {s₀ t₀ : E b₀}

variable (𝕜) in
include 𝕜 in
/-- **The fibrewise difference passes to limits.** If `(b a, s a)` and `(b a, t a)` tend to
`(b₀, s₀)` and `(b₀, t₀)` in the total space of a vector bundle along a filter, then
`(b a, s a - t a)` tends to `(b₀, s₀ - t₀)`. -/
theorem sub_totalSpace
    (hs : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a)) l (𝓝 (TotalSpace.mk' F b₀ s₀)))
    (ht : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (t a)) l (𝓝 (TotalSpace.mk' F b₀ t₀))) :
    Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a - t a)) l
      (𝓝 (TotalSpace.mk' F b₀ (s₀ - t₀))) := by
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b₀
  rw [(trivializationAt F E b₀).tendsto_mk_nhds_mk_iff 𝕜 hb] at hs ht ⊢
  exact ⟨hs.1, by simpa only [map_sub] using hs.2.sub ht.2⟩

end Sub

section Apply

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {α : Type*} {l : Filter α} {b : α → B} {v : ∀ a, E₁ (b a)} {ϕ : ∀ a, E₁ (b a) →L[𝕜] E₂ (b a)}
  {b₀ : B} {v₀ : E₁ b₀} {ϕ₀ : E₁ b₀ →L[𝕜] E₂ b₀}

/-- **Fibrewise linear maps applied to vectors pass to limits.** If `(b a, ϕ a)` tends to
`(b₀, ϕ₀)` in the total space of the bundle of continuous linear maps `E₁ x →L E₂ x`, and
`(b a, v a)` tends to `(b₀, v₀)` in that of `E₁`, along a filter, then `(b a, ϕ a (v a))` tends
to `(b₀, ϕ₀ v₀)` in that of `E₂`. -/
theorem clm_bundle_apply
    (hϕ : Tendsto (fun a ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun x ↦ E₁ x →L[𝕜] E₂ x) (b a) (ϕ a)) l
      (𝓝 (TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) b₀ ϕ₀)))
    (hv : Tendsto (fun a ↦ TotalSpace.mk' F₁ (b a) (v a)) l (𝓝 (TotalSpace.mk' F₁ b₀ v₀))) :
    Tendsto (fun a ↦ TotalSpace.mk' F₂ (b a) (ϕ a (v a))) l
      (𝓝 (TotalSpace.mk' F₂ b₀ (ϕ₀ v₀))) := by
  set e₁ := trivializationAt F₁ E₁ b₀
  set e₂ := trivializationAt F₂ E₂ b₀
  set eH := trivializationAt (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x) b₀
  have h₁ : b₀ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  have h₂ : b₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  have hH : b₀ ∈ eH.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  rw [eH.tendsto_nhds_iff (eH.mem_source.2 hH)] at hϕ
  rw [e₁.tendsto_nhds_iff (e₁.mem_source.2 h₁)] at hv
  rw [e₂.tendsto_nhds_iff (e₂.mem_source.2 h₂)]
  refine ⟨hv.1, ?_⟩
  -- In the trivializations at `b₀`, the application is that of the maps read in coordinates.
  have hcoord : ∀ {x} (_ : x ∈ e₁.baseSet) (_ : x ∈ e₂.baseSet) (w : E₁ x →L[𝕜] E₂ x)
      (y : E₁ x), (e₂ ⟨x, w y⟩).2 = (eH ⟨x, w⟩).2 ((e₁ ⟨x, y⟩).2) := by
    intro x hx1 hx2 w y
    simp [eH, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hx1 hx2, e₁, e₂,
      Trivialization.symm_apply_apply_mk _ hx1]
  have hev : ∀ᶠ a in l, b a ∈ e₁.baseSet ∧ b a ∈ e₂.baseSet :=
    hv.1 ((e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds ⟨h₁, h₂⟩)
  simp only [TotalSpace.mk'] at hϕ hv ⊢
  rw [hcoord h₁ h₂]
  refine (((continuous_fst.clm_apply continuous_snd).tendsto _).comp
    (hϕ.2.prodMk_nhds hv.2)).congr' ?_
  filter_upwards [hev] with a ha using (hcoord ha.1 ha.2 _ _).symm

end Apply

end Filter.Tendsto

namespace Bundle

variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 G] {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {α : Type*} {l : Filter α} {b : α → B} {A : ∀ a, G →L[𝕜] E (b a)}
  {b₀ : B} {A₀ : G →L[𝕜] E b₀}

/-- **Limits in a fibre are unique.** If points `(b a, s a)` of the total space of a fibre bundle
tend along a nontrivial filter both to `(b₀, y₁)` and to `(b₀, y₂)`, over the same base point,
then `y₁ = y₂`. The total space need not be Hausdorff, since the base need not be. -/
theorem eq_of_tendsto_mk_nhds_mk {s : ∀ a, E (b a)} {y₁ y₂ : E b₀} [l.NeBot]
    (h₁ : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a)) l (𝓝 (TotalSpace.mk' F b₀ y₁)))
    (h₂ : Tendsto (fun a ↦ TotalSpace.mk' F (b a) (s a)) l (𝓝 (TotalSpace.mk' F b₀ y₂))) :
    y₁ = y₂ := by
  set e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  -- Read in `e`, the two limits have the same fibre coordinate.
  have key := tendsto_nhds_unique
    ((continuous_snd.tendsto _).comp ((e.continuousAt (e.mem_source.2 hb₀)).tendsto.comp h₁))
    ((continuous_snd.tendsto _).comp ((e.continuousAt (e.mem_source.2 hb₀)).tendsto.comp h₂))
  rw [e.coe_coe] at key
  rw [← e.symm_apply_apply_mk hb₀ y₁, ← e.symm_apply_apply_mk hb₀ y₂]
  exact congrArg (e.symm b₀) key

/-- **Convergence of fibrewise linear maps on each vector is joint convergence.** Let
`A a : G →L E (b a)` be linear maps from a finite-dimensional space into the fibres of a vector
bundle along `b : α → B`, and `A₀ : G →L E b₀`. If along a filter `l` each `(b a, A a v)` tends
to `(b₀, A₀ v)` in the total space, then `(b a, A a v)` tends to `(b₀, A₀ v₀)` as `v → v₀` and
`a` goes along `l` together. -/
theorem tendsto_prod_mk_apply_of_forall_tendsto
    (hA : ∀ v, Tendsto (fun a ↦ TotalSpace.mk' F (b a) (A a v)) l
      (𝓝 (TotalSpace.mk' F b₀ (A₀ v)))) (v₀ : G) :
    Tendsto (fun p : G × α ↦ TotalSpace.mk' F (b p.2) (A p.2 p.1)) (𝓝 v₀ ×ˢ l)
      (𝓝 (TotalSpace.mk' F b₀ (A₀ v₀))) := by
  set e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  -- Read in `e`, the maps converge on each vector, hence in operator norm.
  have hL : Tendsto (fun a ↦ e.continuousLinearMapAt 𝕜 (b a) ∘L A a) l
      (𝓝 (e.continuousLinearMapAt 𝕜 b₀ ∘L A₀)) :=
    ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦ by
      simpa using ((e.tendsto_mk_nhds_mk_iff 𝕜 hb₀).1 (hA v)).2
  rw [e.tendsto_mk_nhds_mk_iff 𝕜 hb₀]
  refine ⟨((e.tendsto_mk_nhds_mk_iff 𝕜 hb₀).1 (hA 0)).1.comp tendsto_snd, ?_⟩
  simpa [Function.comp_def] using (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    ((hL.comp tendsto_snd).prodMk_nhds tendsto_fst)

end Bundle

end
