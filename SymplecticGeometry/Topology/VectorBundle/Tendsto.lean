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
be vectors of the fibres `E (b a)`. This file shows that the fibrewise sum passes to limits along
any filter on `α`, as points of the total space, for fibres that are only additive monoids. This
is the filter version of Tau Ceti's `ContinuousAt.add_totalSpace`, and its proof follows that one:
the limits are read in the trivialization at the limit point (Tau Ceti's
`Bundle.Trivialization.tendsto_mk_nhds_mk_iff`), where the sum becomes that of the model fibre.
For fibres that are additive groups, Tau Ceti states the same for sums, differences and the
application of fibrewise linear maps (`Bundle.tendsto_mk_add`, `Bundle.tendsto_mk_sub`,
`Bundle.tendsto_mk_clm_apply`).

## Main results

* `Filter.Tendsto.add_totalSpace`: limits of fibrewise sums.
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

end Filter.Tendsto

namespace Bundle

variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 G] {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {α : Type*} {l : Filter α} {b : α → B} {A : ∀ a, G →L[𝕜] E (b a)}
  {b₀ : B} {A₀ : G →L[𝕜] E b₀}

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
