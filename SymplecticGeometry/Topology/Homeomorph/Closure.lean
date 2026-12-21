/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Homeomorph.Closure

/-!
# Continuous injections on a compact set onto a closure

Let `K` be a compact set with `D ⊆ K ⊆ closure D`, and let `F` be continuous on `K` with values
in a Hausdorff space. Then `F` maps `K` onto the closure of `F '' D`
(`ContinuousOn.image_eq_closure_image`), and if `F` is moreover injective on `K`, it is a
homeomorphism from `K` onto that closure (`ContinuousOn.exists_homeomorph_closure_image_of_injOn`).

The second result is the form, for a map that is continuous and injective only on a set, of Tau
Ceti's `Continuous.exists_homeomorph_closure_of_injective`, from which it is derived. The first one
generalizes Mathlib's `image_closure_of_isCompact`, which is the case `K = closure D`, and its proof
follows that of `image_closure_of_isCompact`.

## Main results

* `ContinuousOn.image_eq_closure_image`: `F '' K = closure (F '' D)`.
* `ContinuousOn.exists_homeomorph_closure_image_of_injOn`: a homeomorphism `K ≃ₜ closure (F '' D)`
  that agrees with `F`.
-/

public section

open Set

namespace ContinuousOn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {F : X → Y}
  {K D : Set X}

/-- A map continuous on a compact set `K` with `D ⊆ K ⊆ closure D`, with values in a Hausdorff
space, maps `K` onto the closure of `F '' D`. -/
theorem image_eq_closure_image (hFc : ContinuousOn F K) (hK : IsCompact K) (hDK : D ⊆ K)
    (hKD : K ⊆ closure D) : F '' K = closure (F '' D) := by
  refine Subset.antisymm ?_ <|
    closure_minimal (image_mono hDK) (hK.image_of_continuousOn hFc).isClosed
  rintro _ ⟨q, hq, rfl⟩
  exact ((hFc q hq).mono hDK).mem_closure_image (hKD hq)

/-- A map continuous and injective on a compact set `K` with `D ⊆ K ⊆ closure D`, with values in
a Hausdorff space, is a homeomorphism from `K` onto the closure of `F '' D`. -/
theorem exists_homeomorph_closure_image_of_injOn (hFc : ContinuousOn F K) (hFi : InjOn F K)
    (hK : IsCompact K) (hDK : D ⊆ K) (hKD : K ⊆ closure D) :
    ∃ e : K ≃ₜ closure (F '' D), ∀ q, (e q : Y) = F q := by
  have := isCompact_iff_compactSpace.1 hK
  refine Continuous.exists_homeomorph_closure_of_injective hFc.domRestrict hFi.injective
    (fun q ↦ hFc.image_eq_closure_image hK hDK hKD ▸ mem_image_of_mem F q.property) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, hDK hq⟩, rfl⟩

end ContinuousOn

end
