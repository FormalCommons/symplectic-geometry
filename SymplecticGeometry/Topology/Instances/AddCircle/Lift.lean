/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Lifting converging families from `AddCircle` to the line

A family of points of `AddCircle p` that converges to the class of a point `t₀` of `𝕜` has lifts to
`𝕜` that converge to `t₀`, for `𝕜` an Archimedean ordered field with the order topology. They are
its images under `AddCircle.equivIco p (t₀ - p / 2)`, which is continuous off its cut point
(`AddCircle.continuousAt_equivIco`), and the cut point lies half a period away from `t₀`.

## Main results

* `AddCircle.exists_coe_eq_tendsto_of_tendsto`: such lifts exist, along any filter.
* `AddCircle.exists_eq_add_coe_tendsto_of_tendsto`: the same in a product `G × AddCircle p`, for
  points `q i` whose first coordinates converge after a shift by `c i`: there are `Y i ∈ G × 𝕜`
  with `q i = (c i + (Y i).1, (Y i).2)` that converge.
* `AddCircle.eventuallyEq_of_coe_eq_of_tendsto`: two such lifts eventually agree.
-/

public section

open Filter Set Topology

namespace AddCircle

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Archimedean 𝕜]
  [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p : 𝕜} [Fact (0 < p)]

/-- **Lifting a converging family from the circle.** If `t` tends to the class of `t₀` in
`AddCircle p` along a filter `l`, then `t` has lifts `t'` to `𝕜`, with `t' i` a representative of
`t i` for every `i`, that tend to `t₀` along `l`. -/
theorem exists_coe_eq_tendsto_of_tendsto {α : Type*} {l : Filter α} {t : α → AddCircle p}
    {t₀ : 𝕜} (ht : Tendsto t l (𝓝 (t₀ : AddCircle p))) :
    ∃ t' : α → 𝕜, (∀ i, (t' i : AddCircle p) = t i) ∧ Tendsto t' l (𝓝 t₀) := by
  have hp : 0 < p := Fact.out
  -- Cut the circle half a period away from `t₀`.
  set a : 𝕜 := t₀ - p / 2
  have hmem : t₀ ∈ Ico a (a + p) := ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  have hne : (t₀ : AddCircle p) ≠ (a : AddCircle p) := by
    rw [Ne, coe_eq_coe_iff_of_mem_Ico hmem (by simp [hp])]
    simp only [a]
    intro h
    linarith
  refine ⟨fun i ↦ equivIco p a (t i), fun i ↦ coe_equivIco, ?_⟩
  have h :=
    (continuous_subtypeVal.continuousAt.comp (continuousAt_equivIco p a hne)).tendsto.comp ht
  rwa [Function.comp_apply, equivIco_coe_of_mem hmem] at h

/-- **Lifting converging shifted points from `G × AddCircle p`.** Let `q i ∈ G × AddCircle p` and
`c i ∈ G` be such that `(q i).1 - c i` tends to `s₀` and `(q i).2` tends to the class of `t₀`
along a filter `l`. Then there are `Y i ∈ G × 𝕜` with `q i = (c i + (Y i).1, (Y i).2)` for every
`i`, that tend to `(s₀, t₀)` along `l`. -/
theorem exists_eq_add_coe_tendsto_of_tendsto {α G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {l : Filter α} {q : α → G × AddCircle p} {c : α → G} {s₀ : G} {t₀ : 𝕜}
    (hs : Tendsto (fun i ↦ (q i).1 - c i) l (𝓝 s₀))
    (ht : Tendsto (fun i ↦ (q i).2) l (𝓝 (t₀ : AddCircle p))) :
    ∃ Y : α → G × 𝕜, (∀ i, q i = (c i + (Y i).1, ((Y i).2 : AddCircle p))) ∧
      Tendsto Y l (𝓝 (s₀, t₀)) := by
  obtain ⟨t', ht', htt⟩ := exists_coe_eq_tendsto_of_tendsto ht
  exact ⟨fun i ↦ ((q i).1 - c i, t' i), fun i ↦ Prod.ext (add_sub_cancel _ _).symm (ht' i).symm,
    hs.prodMk_nhds htt⟩

/-- **Lifts that tend to the same point eventually agree.** Two families `t`, `t'` in `𝕜` that
eventually have the same classes in `AddCircle p`, and that tend to the same `t₀` along `l`, are
eventually equal. -/
theorem eventuallyEq_of_coe_eq_of_tendsto {α : Type*} {l : Filter α} {t t' : α → 𝕜} {t₀ : 𝕜}
    (h : ∀ᶠ i in l, (t i : AddCircle p) = t' i) (ht : Tendsto t l (𝓝 t₀))
    (ht' : Tendsto t' l (𝓝 t₀)) : t =ᶠ[l] t' := by
  have hp : 0 < p := Fact.out
  have hI : Ico (t₀ - p / 2) (t₀ - p / 2 + p) ∈ 𝓝 t₀ := Ico_mem_nhds (by linarith) (by linarith)
  filter_upwards [h, ht hI, ht' hI] with i h hi hi'
  exact (coe_eq_coe_iff_of_mem_Ico hi hi').1 h

end AddCircle

end
