/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# A tube lemma for graphs in polynormable spaces

Let `f : X → E` be a continuous map into a polynormable space and `O ⊆ X × E` an open set that
contains the graph of `f` over a compact set `s`. One continuous seminorm `q` on `E` then controls
`O` uniformly over `s`: `(x, f x + v) ∈ O` for `x ∈ s` and `q v < 1`
(`IsCompact.exists_continuous_seminorm_forall_add_mem`). It is the tube lemma
`generalized_tube_lemma`, applied to the preimage of `O` under `(x, v) ↦ (x, f x + v)`, with
the basis of seminorm balls at `0` of Mathlib's `PolynormableSpace.hasBasis_zero_ball`. Over `ℝ`
the set `{v | q v < 1}` is convex, which is how the lemma serves to glue local approximations
with a partition of unity.
-/

public section

open Set Topology

variable {𝕜 E X : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E] [TopologicalSpace X]

variable (𝕜) in
/-- **A tube lemma for graphs.** If an open set `O ⊆ X × E` contains the graph of a continuous
map `f : X → E` into a polynormable space over a compact set `s`, then some continuous seminorm
`q` on `E` has `(x, f x + v) ∈ O` for every `x ∈ s` and every `v` with `q v < 1`. -/
theorem IsCompact.exists_continuous_seminorm_forall_add_mem {s : Set X} (hs : IsCompact s)
    {f : X → E} (hf : Continuous f) {O : Set (X × E)} (hO : IsOpen O)
    (hfO : ∀ x ∈ s, (x, f x) ∈ O) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ x ∈ s, ∀ v, q v < 1 → (x, f x + v) ∈ O := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have hΦ : Continuous fun z : X × E ↦ (z.1, f z.1 + z.2) :=
    continuous_fst.prodMk ((hf.comp continuous_fst).add continuous_snd)
  obtain ⟨u, w, -, hwo, hsu, hw0, huw⟩ := generalized_tube_lemma hs
    (isCompact_singleton (x := (0 : E))) (hO.preimage hΦ) (by
      rintro ⟨x, v⟩ ⟨hx, rfl⟩
      simpa using hfO x hx)
  obtain ⟨q, hq, hqw⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1
    (hwo.mem_nhds (hw0 rfl))
  exact ⟨q, hq, fun x hx v hv ↦ huw (mk_mem_prod (hsu hx) (hqw (by simpa using hv)))⟩

end
