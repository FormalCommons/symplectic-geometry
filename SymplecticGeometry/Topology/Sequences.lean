/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sequences
import Mathlib.Topology.Constructions
import TauCeti.Order.Filter.AtTopBot

/-!
# Subsequences sorted by the limits of finitely many sequences

For finitely many sequences `y k` in a compact space with countable neighbourhood bases, and a
property `C k φ` of each index `k` and each subsequence `φ` that persists along further
subsequences, it is enough to find, along any subsequence `ψ` and at any point `q`, one further
subsequence along which `C` holds for the indices whose sequences tend to `q` along `ψ`: then one
subsequence serves for every index.

## Main results

* `extraction_forall_of_forall_tendsto`: the statement above.

The proof takes a subsequence along which every `y k` converges
(`IsCompact.tendsto_subseq`), then one further subsequence for the finitely many limits
(`TauCeti.extraction_forall_mem_finset`).
-/

public section

open Filter Topology

/-- **One subsequence for finitely many sequences, sorted by their limits.** Let `y k`, for `k`
in a finite type, be sequences in a compact space with countable neighbourhood bases, and `C k φ`
a property of each `k` and each `φ : ℕ → ℕ` that passes from `φ` to `φ ∘ χ` for every strictly
increasing `χ`. If, for every strictly increasing `ψ` and every point `q`, there is a strictly
increasing `ψ'` such that `C k (ψ ∘ ψ')` holds for every `k` with `y k ∘ ψ` tending to `q`, then
there is one strictly increasing `φ` with `C k φ` for every `k`. -/
theorem extraction_forall_of_forall_tendsto {X κ : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [Finite κ] {y : κ → ℕ → X} {C : κ → (ℕ → ℕ) → Prop}
    (hC : ∀ k φ χ, StrictMono χ → C k φ → C k (φ ∘ χ))
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ q : X, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      ∀ k, Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 q) → C k (ψ ∘ ψ')) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, C k φ := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨ℓ, -, ψ₀, hψ₀, hℓ⟩ := (isCompact_univ (X := κ → X)).tendsto_subseq
    (x := fun n k ↦ y k n) fun _ ↦ Set.mem_univ _
  replace hℓ (k : κ) : Tendsto (fun n ↦ y k (ψ₀ n)) atTop (𝓝 (ℓ k)) := tendsto_pi_nhds.1 hℓ k
  obtain ⟨ψ, hψ, H⟩ := TauCeti.extraction_forall_mem_finset (s := Finset.univ.image ℓ)
    (P := fun q φ ↦ ∀ k, ℓ k = q → C k (ψ₀ ∘ φ))
    (fun q _ ψ hψ ↦ by
      obtain ⟨ψ', hψ', H⟩ := h (ψ₀ ∘ ψ) (hψ₀.comp hψ) q
      exact ⟨ψ', hψ', fun k hk ↦ H k (hk ▸ (hℓ k).comp hψ.tendsto_atTop)⟩)
    fun q _ ψ ψ' hψ' H k hk ↦ hC k _ ψ' hψ' (H k hk)
  exact ⟨ψ₀ ∘ ψ, hψ₀.comp hψ, fun k ↦ H (ℓ k) (Finset.mem_image_of_mem _ (Finset.mem_univ k)) k rfl⟩

end
