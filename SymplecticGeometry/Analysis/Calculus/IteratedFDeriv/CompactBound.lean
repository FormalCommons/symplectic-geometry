/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform bounds on iterated derivatives over a compact set

A finite family of functions that are `C^n` on an open set `U` has, on every compact subset `K`
of `U`, iterated derivatives of each order `l ≤ m ≤ n` bounded by one constant, uniform in the
member of the family, the order and the point of `K`
(`IsCompact.exists_norm_iteratedFDeriv_le_of_contDiffOn`). Each iterated derivative is
continuous on `U`, hence bounded on `K`, and there are finitely many of them.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If finitely many functions `f i` are `C^n` on an open set `U` and `K ⊆ U` is compact, then
for `m ≤ n` one constant bounds the norms of the iterated derivatives of order at most `m` of all
the `f i` at all points of `K`. -/
theorem IsCompact.exists_norm_iteratedFDeriv_le_of_contDiffOn {ι : Type*} [Finite ι]
    {f : ι → E → F} {U K : Set E} {n : WithTop ℕ∞} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ∀ i, ContDiffOn 𝕜 n (f i) U) {m : ℕ} (hm : m ≤ n) :
    ∃ C, ∀ i, ∀ l ≤ m, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 l (f i) y‖ ≤ C := by
  have hbound (i : ι) (l : Fin (m + 1)) :
      ∃ C, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 l (f i) y‖ ≤ C := by
    have hl : (l : ℕ) ≤ n := le_trans (by exact_mod_cast Nat.lt_succ_iff.1 l.isLt) hm
    refine hK.exists_bound_of_continuousOn (((hf i).continuousOn_iteratedFDerivWithin hl
      hU.uniqueDiffOn).congr (fun y hy ↦ ?_) |>.mono hKU)
    exact (iteratedFDerivWithin_of_isOpen _ hU hy).symm
  choose C hC using hbound
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : ι × Fin (m + 1) ↦ C q.1 q.2).bddAbove
  exact ⟨B, fun i l hl y hy ↦
    (hC i ⟨l, Nat.lt_succ_of_le hl⟩ y hy).trans (hB ⟨(i, ⟨l, Nat.lt_succ_of_le hl⟩), rfl⟩)⟩

end
