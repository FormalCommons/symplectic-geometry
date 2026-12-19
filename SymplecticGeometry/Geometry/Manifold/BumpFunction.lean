/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Smooth bump functions with shrinking supports, and cutoffs away from a finite set

At every point `c` of a finite-dimensional Hausdorff manifold there is a sequence of smooth bump
functions centred at `c` whose topological supports form an antitone basis of the neighbourhoods
of `c` (`SmoothBumpFunction.exists_seq_hasAntitoneBasis_tsupport`), obtained from Mathlib's
`SmoothBumpFunction.nhds_basis_tsupport`. Hence every point other than `c` lies outside them from
some index on (`SmoothBumpFunction.exists_seq_eventually_notMem_tsupport`).

For a finite set `Z`, the products over `z ∈ Z` of `1 - f z k`, with `f z` such a sequence at `z`,
are functions `χ k` with values in `[0, 1]` that vanish on a neighbourhood of `Z` and, at every
point off `Z`, equal `1` for all large `k`
(`Set.Finite.exists_seq_contMDiff_eventually_zero_eventually_one`). On a `C^n` manifold, `n ≤ ∞`,
they are `C^n`, by Tau Ceti's `SmoothBumpFunction.contMDiff_of_isManifold`.
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

namespace SmoothBumpFunction

variable (I) in
/-- At a point `c` of a finite-dimensional Hausdorff manifold there are smooth bump functions
`f n` centred at `c` whose topological supports form an antitone basis of the neighbourhoods
of `c`. This is the sequence form of `SmoothBumpFunction.nhds_basis_tsupport`. -/
theorem exists_seq_hasAntitoneBasis_tsupport (c : M) :
    ∃ f : ℕ → SmoothBumpFunction I c, (𝓝 c).HasAntitoneBasis fun n ↦ tsupport (f n) := by
  have : (𝓝 c).IsCountablyGenerated :=
    map_extChartAt_symm_nhdsWithin_range (I := I) c ▸ inferInstance
  obtain ⟨f, -, hf⟩ := (nhds_basis_tsupport (I := I) c).exists_antitone_subbasis
  exact ⟨f, hf⟩

variable (I) in
/-- At a point `c` of a finite-dimensional Hausdorff manifold there are smooth bump functions
`f n` centred at `c` whose topological supports shrink to `{c}`: every point `x ≠ c` lies outside
`tsupport (f n)` for all large `n`. -/
theorem exists_seq_eventually_notMem_tsupport (c : M) :
    ∃ f : ℕ → SmoothBumpFunction I c, ∀ x ≠ c, ∀ᶠ n in atTop, x ∉ tsupport (f n) := by
  obtain ⟨f, hf⟩ := exists_seq_hasAntitoneBasis_tsupport I c
  exact ⟨f, fun x hx ↦ (hf.eventually_subset (isOpen_compl_singleton.mem_nhds hx.symm)).mono
    fun _ h hxn ↦ h hxn rfl⟩

end SmoothBumpFunction

/-- Smooth cutoffs away from a finite set: for a finite set `Z` of a finite-dimensional Hausdorff
`C^n` manifold, `n ≤ ∞`, there are `C^n` functions `χ k` with values in `[0, 1]`, each vanishing on
a neighbourhood of `Z`, such that at every point off `Z` the values `χ k x` equal `1` for all large
`k`. -/
theorem Set.Finite.exists_seq_contMDiff_eventually_zero_eventually_one {n : ℕ∞ω}
    [ENat.LEInfty n] [IsManifold I n M] {Z : Set M} (hZ : Z.Finite) :
    ∃ χ : ℕ → M → ℝ, (∀ k, CMDiff n (χ k)) ∧ (∀ k x, χ k x ∈ Icc 0 1) ∧
      (∀ k, ∀ᶠ x in 𝓝ˢ Z, χ k x = 0) ∧ ∀ x ∉ Z, ∀ᶠ k in atTop, χ k x = 1 := by
  choose f hf using SmoothBumpFunction.exists_seq_eventually_notMem_tsupport (M := M) I
  refine ⟨fun k x ↦ ∏ z ∈ hZ.toFinset, (1 - f z k x), fun k ↦ ?_, fun k x ↦ ?_, fun k ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact contMDiff_finsetProd fun z _ ↦ contMDiff_const.sub (f z k).contMDiff_of_isManifold
  · exact ⟨Finset.prod_nonneg fun z _ ↦ sub_nonneg.2 (f z k).le_one,
      Finset.prod_le_one₀ (fun z _ ↦ sub_nonneg.2 (f z k).le_one)
        fun z _ ↦ sub_le_self _ (f z k).nonneg⟩
  · refine eventually_nhdsSet_iff_forall.2 fun z hz ↦ ?_
    filter_upwards [(f z k).eventuallyEq_one] with y hy
    exact Finset.prod_eq_zero (hZ.mem_toFinset.2 hz) (by simp [hy])
  · filter_upwards [(Finset.eventually_all hZ.toFinset).2 fun z hz ↦
      hf z x fun h ↦ hx (h ▸ hZ.mem_toFinset.1 hz)] with k hk
    exact Finset.prod_eq_one fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport (hk z hz)]

end
