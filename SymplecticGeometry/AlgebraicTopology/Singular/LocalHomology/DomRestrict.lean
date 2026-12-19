/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# The local degree of a map that is continuous on an open set

Let `M` and `N` be topological manifolds of the same dimension `n`, oriented by `o` and `o'`
(`TauCeti.HomologicalOrientation`), and let `g : M → N` be a function that is continuous on an
open set `U ⊆ M`, but perhaps nowhere else. Its restriction `U.domRestrict g` is then a continuous
map on `U`, and has a local degree at `y ∈ N` for the orientation `o` restricted to `U`.

This file shows that this local degree does not change when `U` is shrunk to an open subset `V`
which contains every solution of `g x = y` in `U`
(`TauCeti.HomologicalOrientation.localDegree_domRestrict_eq_of_le`). For a map continuous on all of
`M`, this is Tau Ceti's `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_le`, and the
proof follows that one: `V` is read inside `U` through the inclusion, an open embedding whose
image contains the solutions, and `TauCeti.HomologicalOrientation.localDegree_comap_comp` applies.

## Main results

* `TauCeti.HomologicalOrientation.localDegree_domRestrict_eq_of_le`: excision within `U` for a map
  continuous on `U`.

## References

* [A. Dold, *Lectures on Algebraic Topology*][Dold1972], Chapter VIII, §4.
-/

public section

noncomputable section

open Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n)
  {N F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (o' : HomologicalOrientation N F n) (hE : finrank ℝ E = n)

/-- **Excision within `U` for a map continuous on `U`.** Let `g : M → N` be continuous on the open
set `U`. Shrinking `U` to an open subset `V` which contains every solution of `g x = y` in `U` does
not change the local degree at `y` of the restriction of `g`. -/
theorem localDegree_domRestrict_eq_of_le (hF : finrank ℝ F = n) {U V : Opens M} (hVU : V ≤ U)
    {g : M → N} {y : N} (hg : ContinuousOn g U) (h : g ⁻¹' {y} ∩ U ⊆ V) :
    (o.comap V.isOpenEmbedding').localDegree o' hE
        ⟨(V : Set M).domRestrict g, (hg.mono hVU).domRestrict⟩ y =
      (o.comap U.isOpenEmbedding').localDegree o' hE ⟨(U : Set M).domRestrict g, hg.domRestrict⟩
        y := by
  -- Read `V` inside `U` through the inclusion, an open embedding.
  let ι : C(V, U) := ContinuousMap.inclusion hVU
  have hι : IsOpenEmbedding ι := Opens.isOpenEmbedding_of_le hVU
  -- A solution `z` of the equation restricted to `U` is a solution of `g x = y` in `U`.
  have hy : (⟨(U : Set M).domRestrict g, hg.domRestrict⟩ : C(U, N)) ⁻¹' {y} ⊆ range ι :=
    fun z hz ↦ ⟨⟨z, h ⟨hz, z.property⟩⟩, rfl⟩
  have key := (o.comap U.isOpenEmbedding').localDegree_comap_comp o' hE hF hι _ hy
  -- The restriction to `U` read through `ι` is the restriction to `V`, by definition of
  -- `Set.domRestrict` and `ContinuousMap.comp`, which `rwa` checks by unfolding.
  rwa [comap_comap_of_comp_eq _ _ hι V.isOpenEmbedding' rfl] at key

end HomologicalOrientation

end TauCeti

end
