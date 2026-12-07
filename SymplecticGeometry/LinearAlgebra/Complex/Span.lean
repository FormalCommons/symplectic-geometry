/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Module.Submodule.Range
import SymplecticGeometry.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The complex span of a real subspace

For a real subspace `T` of a complex module, the complex span of `T`, as a real subspace, is
`T ⊔ i • T`. A real-linear automorphism `L` that carries multiplication by `i` to a real-linear
map `j` then carries a complement of `L T ⊔ j (L T)` invariant under `j` back to a complex
complement of the complex span of `T`.

## Main results

* `Submodule.restrictScalars_span_complex`: `(span ℂ T).restrictScalars ℝ = T ⊔ i • T`, with
  `i • T` the image of `T` under multiplication by `Complex.I`.
* `Submodule.exists_isCompl_span_complex_of_isCompl`: the complex complement obtained through a
  real-linear automorphism `L` with `j ∘ L = L ∘ (i •)`.
-/

public section

open scoped Pointwise

namespace Submodule

/-- The complex span of a real subspace `T` of a complex module is, as a real subspace, the sum
of `T` and its image under multiplication by `i`. -/
theorem restrictScalars_span_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (T : Submodule ℝ V) :
    (span ℂ (T : Set V)).restrictScalars ℝ =
      T ⊔ T.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) := by
  set S := T ⊔ T.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)
  have hmem (v : V) : v ∈ S ↔ ∃ t ∈ T, ∃ t' ∈ T, t + Complex.I • t' = v := by
    simp only [S, mem_sup, mem_map, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨t, ht, _, ⟨t', ht', rfl⟩, rfl⟩
      exact ⟨t, ht, t', ht', rfl⟩
    · rintro ⟨t, ht, t', ht', rfl⟩
      exact ⟨t, ht, _, ⟨t', ht', rfl⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := S.exists_restrictScalars_eq_iff_I_smul_mem.2 fun v hv ↦ by
    obtain ⟨t, ht, t', ht', rfl⟩ := (hmem v).1 hv
    refine (hmem _).2 ⟨-t', T.neg_mem ht', t, ht, ?_⟩
    rw [smul_add, Complex.I_smul_I_smul, add_comm]
  refine le_antisymm ?_ (sup_le (fun t ht ↦ subset_span ht) ?_)
  · rw [← hQ]
    exact restrictScalars_mono ℝ (span_le.2 fun t ht ↦ by
      rw [SetLike.mem_coe, ← restrictScalars_mem ℝ, hQ]
      exact mem_sup_left ht)
  · rintro _ ⟨t, ht, rfl⟩
    exact smul_mem _ _ (subset_span ht)

/-- **A complex complement transported by a real-linear automorphism.** Let `L` be a real-linear
automorphism of a complex module `E` with `j ∘ L = L ∘ (i •)` for a real-linear `j`, let `T` be
a real subspace, and let `C` be a real subspace, invariant under `j`, complementary to
`L T ⊔ j (L T)`. Then there is a complex subspace `C'` complementary to the complex span of `T`
such that `L` maps the real span of `i • T ∪ C'` into `j (L T) ⊔ C`. -/
theorem exists_isCompl_span_complex_of_isCompl {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] (L : E ≃ₗ[ℝ] E) (j : E →ₗ[ℝ] E)
    (hjL : ∀ v, j (L v) = L (Complex.I • v)) (T : Submodule ℝ E) {C : Submodule ℝ E}
    (hCj : ∀ v ∈ C, j v ∈ C) (hC : IsCompl (T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j) C) :
    ∃ C' : Submodule ℂ E, IsCompl (span ℂ (T : Set E)) C' ∧
      ∀ w ∈ span ℝ (Complex.I • (T : Set E) ∪ (C' : Set E)),
        L w ∈ (T.map L.toLinearMap).map j ⊔ C := by
  obtain ⟨C', hC'⟩ := (C.comap L.toLinearMap).exists_restrictScalars_eq_iff_I_smul_mem.2
    fun v hv ↦ by
      simp only [mem_comap, LinearEquiv.coe_coe] at hv ⊢
      rw [← hjL]
      exact hCj _ hv
  have hC'mem (v : E) : v ∈ C' ↔ L v ∈ C := by
    rw [← restrictScalars_mem ℝ, hC', mem_comap, LinearEquiv.coe_coe]
  have hjL' : j ∘ₗ L.toLinearMap =
      L.toLinearMap ∘ₗ (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ :=
    LinearMap.ext hjL
  have hspan : (span ℂ (T : Set E)).restrictScalars ℝ =
      (T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j).comap L.toLinearMap := by
    rw [restrictScalars_span_complex, ← map_comp, hjL', map_comp,
      ← map_sup, comap_map_eq_of_injective L.injective]
  refine ⟨C', ?_, fun w hw ↦ ?_⟩
  · rw [← isCompl_restrictScalars_iff ℝ, hspan, hC',
      comap_equiv_eq_map_symm, comap_equiv_eq_map_symm]
    exact isCompl_map L.symm hC
  · have hle : span ℝ (Complex.I • (T : Set E) ∪ (C' : Set E)) ≤
        ((T.map L.toLinearMap).map j ⊔ C).comap L.toLinearMap := by
      refine span_le.2 (Set.union_subset ?_ fun v hv ↦ ?_)
      · rintro _ ⟨t, ht, rfl⟩
        exact mem_sup_left ⟨L t, ⟨t, ht, rfl⟩, hjL t⟩
      · exact mem_sup_right ((hC'mem v).1 hv)
    exact hle hw

end Submodule

end
