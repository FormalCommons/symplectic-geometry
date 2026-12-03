/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Data.Fin.Sum
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Data.Fin.Basic

/-!
# Gram–Schmidt and skew-adjoint maps

Let `J` be a skew-adjoint linear map of a real inner product space, `⟪J u, v⟫ = -⟪u, J v⟫`. If
the Gram–Schmidt input `f` has `f j = J (f i)` at an index `j` covering `i`, and the span of the
inputs before `i` is `J`-invariant, then Mathlib's Gram–Schmidt process gives
`gramSchmidt ℝ f j = J (gramSchmidt ℝ f i)`
(`InnerProductSpace.gramSchmidt_eq_apply_gramSchmidt`), and the same for the normalized process
when `J` also preserves norms (`InnerProductSpace.gramSchmidtNormed_eq_apply_gramSchmidtNormed`).

For a complex structure `J` that is orthogonal for the inner product, applied to the inputs
`u₀, J u₀, u₁, J u₁, …`, indexed through Tau Ceti's interleaving
`TauCeti.finSumFinInterleaveEquiv`, this says that the output has the form
`e₀, J e₀, e₁, J e₁, …` (`InnerProductSpace.gramSchmidtNormed_finSumFinInterleaveEquiv_inr`): the
real Gram–Schmidt process is then a complex one. This is the step of the construction of
Darboux frames in McDuff–Salamon, §2.6, that orthonormalizes a complex basis.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.6
-/

public section

open Submodule Set
open scoped RealInnerProductSpace

namespace InnerProductSpace

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `J` be skew-adjoint, `⟪J u, v⟫ = -⟪u, J v⟫`. If `j` covers `i`, `f j = J (f i)`, and `J`
maps the span of the inputs `f k`, `k < i`, into itself, then the Gram–Schmidt outputs satisfy
`gramSchmidt ℝ f j = J (gramSchmidt ℝ f i)`. -/
theorem gramSchmidt_eq_apply_gramSchmidt {J : E →ₗ[ℝ] E} (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    {f : ι → E} {i j : ι} (hij : i ⋖ j) (hf : f j = J (f i))
    (hS : ∀ v ∈ span ℝ (f '' Iio i), J v ∈ span ℝ (f '' Iio i)) :
    gramSchmidt ℝ f j = J (gramSchmidt ℝ f i) := by
  set g := gramSchmidt ℝ f
  have hIio : Iio j = Iic i := ext fun k ↦ ⟨hij.le_of_lt, fun hk ↦ hk.trans_lt hij.lt⟩
  -- `J (g i)` is orthogonal to the inputs before `j`: to the earlier outputs because their
  -- images under `J` stay in the span before `i`, and to `g i` itself because `J` is skew.
  have hJg : J (g i) ∈ (span ℝ (f '' Iio j))ᗮ := by
    have h : (ℝ ∙ J (g i)) ⟂ span ℝ (g '' Iio j) := by
      rw [isOrtho_span]
      rintro _ rfl _ ⟨k, hk, rfl⟩
      rw [hIio] at hk
      rcases hk.lt_or_eq with hk | rfl
      · rw [hJ, neg_eq_zero]
        refine (mem_orthogonal' _ _).1 (gramSchmidt_mem_orthogonal_span_Iio f i) _ (hS _ ?_)
        rw [← span_gramSchmidt_Iio]
        exact subset_span (mem_image_of_mem _ hk)
      · exact TauCeti.inner_apply_self_eq_zero_of_skew hJ (g k)
    rw [← span_gramSchmidt_Iio]
    exact isOrtho_iff_le.mp h (mem_span_singleton_self _)
  -- The difference of the two sides lies in the span of the inputs before `j` and is orthogonal
  -- to it, so it vanishes.
  have hd : g j - J (g i) ∈ span ℝ (f '' Iio j) := by
    have h₁ := sub_gramSchmidt_mem_span_Iio (𝕜 := ℝ) f j
    have h₂ := span_mono (image_mono (Iio_subset_Iio hij.lt.le))
      (hS _ (sub_gramSchmidt_mem_span_Iio (𝕜 := ℝ) f i))
    rw [map_sub, ← hf] at h₂
    simpa using sub_mem h₂ h₁
  exact sub_eq_zero.1 (inner_self_eq_zero.1 ((mem_orthogonal _ _).1
    (sub_mem (gramSchmidt_mem_orthogonal_span_Iio f j) hJg) _ hd))

/-- The normalized form of `gramSchmidt_eq_apply_gramSchmidt`: if moreover `J` preserves norms,
then `gramSchmidtNormed ℝ f j = J (gramSchmidtNormed ℝ f i)`. -/
theorem gramSchmidtNormed_eq_apply_gramSchmidtNormed {J : E →ₗ[ℝ] E}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJn : ∀ v, ‖J v‖ = ‖v‖)
    {f : ι → E} {i j : ι} (hij : i ⋖ j) (hf : f j = J (f i))
    (hS : ∀ v ∈ span ℝ (f '' Iio i), J v ∈ span ℝ (f '' Iio i)) :
    gramSchmidtNormed ℝ f j = J (gramSchmidtNormed ℝ f i) := by
  rw [gramSchmidtNormed, gramSchmidtNormed, gramSchmidt_eq_apply_gramSchmidt hJ hij hf hS, hJn,
    map_smul]

/-- Let `J` be skew-adjoint and norm-preserving, so that `J` is an orthogonal complex structure.
Apply Gram–Schmidt to the inputs `u₀, J u₀, u₁, J u₁, …`, indexed by `Fin (2 * k)` through the
interleaving `TauCeti.finSumFinInterleaveEquiv k`. Then each output at an odd index `2 i + 1` is
`J` applied to the output at `2 i`. -/
theorem gramSchmidtNormed_finSumFinInterleaveEquiv_inr {J : E →ₗ[ℝ] E}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJn : ∀ v, ‖J v‖ = ‖v‖) {k : ℕ} (u : Fin k → E)
    (i : Fin k) :
    gramSchmidtNormed ℝ (Sum.elim u (J ∘ u) ∘ (TauCeti.finSumFinInterleaveEquiv k).symm)
        (TauCeti.finSumFinInterleaveEquiv k (.inr i)) =
      J (gramSchmidtNormed ℝ (Sum.elim u (J ∘ u) ∘ (TauCeti.finSumFinInterleaveEquiv k).symm)
        (TauCeti.finSumFinInterleaveEquiv k (.inl i))) := by
  set e := TauCeti.finSumFinInterleaveEquiv k
  set w : Fin (2 * k) → E := Sum.elim u (J ∘ u) ∘ e.symm
  -- `J` squares to `-1`, being skew-adjoint and orthogonal.
  have hJJ (v : E) : J (J v) = -v := by
    refine ext_inner_right ℝ fun x ↦ ?_
    have := LinearIsometry.inner_map_map (⟨J, hJn⟩ : E →ₗᵢ[ℝ] E) v x
    simp only [LinearIsometry.coe_mk] at this
    rw [hJ, this, inner_neg_left]
  have hw₀ (m : Fin k) : w (e (.inl m)) = u m := by simp [w]
  have hw₁ (m : Fin k) : w (e (.inr m)) = J (u m) := by simp [w]
  have he₀ (m : Fin k) : (e (.inl m) : ℕ) = 2 * m := TauCeti.val_finSumFinInterleaveEquiv_inl m
  have he₁ (m : Fin k) : (e (.inr m) : ℕ) = 2 * m + 1 :=
    TauCeti.val_finSumFinInterleaveEquiv_inr m
  refine gramSchmidtNormed_eq_apply_gramSchmidtNormed hJ hJn
    (Fin.covBy_of_val_add_one_eq (by rw [he₀, he₁])) ((hw₁ i).trans ?_) ?_
  · rw [hw₀]
  -- The span of the inputs before `2 i` is `J`-invariant.
  suffices h : w '' Iio (e (.inl i)) ⊆ (span ℝ (w '' Iio (e (.inl i)))).comap J from
    fun v hv ↦ span_le.2 h hv
  rintro _ ⟨j, hji, rfl⟩
  obtain ⟨m | m, rfl⟩ := e.surjective j
  · rw [mem_Iio, Fin.lt_def, he₀, he₀] at hji
    refine subset_span ⟨e (.inr m), by rw [mem_Iio, Fin.lt_def, he₀, he₁]; omega, ?_⟩
    rw [hw₀, hw₁]
  · rw [mem_Iio, Fin.lt_def, he₁, he₀] at hji
    rw [SetLike.mem_coe, mem_comap, hw₁, hJJ, ← hw₀]
    exact neg_mem (subset_span ⟨e (.inl m), by rw [mem_Iio, Fin.lt_def, he₀, he₀]; omega, rfl⟩)

end InnerProductSpace
