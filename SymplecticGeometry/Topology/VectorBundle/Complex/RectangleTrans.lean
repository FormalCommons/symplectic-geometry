/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.RectangleTrans
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The torus glued from two cylinders, with frames that agree on the common loop

Let `u` and `u'` be maps of the plane into a space `X` that agree on the line `s = 0`, and let
`w` be the map of the torus `rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` glued from them.
Tau Ceti's `TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans` computes the torus
clutching number of a complex vector bundle `E` on `w` from frames `φ`, `φ'` along `u` and `u'`
that are periodic and agree along the edge `s = 1`, through the change of frame along `s = 0`.

This file gives the mirror statement, for frames that agree along the line `s = 0` and differ along
the edge `s = 1` by automorphisms `k t` of the model fibre, `φ' (1, t) = φ (1, t) ∘ k t`: `2π` times
the clutching number is again `θ 0 - θ 1` for a lift `θ` of the normalized determinant of `k`
(`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans_of_seam`). It follows from Tau
Ceti's lemma applied to `φ` and to the frame `φ' ∘ k⁻¹`, which agrees with `φ` along `s = 1` and
differs from it by `k` along `s = 0`.

## Main results

* `TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans_of_seam`: the clutching number of
  the torus glued from two cylinders, from frames that agree on the common loop, is minus the
  winding of the change of frame along the free edge.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
-/

public section

open Bundle Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- **The clutching number of the torus glued from two cylinders, from frames that agree on the
common loop.** Let `u` and `u'` be maps of the plane that agree on the line `s = 0`, and let `w`
be the map of the unit square `rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'`. Let `φ` and
`φ'` be continuous frames of `E` along `u` and `u'` that are periodic on the loops of the
cylinders, `φ (s, 1) = φ (s, 0)` for `s ∈ [0, 1]`, and agree along the edge `s = 0`. Let `k` be a
family of automorphisms of `F` with `φ' (1, t) = φ (1, t) ∘ k t` along the edge `s = 1`, as maps
to the total space. Then for every continuous lift `θ` of the normalized determinant of `k` through
`Circle.exp`, `2π` times the torus clutching number of `w` is `θ 0 - θ 1`. -/
theorem torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans_of_seam {u u' : ℝ × ℝ → X}
    (hseam : ∀ t, u (0, t) = u' (0, t)) {w : C(Fin 2 → unitInterval, X)}
    (hw : ∀ y, w y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    {φ : ∀ z, F ≃L[ℂ] E (u z)} {φ' : ∀ z, F ≃L[ℂ] E (u' z)}
    (hφ : Continuous fun q : (ℝ × ℝ) × F ↦ TotalSpace.mk' F (u q.1) (φ q.1 q.2))
    (hφ' : Continuous fun q : (ℝ × ℝ) × F ↦ TotalSpace.mk' F (u' q.1) (φ' q.1 q.2))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v,
      TotalSpace.mk' F (u (s, 1)) (φ (s, 1) v) = TotalSpace.mk' F (u (s, 0)) (φ (s, 0) v))
    (hper' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v,
      TotalSpace.mk' F (u' (s, 1)) (φ' (s, 1) v) = TotalSpace.mk' F (u' (s, 0)) (φ' (s, 0) v))
    (hseamφ : ∀ (t : unitInterval) v,
      TotalSpace.mk' F (u (0, t)) (φ (0, t) v) = TotalSpace.mk' F (u' (0, t)) (φ' (0, t) v))
    {k : unitInterval → F ≃L[ℂ] F}
    (hk : ∀ (t : unitInterval) v, TotalSpace.mk' F (u' (1, t)) (φ' (1, t) v) =
      TotalSpace.mk' F (u (1, t)) (φ (1, t) (k t v)))
    {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (torusClutchingNumber F E w : ℝ) * (2 * Real.pi) = θ 0 - θ 1 := by
  set P := projIcc (0 : ℝ) 1 zero_le_one
  have hP (t : unitInterval) : P t = t := projIcc_val zero_le_one t
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- `k⁻¹` is the change of frame from `φ` to `φ'` along the edge `s = 1`, so it is continuous.
  have hγ : Continuous fun q : unitInterval × F ↦ (((1 : ℝ), (q.1 : ℝ)), q.2) := by fun_prop
  have hkinv := continuous_transition_of_totalSpaceMk'_eq (f := fun t : unitInterval ↦ u (1, t))
    (g := fun t : unitInterval ↦ u' (1, t)) (φ := fun t ↦ φ (1, t)) (ψ := fun t ↦ φ' (1, t))
    (k := fun t ↦ (k t).symm) (hφ.comp hγ) (hφ'.comp hγ) fun t v ↦ by
      rw [hk t, ContinuousLinearEquiv.apply_symm_apply]
  -- `k` is periodic, since both frames are periodic along the edge `s = 1`.
  have hk₀₁ : k 1 = k 0 := by
    ext v
    have e₁ := hk 1 v
    have e₀ := hk 0 v
    rw [Icc.coe_one] at e₁
    rw [Icc.coe_zero] at e₀
    exact (φ (1, 1)).injective (TotalSpace.mk_inj.1
      ((((e₁.symm.trans (hper' 1 h₁ v)).trans e₀).trans (hper 1 h₁ (k 0 v)).symm)))
  -- The frame `ψ' = φ' ∘ k⁻¹` along `u'`, which agrees with `φ` along the edge `s = 1`.
  let ψ' (z : ℝ × ℝ) : F ≃L[ℂ] E (u' z) := (k (P z.2)).symm.trans (φ' z)
  have hψ' (z : ℝ × ℝ) (v : F) : ψ' z v = φ' z ((k (P z.2)).symm v) := rfl
  have hψ'c : Continuous fun q : (ℝ × ℝ) × F ↦ TotalSpace.mk' F (u' q.1) (ψ' q.1 q.2) := by
    simp only [hψ']
    exact hφ'.comp (continuous_fst.prodMk ((hkinv.comp (continuous_projIcc.comp
      (continuous_snd.comp continuous_fst))).clm_apply continuous_snd))
  refine torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans (φ' := ψ') hseam hw hφ hψ'c hper
    (fun s hs v ↦ ?_) (fun t ht v ↦ ?_) (k := k) (fun t v ↦ ?_) hθ hθk
  · have e₁ : P 1 = 1 := by simpa using hP 1
    have e₀ : P 0 = 0 := by simpa using hP 0
    rw [hψ', hψ', e₁, e₀, hk₀₁]
    exact hper' s hs _
  · rw [hψ', show P t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht]
    exact ((hk ⟨t, ht⟩ _).trans (by rw [ContinuousLinearEquiv.apply_symm_apply])).symm
  · rw [hψ', hP, ContinuousLinearEquiv.symm_apply_apply]
    exact hseamφ t v

end TauCeti

end
