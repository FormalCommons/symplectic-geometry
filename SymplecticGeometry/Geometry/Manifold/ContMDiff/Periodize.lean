/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Fract
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import SymplecticGeometry.Algebra.Order.Floor.Ring
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic

/-!
# Smooth periodization of curves with equal endpoints and of maps of the plane

A curve `γ : ℝ → M` with `γ 0 = γ 1` need not extend to a smooth `1`-periodic curve. Flattened
near both ends by the collared smooth transition `ρ = TauCeti.collaredSmoothTransition`, which is
`0` up to `1 / 4` and `1` from `3 / 4` on, it does: `t ↦ γ (ρ (fract t))` is as smooth as `γ`,
and it is `1`-periodic by Mathlib's `Int.fract_periodic`. Smoothness is Tau Ceti's
`ContMDiff.comp_fract_snd`, applied to `(s, t) ↦ γ (ρ t)` on `ℝ × ℝ`, which is periodic in `t`
just below `0`.

The same holds in two variables: a map `u : ℝ × ℝ → M` that agrees on opposite edges of the unit
square, `u (1, t) = u (0, t)` and `u (s, 1) = u (s, 0)` for `s, t ∈ [0, 1]`, gives the map
`(a, b) ↦ u (ρ (fract a), ρ (fract b))`, which is `1`-periodic in each variable and as smooth as
`u`, by `ContMDiff.comp_fract_snd` applied once in each variable.

## Main results

* `TauCeti.contMDiff_comp_collaredSmoothTransition_fract`: the periodization
  `t ↦ γ (ρ (fract t))` of a `C^n` curve `γ` with `γ 0 = γ 1` is `C^n`.
* `TauCeti.contMDiff_comp_prodMap_collaredSmoothTransition_fract`: the same in two variables, for
  a `C^n` map of `ℝ × ℝ` that agrees on opposite edges of the unit square.
* `TauCeti.eqOn_comp_collaredSmoothTransition_fract`: on `[0, 1]` the periodization of a map `γ`
  with `γ 0 = γ 1` agrees with `γ ∘ ρ`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

/-- For a map `γ : ℝ → X` with `γ 0 = γ 1`, the periodization `t ↦ γ (ρ (fract t))`, `ρ` the
collared smooth transition, agrees with `γ ∘ ρ` on `[0, 1]`. -/
theorem eqOn_comp_collaredSmoothTransition_fract {X : Type*} {γ : ℝ → X} (h : γ 0 = γ 1) :
    Set.EqOn (fun t ↦ γ (collaredSmoothTransition (Int.fract t))) (γ ∘ collaredSmoothTransition)
      (Set.Icc 0 1) := by
  intro t ht
  rcases ht.2.lt_or_eq with h' | rfl
  · exact Int.eqOn_comp_fract_Ico (γ ∘ collaredSmoothTransition) ⟨ht.1, h'⟩
  · simp [h]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The periodization `t ↦ γ (ρ (fract t))` of a `C^n` curve `γ` with `γ 0 = γ 1`, flattened near
the ends by the collared smooth transition `ρ`, is `C^n`. -/
theorem contMDiff_comp_collaredSmoothTransition_fract {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (h : γ 0 = γ 1) :
    ContMDiff 𝓘(ℝ, ℝ) I n fun t ↦ γ (collaredSmoothTransition (Int.fract t)) := by
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n
      fun w : ℝ × ℝ ↦ γ (collaredSmoothTransition w.2) :=
    (hγ.comp (contDiff_collaredSmoothTransition hn).contMDiff).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)))
  have hper : ∀ _ : ℝ, ∀ {s : ℝ}, -(1 / 4) < s → s < 0 →
      γ (collaredSmoothTransition (s + 1)) = γ (collaredSmoothTransition s) :=
    fun _ s hs₀ hs₁ ↦ by
      rw [collaredSmoothTransition_eq_one_of_ge (by linarith : (3 / 4 : ℝ) ≤ s + 1),
        collaredSmoothTransition_eq_zero_of_le (by linarith : s ≤ 1 / 4), h]
  -- The type ascription keeps elaboration from unfolding the composite to weak head normal form.
  exact ((hG.comp_fract_snd (by norm_num : (0 : ℝ) < 1 / 4) hper).comp
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n fun t : ℝ ↦ ((0 : ℝ), t)) :)

/-- A `C^n` map `u` of `ℝ × ℝ` with `u (1, t) = u (0, t)` and `u (s, 1) = u (s, 0)` for
`s, t ∈ [0, 1]`, flattened near the edges of the unit square by `ρ = collaredSmoothTransition`
and periodized, `(a, b) ↦ u (ρ (fract a), ρ (fract b))`, is `C^n`. -/
theorem contMDiff_comp_prodMap_collaredSmoothTransition_fract {n : WithTop ℕ∞}
    (hn : n ≤ ∞) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (1, t) = u (0, t))
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, u (s, 1) = u (s, 0)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun p : ℝ × ℝ ↦
      u (collaredSmoothTransition (Int.fract p.1), collaredSmoothTransition (Int.fract p.2)) := by
  set ρ := collaredSmoothTransition
  have hρ : ContDiff ℝ n ρ := contDiff_collaredSmoothTransition hn
  have hρ₀ {t : ℝ} (ht : t ≤ 0) : ρ t = 0 := collaredSmoothTransition_eq_zero_of_le (by linarith)
  have hρ₁ {t : ℝ} (ht : -(1 / 4) < t) : ρ (t + 1) = 1 :=
    collaredSmoothTransition_eq_one_of_ge (by linarith)
  -- Periodizing a `C^n` map in the second coordinate keeps it smooth if the map is periodic
  -- just below `0` (Tau Ceti's `ContMDiff.comp_fract_snd`, read on the product model).
  have hfract {F : ℝ × ℝ → M} (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n F)
      (hF₁ : ∀ y {t : ℝ}, -(1 / 4) < t → t < 0 → F (y, t + 1) = F (y, t)) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I n fun w : ℝ × ℝ ↦ F (w.1, Int.fract w.2) :=
    contMDiff_prod_modelWithCornersSelf_iff.1 <|
      (contMDiff_prod_modelWithCornersSelf_iff.2 hF).comp_fract_snd (by norm_num) hF₁
  -- Flatten `u` by `ρ` and periodize it in the second coordinate, then in the first.
  set G : ℝ × ℝ → M := fun w ↦ u (ρ w.1, ρ (Int.fract w.2))
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n G :=
    hfract (F := fun w ↦ u (ρ w.1, ρ w.2)) (hu.comp (hρ.prodMap hρ).contMDiff)
      fun y t ht₀ ht₁ ↦ by
        simp only [hρ₁ ht₀, hρ₀ ht₁.le]
        exact h₂ _ (collaredSmoothTransition_mem _)
  have hsw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n fun w : ℝ × ℝ ↦ (w.2, w.1) :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff
  exact (hfract (F := fun w ↦ G (w.2, w.1)) (hG.comp hsw)
    fun y t ht₀ ht₁ ↦ by
      simp only [G, hρ₁ ht₀, hρ₀ ht₁.le]
      exact h₁ _ (collaredSmoothTransition_mem _)).comp hsw

end TauCeti

end
