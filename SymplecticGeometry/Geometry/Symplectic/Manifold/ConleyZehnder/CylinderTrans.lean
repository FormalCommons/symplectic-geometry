/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
import TauCeti.Topology.UnitInterval.SmoothTransition

/-!
# The Conley–Zehnder index through a concatenation of cylinders

Let `u` be a smooth cylinder from a loop `γ` to a loop `γ₀` and `v` a smooth cylinder from `γ₀` to
a loop `γ₁` (`TauCeti.IsSmoothCylinder`), with `u (1, t) = v (0, t)` for all `t`, so that their
concatenation `TauCeti.rectangleTrans u v` is a smooth cylinder from `γ` to `γ₁`
(`TauCeti.IsSmoothCylinder.trans`). Let `φ₁` be a periodic symplectic frame along `γ₁` and `χ` a
frame of `v` extending it (`TauCeti.SmoothTwoForm.IsCylinderFrame`). Its restriction to the edge
`s = 0` is a periodic symplectic frame along `γ₀`.

This file shows that the Conley–Zehnder index through the concatenation, read in `φ₁`, is the index
through `u` read in that restriction of `χ`
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`). The proof glues a frame of
`u` extending the restriction of `χ` to `χ` itself, along the line `s = 1/2` where the
concatenation passes from `u` to `v`
(`TauCeti.SmoothTwoForm.IsCylinderFrame.exists_isCylinderFrame_rectangleTrans`). The gluing
adapts Tau Ceti's `TauCeti.exists_frame_rectangleTrans`, for symplectic frames of the tangent
bundle in place of complex frames of a complex vector bundle, and for `rectangleTrans u v` in
place of `rectangleTrans (u ∘ Prod.map (1 - ·) id) u'`.

Together with `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_add_maslovIndex`, which compares two
reference frames along the same loop, this computes how the index through a cylinder to `γ₀`
changes when `γ₀` and its frame are replaced by `γ₁` and `φ₁`, through a fixed cylinder `v`.

## Main results

* `TauCeti.IsSmoothSeamedCylinder.isSymplecticFrame_apply_one`: a frame along a seamed cylinder
  restricts to a frame along its final path.
* `TauCeti.SmoothTwoForm.IsCylinderFrame.exists_isCylinderFrame_rectangleTrans`: frames of two
  concatenated cylinders glue to a frame of the concatenation.
* `TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`: the index through the
  concatenation is the index through the first cylinder, read in the frame carried over the second.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the Conley–Zehnder index of
  a periodic orbit in a trivialization along it, and its change with the trivialization)
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {γ γ₀ γ₁ : ℝ → M} {u v : ℝ × ℝ → M} {φ₁ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₁ t)}

/-- **Gluing frames of two concatenated cylinders.** Let `u` and `v` be maps of the plane with
`u (1, t) = v (0, t)` for all `t`, read on the unit square as cylinders. Let `χ` be a frame of `v`
extending a frame `φ₁` along `γ₁`, and `χ'` a frame of `u` extending the restriction
`t ↦ χ (0, t)` of `χ` to the edge `s = 0`. Then the concatenation `rectangleTrans u v` has a frame
extending `φ₁` that agrees with `χ'` along the edge `s = 0`. -/
theorem SmoothTwoForm.IsCylinderFrame.exists_isCylinderFrame_rectangleTrans
    {χ' : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ' : IsCylinderFrame σ ω₀ (γ₀ := γ₀) u (fun t ↦ χ (0, t)) χ')
    (hχ : IsCylinderFrame σ ω₀ v φ₁ χ) (huv : ∀ t, u (1, t) = v (0, t)) :
    ∃ ψ : ∀ z : unitInterval × unitInterval,
        W ≃L[ℝ] TangentSpace I (rectangleTrans u v (z.1, z.2)),
      IsCylinderFrame σ ω₀ (rectangleTrans u v) φ₁ ψ ∧ ∀ t w, ψ (0, t) w = χ' (0, t) w := by
  set β := unitInterval.smoothTransition
  -- Frames along `u` and `v` take the same values at equal points of the square.
  have hmk' {z z' : unitInterval × unitInterval} (h : z = z') (w : W) : χ' z w = χ' z' w := by
    subst h
    rfl
  have hmk {z z' : unitInterval × unitInterval} (h : z = z') (w : W) : χ z w = χ z' w := by
    subst h
    rfl
  -- The points of `u` and `v` that the halves `s ≤ 1/2` and `s ≥ 1/2` of the square run through.
  let a : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun z ↦ (β (3 * z.1), z.2)
  let b : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun z ↦ (β (3 * z.1 - 2), z.2)
  have ha (z : unitInterval × unitInterval) (hz : (z.1 : ℝ) ≤ 1 / 2) :
      rectangleTrans u v (z.1, z.2) = u ((a z).1, (a z).2) :=
    (rectangleTrans_eq_left huv (z := ((z.1 : ℝ), (z.2 : ℝ))) (by dsimp only; linarith)).trans
      (by simp only [Function.comp_apply, Prod.map_apply, id, a, β,
        unitInterval.coe_smoothTransition])
  have hb (z : unitInterval × unitInterval) (hz : ¬(z.1 : ℝ) ≤ 1 / 2) :
      rectangleTrans u v (z.1, z.2) = v ((b z).1, (b z).2) :=
    (rectangleTrans_eq_right huv (z := ((z.1 : ℝ), (z.2 : ℝ))) (by dsimp only; linarith)).trans
      (by simp only [Function.comp_apply, Prod.map_apply, id, b, β,
        unitInterval.coe_smoothTransition])
  -- The glued frame: `χ'` on the half `s ≤ 1/2` and `χ` on the half `s ≥ 1/2`. The tangent spaces
  -- of `M` are all the model `E`, so no transport between them is needed.
  let ψ : ∀ z : unitInterval × unitInterval,
      W ≃L[ℝ] TangentSpace I (rectangleTrans u v (z.1, z.2)) :=
    fun z ↦ if (z.1 : ℝ) ≤ 1 / 2 then χ' (a z) else χ (b z)
  have hψa (z : unitInterval × unitInterval) (hz : (z.1 : ℝ) ≤ 1 / 2) : ψ z = χ' (a z) :=
    ite_eq_left hz
  have hψb (z : unitInterval × unitInterval) (hz : ¬(z.1 : ℝ) ≤ 1 / 2) : ψ z = χ (b z) :=
    ite_eq_right hz
  have hψ (z : unitInterval × unitInterval) (w : W) :
      (⟨rectangleTrans u v (z.1, z.2), ψ z w⟩ : TangentBundle I M) =
        if (z.1 : ℝ) ≤ 1 / 2 then ⟨u ((a z).1, (a z).2), χ' (a z) w⟩
        else ⟨v ((b z).1, (b z).2), χ (b z) w⟩ := by
    by_cases hz : (z.1 : ℝ) ≤ 1 / 2
    · simp only [hz, ↓reduceIte, hψa z hz]
      exact TotalSpace.ext (ha z hz) HEq.rfl
    · simp only [hz, ↓reduceIte, hψb z hz]
      exact TotalSpace.ext (hb z hz) HEq.rfl
  -- At `s = 1/2` both halves are at the common edge, where `χ' (1, t) = χ (0, t)`.
  have ha₁ (z : unitInterval × unitInterval) (hz : (z.1 : ℝ) = 1 / 2) : a z = (1, z.2) :=
    Prod.ext (unitInterval.smoothTransition_of_one_le (by rw [hz]; norm_num)) rfl
  have hb₀ (z : unitInterval × unitInterval) (hz : (z.1 : ℝ) = 1 / 2) : b z = (0, z.2) :=
    Prod.ext (unitInterval.smoothTransition_of_nonpos (by rw [hz]; norm_num)) rfl
  have hcont : Continuous fun q : (unitInterval × unitInterval) × W ↦
      (⟨rectangleTrans u v (q.1.1, q.1.2), ψ q.1 q.2⟩ : TangentBundle I M) := by
    rw [show (fun q : (unitInterval × unitInterval) × W ↦
        (⟨rectangleTrans u v (q.1.1, q.1.2), ψ q.1 q.2⟩ : TangentBundle I M)) = _ from
      funext fun q ↦ hψ q.1 q.2]
    have hac : Continuous a :=
      (unitInterval.continuous_smoothTransition.comp (by fun_prop)).prodMk continuous_snd
    have hbc : Continuous b :=
      (unitInterval.continuous_smoothTransition.comp (by fun_prop)).prodMk continuous_snd
    refine Continuous.if_le
      (hχ'.isSymplecticFrame.continuous.comp ((hac.comp continuous_fst).prodMk continuous_snd))
      (hχ.isSymplecticFrame.continuous.comp ((hbc.comp continuous_fst).prodMk continuous_snd))
      (by fun_prop) continuous_const fun q hq ↦ ?_
    -- The two branches are compositions with `q`, which `change` evaluates so that `a q.1` and
    -- `b q.1` can be rewritten.
    refine TotalSpace.ext ?_ ?_
    · change u ((a q.1).1, (a q.1).2) = v ((b q.1).1, (b q.1).2)
      rw [ha₁ q.1 hq, hb₀ q.1 hq]
      exact huv _
    · change HEq (χ' (a q.1) q.2) (χ (b q.1) q.2)
      refine heq_of_eq ((hmk' (ha₁ q.1 hq) q.2).trans ?_)
      exact (hχ'.apply_one q.1.2 q.2).trans (hmk (hb₀ q.1 hq).symm q.2)
  refine ⟨ψ, ⟨⟨hcont, fun z w w' ↦ ?_⟩, fun s w ↦ ?_, fun t w ↦ ?_⟩, fun t w ↦ ?_⟩
  · -- `ψ` carries `ω₀` to `σ`, since `χ'` and `χ` do.
    by_cases hz : (z.1 : ℝ) ≤ 1 / 2
    · rw [hψa z hz]
      exact (σ.eval₂_congr_basePoint (ha z hz) _ _).trans
        (hχ'.isSymplecticFrame.apply_apply (a z) w w')
    · rw [hψb z hz]
      exact (σ.eval₂_congr_basePoint (hb z hz) _ _).trans
        (hχ.isSymplecticFrame.apply_apply (b z) w w')
  · -- `ψ` is periodic on every loop, since `χ'` and `χ` are.
    rw [ContinuousLinearEquiv.refl_apply]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [hψa _ hs, hψa _ hs]
      exact hχ'.periodic _ w
    · rw [hψb _ hs, hψb _ hs]
      exact hχ.periodic _ w
  · -- Along the edge `s = 1`, `ψ` is `χ (1, ·) = φ₁`.
    rw [hψb _ (by norm_num)]
    have hb₁ : b (1, t) = (1, t) :=
      Prod.ext (unitInterval.smoothTransition_of_one_le (by norm_num)) rfl
    exact (hmk hb₁ w).trans (hχ.apply_one t w)
  · -- Along the edge `s = 0`, `ψ` is `χ' (0, ·)`.
    rw [hψa _ (by norm_num)]
    have ha₀ : a (0, t) = (0, t) :=
      Prod.ext (unitInterval.smoothTransition_of_nonpos (by norm_num)) rfl
    exact hmk' ha₀ w

/-- A symplectic frame along a seamed cylinder to `γ₀` on the unit square restricts, along the
edge `s = 1` where the cylinder runs along `γ₀`, to a symplectic frame along `γ₀`. This is the
counterpart, for the other edge, of Tau Ceti's
`TauCeti.IsSmoothSeamedCylinder.isSymplecticFrame_apply_zero`. -/
theorem IsSmoothSeamedCylinder.isSymplecticFrame_apply_one {f : M → M}
    (hu : IsSmoothSeamedCylinder I f γ γ₀ u)
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (u (z.1, z.2))}
    (hχ : IsSymplecticFrame σ ω₀ (fun z : unitInterval × unitInterval ↦ u (z.1, z.2)) χ) :
    IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) fun t ↦ χ (1, t) :=
  (hχ.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun t ↦ by
    simpa using (hu.apply_one t t.property).symm

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ W]

/-- **The Conley–Zehnder index through a concatenation of cylinders.** Let `u` be a smooth cylinder
from `γ` to `γ₀` and `v` a smooth cylinder from `γ₀` to `γ₁`, with `u (1, t) = v (0, t)` for all
`t`, and let `χ` be a frame of `v` extending a periodic symplectic frame `φ₁` along `γ₁`. Then for
every continuous family `Φ` of linear maps along `γ` preserving `σ`, the Conley–Zehnder index of
`Φ` through the concatenation `rectangleTrans u v`, read in `φ₁`, is its index through `u` read in
the restriction `t ↦ χ (0, t)` of `χ` to `γ₀`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame (h : σ.IsNondegenerate)
    (hu : IsSmoothCylinder I γ γ₀ u) (hv : IsSmoothCylinder I γ₀ γ₁ v)
    (huv : ∀ t, u (1, t) = v (0, t))
    (hφ₁ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₁ t) φ₁) (hφ₁₁ : ∀ w, φ₁ 0 w = φ₁ 1 w)
    {χ : ∀ z : unitInterval × unitInterval, W ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : IsCylinderFrame σ ω₀ v φ₁ χ)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    (hu.trans hv huv).conleyZehnderIndex h hφ₁ hφ₁₁ hΦ hΦσ =
      hu.conleyZehnderIndex h (hχ.isSymplecticFrame_apply_zero hv)
        (fun w ↦ (hχ.periodic 0 w).symm) hΦ hΦσ := by
  obtain ⟨χ', hχ'⟩ := hu.exists_isCylinderFrame h (hχ.isSymplecticFrame_apply_zero hv)
    (fun w ↦ (hχ.periodic 0 w).symm)
  obtain ⟨ψ, hψ, hψ₀⟩ := hχ'.exists_isCylinderFrame_rectangleTrans hχ huv
  have e₁ := (hu.trans hv huv).conleyZehnderIndex_eq h hφ₁ hφ₁₁ hψ hΦ hΦσ
  have e₂ := hu.conleyZehnderIndex_eq h (hχ.isSymplecticFrame_apply_zero hv)
    (fun w ↦ (hχ.periodic 0 w).symm) hχ' hΦ hΦσ
  rw [e₁, e₂]
  congr 1
  funext t
  exact ContinuousLinearEquiv.ext (funext (hψ₀ t))

end TauCeti

end
