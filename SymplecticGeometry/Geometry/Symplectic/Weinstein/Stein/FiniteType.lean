/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Stage
import Mathlib.Data.Set.Card
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet

/-!
# A Stein structure after finitely many critical levels

Let `S` be a stage (`SymplecticGeometry.SteinStage`) of the induction over sublevels that starts
from the data `(ω₀, X₀, f₀)`, which need not be a Weinstein structure, and suppose that the
critical points of `f₀` above the level `c''` of the stage are nondegenerate, lie below a level
`c'`, and have pairwise distinct values. Then finitely many steps out of stages, one for each of
these critical points, glued one after the other, give a Weinstein homotopy from the structure
of `S` that ends as a Stein structure around a sublevel holding every critical point, and that
above a level `c₁ < c` only scales the form by a smooth positive factor `κ t`.

## Main declarations

* `SymplecticGeometry.SteinStage.exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn`: the
  homotopy above, together with its barriers: every regular value of the function of the stage
  outside `Ioc a c₁` stays a regular value of every function of the homotopy.

The proof is an induction on the number of critical points of `f₀` above `c''`, which is finite
since they lie in a compact band
(`SymplecticGeometry.SteinStage.finite_criticalPoints_inter_preimage_Ioc`).
Each step crosses the lowest one, `p`, up to a level `b` below the next critical value (or below
`c` after the last), by `SymplecticGeometry.SteinStage.exists_steinSublevelStep`; the stage after
it, `SymplecticGeometry.SteinStage.next`, has one critical point fewer above its level `c''`.

With no critical point left, the homotopy is constant, by
`SymplecticGeometry.SteinStage.exists_isWeinsteinHomotopy_isSteinStructureOn_of_eq_empty`.
Otherwise the step and the homotopy of the induction hypothesis are glued, in
`SteinStage.exists_isWeinsteinHomotopy_isSteinStructureOn_of_steinSublevelStep`, by
`IsWeinsteinHomotopy.trans_of_isRegularValue`, whose barriers are
`SymplecticGeometry.SteinSublevelStep.isRegularValue_ft`. The factor `κ` is built along the
induction: the concatenation of `t ↦ exp (μ t)`, for the rate `μ` of the step, with `exp μ`
times the factor of the remaining steps, so that it is smooth by `ContMDiff.collaredConcat`.

This is the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step, for a
point as the parameter space, stopped after finitely many critical levels; the library uses it
for Theorem 17 of [Giroux2017], the case of a Weinstein domain.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section C
-/

public section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace SteinStage

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}

/-- **No critical level left.** Let `S` be a stage and `c' < c` with `S.c'' < c`. If `f₀` has no
critical point in `{f₀ > S.c''}`, then `S` has the homotopy, the factor `κ` and the levels of
`SymplecticGeometry.SteinStage.exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn`: the
constant homotopy at `(S.σ, S.X, S.f)`, with `κ = 1`, is one. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_of_eq_empty
    (S : SteinStage ω₀ X₀ f₀) {c' c : ℝ} (hc' : c' < c) (hSc : S.c'' < c)
    (h0 : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' = ∅) :
    ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = S.σ ∧ Xt 0 = S.X ∧ ft 0 = S.f ∧
      max c' S.c'' ≤ c₁ ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f₀ x → (σt t).val x = κ t • S.σ.val x ∧ Xt t x = S.X x ∧ ft t x = S.f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) S.f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v → v ∉ Ioc S.a c₁ →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v) ∧
      ∃ (l₁ : ℝ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
        l₁ < c₁ ∧ ft 1 ⁻¹' Iio l₁ ⊆ O' ∧ criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁ ∧
        IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O' := by
  have hc₁ : S.c'' < (S.c'' + c) / 2 := by linarith
  exact ⟨fun _ ↦ S.σ, fun _ ↦ S.X, fun _ ↦ S.f, fun _ ↦ 1, max c' ((S.c'' + c) / 2),
    IsWeinsteinHomotopy.refl S.isWeinsteinStructure, rfl, rfl, rfl,
    max_le_max le_rfl hc₁.le, max_lt hc' (by linarith), contMDiff_const, rfl,
    fun _ ↦ one_pos, fun t x _ ↦ ⟨(one_smul _ _).symm, rfl, rfl⟩, fun _ ↦ subset_rfl,
    fun v hv _ _ ↦ hv, S.l, S.J, S.O,
    S.l_le_c''.trans_lt (hc₁.trans_le (le_max_right _ _)),
    fun x hx ↦ S.preimage_Iic_l_subset (le_of_lt hx),
    S.criticalPoints_subset_preimage_Iio_l h0, S.isSteinStructureOn⟩

/-- **Gluing a step to the homotopy of the remaining steps.** Let `S` be a stage, `p` a point
with `S.c'' < f₀ p`, `s` a step across `p` out of `S`, and `c'`, `c` levels. Suppose that the
end `(s.ωt 1, s.Xt 1, s.ft 1)` of the step has a homotopy, a factor `κ` and a level `c₁` with the
properties of `SteinStage.exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn`, with
`s.c''` in place of `S.c''` and with the level `S.a`. Then `S` has them too, with the same `c₁`:
the step followed by that homotopy, with factor the concatenation of `t ↦ exp (s.μ * t)` with
`t ↦ exp s.μ * κ t`. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_of_steinSublevelStep
    (S : SteinStage ω₀ X₀ f₀) {p : M} (hpc : S.c'' < f₀ p) {b : ℝ}
    (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p) {c' c : ℝ}
    (h : ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = s.ωt 1 ∧ Xt 0 = s.Xt 1 ∧ ft 0 = s.ft 1 ∧
      max c' s.c'' ≤ c₁ ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f₀ x → (σt t).val x = κ t • (s.ωt 1).val x ∧ Xt t x = s.Xt 1 x ∧
        ft t x = s.ft 1 x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) (s.ft 1)) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft 1) v → v ∉ Ioc S.a c₁ →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v) ∧
      ∃ (l₁ : ℝ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
        l₁ < c₁ ∧ ft 1 ⁻¹' Iio l₁ ⊆ O' ∧ criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁ ∧
        IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O') :
    ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = S.σ ∧ Xt 0 = S.X ∧ ft 0 = S.f ∧
      max c' S.c'' ≤ c₁ ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f₀ x → (σt t).val x = κ t • S.σ.val x ∧ Xt t x = S.X x ∧ ft t x = S.f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) S.f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v → v ∉ Ioc S.a c₁ →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v) ∧
      ∃ (l₁ : ℝ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
        l₁ < c₁ ∧ ft 1 ⁻¹' Iio l₁ ⊆ O' ∧ criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁ ∧
        IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O' := by
  obtain ⟨σt, Xt, ft, κ, c₁, hH, hσ0, hX0, hf0, hc'c₁, hc₁c, hκ, hκ0, hκpos, habove, hcritH,
      hregH, l₁, J', O', hl₁, hO', hcrit₁, hS₁⟩ := h
  have hpc'' := S.apply_lt_c''_of_steinSublevelStep hpc s
  have hc''c₁ : s.c'' ≤ c₁ := (le_max_right _ _).trans hc'c₁
  have hbar (v : ℝ) (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v) (hvS : v ∉ Ioc S.a c₁)
      (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) v :=
    s.isRegularValue_ft hv (fun h ↦ hvS ⟨h.1, h.2.trans hc''c₁⟩) t
  obtain ⟨hG, hGreg⟩ := s.isWeinsteinHomotopy.trans_of_isRegularValue hH hσ0.symm hX0.symm
    hf0.symm S.isWeinsteinStructure.isGeneralizedMorse S.isWeinsteinStructure.isProperMap
    bddAbove_Ioc hbar fun v hv hvS ↦ hregH v (hbar v hv hvS 1) hvS
  have hexp : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ Real.exp (s.μ * t) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul contMDiff_subtypeVal_Icc)
  refine ⟨collaredConcat s.ωt σt, collaredConcat s.Xt Xt, collaredConcat s.ft ft,
    collaredConcat (fun t ↦ Real.exp (s.μ * t)) fun t ↦ Real.exp s.μ * κ t, c₁, hG,
    by rw [collaredConcat_zero, s.ωt_zero], by rw [collaredConcat_zero, s.Xt_zero],
    by rw [collaredConcat_zero, s.ft_zero],
    max_le (le_max_left _ _ |>.trans hc'c₁) ((hpc.trans hpc'').le.trans hc''c₁), hc₁c,
    hexp.collaredConcat (contMDiff_const.mul hκ) (by simp [hκ0]) (by simp),
    by simp, collaredConcat_mem (s := Ioi 0) (fun _ ↦ Real.exp_pos _)
      fun t ↦ mul_pos (Real.exp_pos _) (hκpos t), fun t x hx ↦ ?_,
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) S.f})
      s.criticalPoints_subset fun t ↦ (hcritH t).trans (s.criticalPoints_subset 1),
    hGreg, l₁, J', O', hl₁, by rw [collaredConcat_one]; exact hO',
    by rw [collaredConcat_one]; exact hcrit₁,
    by rw [collaredConcat_one, collaredConcat_one, collaredConcat_one]; exact hS₁⟩
  -- Above `c₁`, the step scales the form by `exp (μ t)`, then the rest by `κ t`.
  have hx'' : s.c'' ≤ S.f x := by
    rw [S.f_apply_of_le (hpc.trans hpc'' |>.le.trans (hc''c₁.trans hx))]
    exact hc''c₁.trans hx
  simp only [collaredConcat_def]
  split_ifs
  · exact ⟨s.ωt_apply_of_le _ hx'', s.Xt_apply_of_le _ hx'', s.ft_apply_of_le _ hx''⟩
  · obtain ⟨h₁, h₂, h₃⟩ := habove _ x hx
    refine ⟨?_, h₂.trans (s.Xt_apply_of_le 1 hx''), h₃.trans (s.ft_apply_of_le 1 hx'')⟩
    rw [h₁, s.ωt_apply_of_le 1 hx'', smul_smul, Set.Icc.coe_one, mul_one, mul_comm]

/-- **A Stein structure after finitely many critical levels.** Let `S` be a stage, on a Hausdorff
manifold, of the induction over sublevels from the data `(ω₀, X₀, f₀)`, which need not be a
Weinstein structure, and let `c' < c` with `S.c'' < c`. Suppose that the critical points of `f₀`
in `{f₀ > S.c''}` are nondegenerate, lie in `{f₀ < c'}`, and have pairwise distinct values. Then
there are a Weinstein homotopy `t ↦ (σt t, Xt t, ft t)` from `(S.σ, S.X, S.f)`, a smooth positive
`κ : [0, 1] → ℝ` with `κ 0 = 1`, and a level `c₁` with `max c' S.c'' ≤ c₁ < c` such that:
* on `{f₀ ≥ c₁}`, the form at time `t` is `κ t • S.σ`, and the field and the function are `S.X`
  and `S.f`;
* every critical point of every `ft t` is a critical point of `S.f`;
* every regular value of `S.f` outside `Ioc S.a c₁` is a regular value of every `ft t`;
* for a level `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in an
  open set `O'` on which `(σt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for some almost
  complex structure `J'`. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn [T2Space M]
    (S : SteinStage ω₀ X₀ f₀) {c' c : ℝ} (hc' : c' < c) (hSc : S.c'' < c)
    (hnd : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'',
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' ⊆ f₀ ⁻¹' Iio c')
    (hinj : InjOn f₀ (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'')) :
    ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = S.σ ∧ Xt 0 = S.X ∧ ft 0 = S.f ∧
      max c' S.c'' ≤ c₁ ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f₀ x → (σt t).val x = κ t • S.σ.val x ∧ Xt t x = S.X x ∧ ft t x = S.f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) S.f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v → v ∉ Ioc S.a c₁ →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v) ∧
      ∃ (l₁ : ℝ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
        l₁ < c₁ ∧ ft 1 ⁻¹' Iio l₁ ⊆ O' ∧ criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁ ∧
        IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O' := by
  obtain ⟨n, hn⟩ : ∃ n, (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  -- The critical points above `c''` lie below `c'`, so are finitely many.
  have hfin : (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').Finite :=
    (S.finite_criticalPoints_inter_preimage_Ioc c').subset
      fun x hx ↦ ⟨hx.1, hx.2, le_of_lt (hcrit hx)⟩
  rcases (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').eq_empty_or_nonempty with h0 | hne
  · exact S.exists_isWeinsteinHomotopy_isSteinStructureOn_of_eq_empty hc' hSc h0
  -- The lowest critical point `p` above `c''`, and a regular level `b` just above it.
  obtain ⟨p, hp, b, hbc, hbreg, hcritb⟩ :=
    exists_isRegularValue_criticalPoints_inter_preimage_Ioc_eq_singleton hfin hne
      (fun x hx ↦ (hcrit hx).out.trans hc') hinj
  obtain ⟨s, δ, hδ, hδc, hnext⟩ := S.exists_steinSublevelStep (hnd p hp) hp.2 hbreg hcritb
  have hρ := s.apply_lt_ρ 1
  have hpc'' := S.apply_lt_c''_of_steinSublevelStep hp.2 s
  have hcp : S.c'' < f₀ p := hp.2
  have hSf : S.f p = f₀ p := S.f_apply_of_le hcp.le
  have hal : S.a < s.ρ 1 + δ / 2 := by
    linarith [S.a_lt_l, S.l_le_c'']
  obtain ⟨hl'O, hl'reg, hl'crit⟩ := hnext (s.ρ 1 + δ / 2) ⟨by linarith, by linarith⟩
  set S' := S.next hp.2 s hal (by linarith) hl'O hl'reg hl'crit
  have hS'c : S'.c'' = s.c'' := next_c'' ..
  -- The critical points above the level `c''` of the next stage are those above `c''`, but `p`.
  have hsub : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S'.c'' ⊆
      criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' :=
    fun x hx ↦ ⟨hx.1, hp.2.out.trans (hpc''.trans (hS'c ▸ hx.2))⟩
  have hlt : (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S'.c'').ncard < n := by
    rw [← hn]
    exact ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
      ⟨p, hp, fun h ↦ (lt_irrefl _) (hpc''.trans (hS'c ▸ h.2))⟩) hfin
  refine S.exists_isWeinsteinHomotopy_isSteinStructureOn_of_steinSublevelStep hp.2 s ?_
  simpa only [S', next_σ, next_X, next_f, next_c'', next_a] using
    ih _ hlt S' (hS'c ▸ s.c''_lt.trans hbc) (fun x hx ↦ hnd x (hsub hx)) (hsub.trans hcrit)
      (hinj.mono hsub) rfl

end SteinStage

end SymplecticGeometry

end
