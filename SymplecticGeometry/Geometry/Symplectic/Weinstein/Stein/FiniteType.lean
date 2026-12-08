/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Stage
import Mathlib.Data.Set.Card
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.BirthDeath
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.CriticalValue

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
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints`: for a
  Weinstein structure with every critical point below a level `a`, a homotopy with the form fixed
  and nothing moved on `{f ≥ a}` to a Morse function with distinct critical values.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset`:
  for a Weinstein structure `(ω, X, f)` all of whose critical points lie below a level `c`, a
  homotopy from `(ω, X, f)` as in the first item, ending Stein around a sublevel that holds every
  critical point and only scaling the form above a level `c₁ < c`.

The proof of the first item is an induction on the number of critical points of `f₀` above
`c''`, which is finite since they lie in a compact band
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

For a Weinstein structure `(ω, X, f)` with its critical points in `{f < c}`, these are finitely
many, so they lie below some `c' < c` (by the argument of Tau Ceti's
`TauCeti.IsMorse.exists_lt_forall_lt`, there on a compact manifold). The removal of the
birth–death points (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`) followed by the
separation of the
critical values (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_injOn_criticalPoints`), both
fixed off `{f < c'}`, make `f` Morse with distinct critical values without changing it on
`{f ≥ c'}`; the induction then runs from `SymplecticGeometry.SteinStage.init`, whose Stein open
set is empty, at a level below every value of the function.

This is the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step, for a
point as the parameter space, stopped after finitely many critical levels; the library uses it
for Theorem 17 of [Giroux2017], the case of a Weinstein domain.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section C
-/

public section

open scoped Manifold Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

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

namespace IsWeinsteinStructure

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **A Morse function with distinct critical values, fixed above a level.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold all of whose critical points lie in `{f < a}`, and
`ε > 0`. There is a Weinstein homotopy `t ↦ (ω, Xt t, Ft t)` from `(ω, X, f)`, with the form
fixed, such that:
* on `{f ≥ a}`, every `Xt t` is `X` and every `Ft t` is `f`;
* `|Ft t - f| < ε` everywhere;
* every critical point of every `Ft t` is a critical point of `f`;
* every regular value of `f` above `a + ε` is a regular value of every `Ft t`;
* `Ft 1` is a Morse function taking pairwise distinct values at its critical points. -/
theorem exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {a : ℝ} (ha : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (Ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft ∧ Xt 0 = X ∧ Ft 0 = f ∧
      (∀ t x, a ≤ f x → Xt t x = X x ∧ Ft t x = f x) ∧ (∀ t x, |Ft t x - f x| < ε) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (Ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v → a + ε < v →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (Ft t) v) ∧
      IsMorse 𝓘(ℝ, E) (Ft 1) ∧ InjOn (Ft 1) (criticalPoints 𝓘(ℝ, E) (Ft 1)) := by
  set U := f ⁻¹' Iio a
  have hU : IsOpen U := isOpen_Iio.preimage hW.isGeneralizedMorse.contMDiff.continuous
  obtain ⟨b, hb, hb', -, hbreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_notMem hW.isProperMap
      (bddAbove_empty (α := ℝ))
  -- Remove the birth–death points, then separate the critical values, both off `U` and within
  -- `ε / 2`.
  obtain ⟨X₁, F₁, hH₁, hX₁0, hF₁0, hoff₁, hε₁, hreg₁, hcrit₁, hmorse₁⟩ :=
    hW.exists_isWeinsteinHomotopy_isMorse hb hb' hbreg hU (fun _ ⟨φ⟩ ↦ ha φ.mem_criticalPoints)
      (half_pos hε)
  obtain ⟨F₂, hH₂, hF₂0, hoff₂, hε₂, -, hcrit₂, hmorse₂, hinj⟩ :=
    (hH₁.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_injOn_criticalPoints hb hb'
      (fun k ↦ hreg₁ k 1) hU ((hcrit₁ 1).trans ha) (half_pos hε)
  have hF₂f (t : unitInterval) (x : M) (hx : x ∉ U) : F₂ t x = f x :=
    (hoff₂ t x hx).trans (hoff₁ 1 x hx).2
  have hF₁ε (t : unitInterval) (x : M) : |F₁ t x - f x| < ε :=
    (hε₁ t x).trans (half_lt_self hε)
  have hF₂ε (t : unitInterval) (x : M) : |F₂ t x - f x| < ε := by
    have := abs_sub_lt_iff.1 (hε₂ t x)
    have := abs_sub_lt_iff.1 (hε₁ 1 x)
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  -- A function equal to `f` off `U` and within `ε` of it has the regular values of `f` above
  -- `a + ε`, and maps `U` below `a + ε`.
  have hreg (g : M → ℝ) (h₁ : ∀ x ∉ U, g x = f x) (h₂ : ∀ x, |g x - f x| < ε) {v : ℝ}
      (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v) (hav : a + ε < v) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g v := by
    refine hv.of_eqOn_of_le hav (fun x hx ↦ h₁ x fun h ↦ ?_) fun x hx ↦ ?_
    · have : a + ε < f x := hx
      have : f x < a := h
      linarith
    · by_cases hxU : x ∈ U
      · have : f x < a := hxU
        linarith [(abs_sub_lt_iff.1 (h₂ x)).1]
      · rw [h₁ x hxU]
        exact hx
  have hUS (g : M → ℝ) (h₂ : ∀ x, |g x - f x| < ε) : g '' U ⊆ Iic (a + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    have : f x < a := hx
    exact mem_Iic.2 (by linarith [(abs_sub_lt_iff.1 (h₂ x)).1])
  obtain ⟨hG, -, hGoff, -, hGreg⟩ := hH₁.trans_of_isRegularValue_of_notMem (C := U) (K := U)
    hH₂ rfl rfl hF₂0.symm bddAbove_Iic
    (fun t x hx ↦ ⟨rfl, by rw [(hoff₁ t x hx).1, hX₁0], by rw [(hoff₁ t x hx).2, hF₁0]⟩)
    (fun t x hx ↦ ⟨rfl, rfl, by rw [hoff₂ t x hx, hF₂0]⟩) (fun t ↦ hUS _ (hF₁ε t))
    (fun t ↦ hUS _ (hF₂ε t))
    (fun v hv hvS t ↦ hreg _ (fun x hx ↦ (hoff₁ t x hx).2) (hF₁ε t) (hF₁0 ▸ hv) (not_le.1 hvS))
    (fun v hv hvS t ↦ hreg _ (hF₂f t) (hF₂ε t) (hF₁0 ▸ hv) (not_le.1 hvS))
  rw [collaredConcat_const] at hG
  refine ⟨_, _, hG, by simp [hX₁0], by simp [hF₁0], fun t x hx ↦ ?_,
    collaredConcat_mem (s := {g : M → ℝ | ∀ x, |g x - f x| < ε}) hF₁ε hF₂ε,
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f}) hcrit₁
      fun t ↦ (hcrit₂ t).trans (hcrit₁ 1),
    fun v hv hav ↦ hGreg v (hF₁0 ▸ hv) hav.not_ge,
    by simpa only [collaredConcat_one] using hmorse₂ hmorse₁,
    by simpa only [collaredConcat_one] using hinj⟩
  obtain ⟨-, h₂, h₃⟩ := hGoff t x fun h ↦ (show f x < a from h.elim id id).not_ge hx
  exact ⟨h₂.trans (congrFun hX₁0 x), h₃.trans (congrFun hF₁0 x)⟩

/-- **A Stein structure around every critical point.** Let `(ω, X, f)` be a Weinstein structure
on a Hausdorff manifold all of whose critical points lie in `{f < c}`. Then there are a Weinstein
homotopy `t ↦ (ωt t, Xt t, ft t)` from `(ω, X, f)`, a smooth positive `κ : [0, 1] → ℝ` with
`κ 0 = 1`, and a level `c₁ < c` such that:
* on `{f ≥ c₁}`, the form at time `t` is `κ t • ω`, and the field and the function are `X` and
  `f`;
* every critical point of every `ft t` is a critical point of `f`;
* for a level `l < c₁`, every critical point of `ft 1` lies in `{ft 1 < l}`, which lies in an open
  set `O` on which `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for some almost complex
  structure `J`. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset
    [T2Space M] (hW : IsWeinsteinStructure ω X f) {c : ℝ}
    (hc : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio c) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = ω ∧ Xt 0 = X ∧ ft 0 = f ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f x →
        (ωt t).val x = κ t • ω.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      ∃ (l : ℝ) (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O : Opens M),
        l < c₁ ∧ ft 1 ⁻¹' Iio l ⊆ O ∧
        criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l ∧
        IsSteinStructureOn J (ωt 1) (Xt 1) (ft 1) O := by
  have := hW.isProperMap.sigmaCompactSpace
  -- A level `c' < c` above every critical value: the critical points are finitely many, since
  -- they lie in a compact sublevel.
  obtain ⟨B, hB⟩ := hW.bddBelow
  have hfin : (criticalPoints 𝓘(ℝ, E) f).Finite :=
    (hW.isGeneralizedMorse.finite_criticalPoints_inter
      (hW.isProperMap.isCompact_preimage (isCompact_Icc (a := B) (b := c)))).subset
      fun x hx ↦ ⟨hx, hB ⟨x, rfl⟩, le_of_lt (hc hx)⟩
  have h : ∀ᶠ c' in 𝓝[<] c, ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < c' :=
    hfin.eventually_all.2 fun _ hx ↦ nhdsWithin_le_nhds (lt_mem_nhds (hc hx))
  obtain ⟨c', hc', hc'c⟩ := (h.and self_mem_nhdsWithin).exists
  replace hc' : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio c' := fun x hx ↦ mem_Iio.2 (hc' x hx)
  replace hc'c : c' < c := mem_Iio.1 hc'c
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, c' + ε < c := ⟨(c - c') / 2, by linarith, by linarith⟩
  -- A Morse function with distinct critical values, equal to `f` on `{f ≥ c'}`.
  obtain ⟨X₁, F, hH₁, hX₁0, hF0, habove₁, hFε, hcrit₁, hreg₁, hmorse, hinj⟩ :=
    hW.exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints hc' hε
  have hW₁ : IsWeinsteinStructure ω (X₁ 1) (F 1) := hH₁.isWeinsteinStructure 1
  have hcritF : criticalPoints 𝓘(ℝ, E) (F 1) ⊆ F 1 ⁻¹' Iio (c' + ε) := fun x hx ↦ by
    have : f x < c' := hc' (hcrit₁ 1 hx)
    exact show F 1 x < c' + ε by linarith [(abs_sub_lt_iff.1 (hFε 1 x)).1]
  -- The finite induction from the first stage, Stein on the empty open set below every value.
  obtain ⟨J, -⟩ := hW.isSymplectic.isNondegenerate.exists_compatible
  obtain ⟨B₁, hB₁⟩ := hW₁.bddBelow
  have hl (x : M) : min B₁ c - 1 < F 1 x := by
    linarith [min_le_left B₁ c, hB₁ ⟨x, rfl⟩]
  have hlc : min B₁ c - 1 < c := by linarith [min_le_right B₁ c]
  have h := (SteinStage.init hW₁ J (by linarith : min B₁ c - 1 - 1 < min B₁ c - 1)
    hl).exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn hεc (by simpa using hlc)
    (fun x hx ↦ hmorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx.1))
    (fun x hx ↦ hcritF hx.1) (hinj.mono inter_subset_left)
  simp only [SteinStage.init_σ, SteinStage.init_X, SteinStage.init_f, SteinStage.init_a,
    SteinStage.init_c''] at h
  obtain ⟨σt, Xt, ft, κ, c₁, hH, hσ0, hX0, hf0, hc₁, hc₁c, hκ, hκ0, hκpos, habove, hcritH,
    hregH, l, J', O', hl₁, hO', hcritl, hS₁⟩ := h
  have hc''c₁ : c' + ε ≤ c₁ := (le_max_left _ _).trans hc₁
  obtain ⟨hG, -⟩ := hH₁.trans_of_isRegularValue hH hσ0.symm hX0.symm hf0.symm
    hW.isGeneralizedMorse hW.isProperMap (bddAbove_Iic (a := c₁))
    (fun v hv hvc ↦ hreg₁ v hv (hc''c₁.trans_lt (not_le.1 hvc)))
    fun v hv hvc ↦ hregH v (hreg₁ v hv (hc''c₁.trans_lt (not_le.1 hvc)) 1) fun h ↦ hvc h.2
  refine ⟨_, _, _, collaredConcat (fun _ ↦ 1) κ, c₁, hG, by simp, by simp [hX₁0],
    by simp [hF0], hc₁c, contMDiff_const.collaredConcat hκ (by simp [hκ0]) (by simp), by simp,
    fun t ↦ mem_Ioi.1 (collaredConcat_mem (s := Ioi (0 : ℝ)) (fun _ ↦ mem_Ioi.2 one_pos)
      (fun t ↦ mem_Ioi.2 (hκpos t)) t), fun t x hx ↦ ?_,
    collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f}) hcrit₁
      fun t ↦ (hcritH t).trans (hcrit₁ 1),
    l, J', O', hl₁, by rw [collaredConcat_one]; exact hO',
    by rw [collaredConcat_one]; exact hcritl, by simpa only [collaredConcat_one] using hS₁⟩
  -- Above `c₁`, the first homotopy fixes everything, and the induction scales the form.
  have hx' : c' ≤ f x := by linarith
  obtain ⟨hX₁x, hFx⟩ := habove₁ 1 x hx'
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · simp only [collaredConcat_of_le ht]
    exact ⟨(one_smul _ _).symm, habove₁ _ x hx'⟩
  · simp only [collaredConcat_of_lt ht]
    obtain ⟨h₁, h₂, h₃⟩ := habove (collaredSecondHalf le_rfl t) x (hFx ▸ hx)
    exact ⟨h₁, h₂.trans hX₁x, h₃.trans hFx⟩

end IsWeinsteinStructure

end SymplecticGeometry

end
