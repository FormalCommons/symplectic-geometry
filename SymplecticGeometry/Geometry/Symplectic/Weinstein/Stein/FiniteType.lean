/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Handle
import Mathlib.Data.Set.Card
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic

/-!
# A Stein structure after finitely many critical levels

Let `(σ, X, f)` be a Weinstein structure that is already the Stein structure of `f`, for an
almost complex structure `J`, on an open set around a regular sublevel `{f ≤ l}`, and suppose that
the critical points of `f` above `l` are nondegenerate, lie below a level `c'`, and have pairwise
distinct values. Then finitely many steps across one critical level each
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel`, in
`Weinstein/Stein/Handle.lean`), glued one after the other, give a Weinstein homotopy that ends as
a Stein structure around a sublevel holding every critical point, and that above a level
`c₁ < c` only scales the form by a smooth positive factor `κ t`.

## Main declarations

* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn`: the homotopy
  above, together with its barriers: every regular value of `f` outside `Ioc a c₁` stays a
  regular value of every function of the homotopy.

The proof is an induction on the number of critical points of `f` in `{f ≥ l}`, which is finite
since they lie in the compact band `{l ≤ f ≤ c'}`. Each step crosses the lowest one, `p`, up to a
level `b` below the next critical value (or below `c` after the last), hands the next level to the
induction hypothesis through
`SymplecticGeometry.SteinSublevelStep.exists_pos_forall_mem_Ioo_preimage_Iic_subset`, and glues
by `IsWeinsteinHomotopy.trans_of_isRegularValue`, whose barriers are
`SymplecticGeometry.SteinSublevelStep.isRegularValue_ft`. The factor `κ` is built along the
induction: the concatenation of `t ↦ exp (μ t)`, for the constant `μ` of the step, with `exp μ`
times the factor of the remaining steps, so that it is smooth by `ContMDiff.collaredConcat`. This
follows the induction in the proof of Theorem 13.6 of [CieliebakEliashberg2012], stopped after
finitely many critical levels; the library uses it for Theorem 17 of [Giroux2017], the case of a
Weinstein domain.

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

/-- **A Stein structure after finitely many critical levels.** Let `(σ, X, f)` be a Weinstein
structure on a Hausdorff manifold which is the Stein structure of `f` for an almost complex
structure `J` on an open set `O ⊇ {f ≤ l}`, `l` a regular value of `f`, and let `a < l` and
`c' < c` with `l < c`. Suppose that the critical points of `f` in `{f ≥ l}` are nondegenerate,
lie in `{f < c'}`, and have pairwise distinct values. Then there are a Weinstein homotopy
`t ↦ (σt t, Xt t, ft t)` from `(σ, X, f)`, a smooth positive `κ : [0, 1] → ℝ` with `κ 0 = 1`, and
a level `c₁ ∈ [c', c)` such that:
* on `{f ≥ c₁}`, the form at time `t` is `κ t • σ`, and the field and the function are `X`
  and `f`;
* every critical point of every `ft t` is a critical point of `f`;
* every regular value of `f` outside `Ioc a c₁` is a regular value of every `ft t`;
* for a level `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in an
  open set `O'` on which `(σt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for some almost
  complex structure `J'`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_injOn
    [T2Space M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ} {O : Opens M}
    (hW : IsWeinsteinStructure σ X f) (hS : IsSteinStructureOn J σ X f O) {l a c' c : ℝ}
    (hlO : f ⁻¹' Iic l ⊆ O) (hl : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f l) (ha : a < l) (hlc : l < c)
    (hc' : c' < c)
    (hnd : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l,
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l ⊆ f ⁻¹' Iio c')
    (hinj : InjOn f (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l)) :
    ∃ (σt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ)
      (κ : unitInterval → ℝ) (c₁ : ℝ),
      IsWeinsteinHomotopy σt Xt ft ∧ σt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧ c' ≤ c₁ ∧ c₁ < c ∧
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ ∧ κ 0 = 1 ∧ (∀ t, 0 < κ t) ∧
      (∀ t x, c₁ ≤ f x → (σt t).val x = κ t • σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ v, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v → v ∉ Ioc a c₁ →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v) ∧
      ∃ (l₁ : ℝ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (O' : Opens M),
        l₁ < c₁ ∧ ft 1 ⁻¹' Iio l₁ ⊆ O' ∧ criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁ ∧
        IsSteinStructureOn J' (σt 1) (Xt 1) (ft 1) O' := by
  -- The critical points above `l` lie in the compact band `{l ≤ f ≤ c'}`, so are finitely many.
  have hfin : (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l).Finite :=
    (hW.isGeneralizedMorse.finite_criticalPoints_inter
      (hW.isProperMap.isCompact_preimage (isCompact_Icc (a := l) (b := c')))).subset
      fun x hx ↦ ⟨hx.1, hx.2, (hcrit hx).le⟩
  obtain ⟨n, hn⟩ : ∃ n, (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing σ X f J O l with
  | _ n ih =>
  rcases (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l).eq_empty_or_nonempty with h0 | hne
  · -- No critical point above `l`: the constant homotopy.
    refine ⟨fun _ ↦ σ, fun _ ↦ X, fun _ ↦ f, fun _ ↦ 1, max c' ((l + c) / 2),
      IsWeinsteinHomotopy.refl hW, rfl, rfl, rfl, le_max_left _ _, max_lt hc' (by linarith),
      contMDiff_const, rfl, fun _ ↦ one_pos, fun t x _ ↦ ⟨(one_smul _ _).symm, rfl, rfl⟩,
      fun _ ↦ subset_rfl, fun v hv _ _ ↦ hv, l, J, O,
      (by linarith : l < (l + c) / 2).trans_le (le_max_right _ _),
      fun x hx ↦ hlO (le_of_lt hx), fun x hx ↦ ?_, hS⟩
    exact lt_of_not_ge fun h ↦ (eq_empty_iff_forall_notMem.1 h0 x) ⟨hx, h⟩
  -- The lowest critical point `p` above `l`.
  obtain ⟨p, hp, hpmin⟩ := exists_min_image _ f hfin hne
  have hlp : l ≤ f p := hp.2
  have hpc : f p < c := (hcrit hp).trans hc'
  have hfcont : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  -- A level `b ∈ (f p, c)` below every critical value above `f p`.
  obtain ⟨b, ⟨hpb, hbc⟩, hbgap⟩ : ∃ b ∈ Ioo (f p) c,
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l, f q ≤ f p ∨ b < f q := by
    obtain ⟨v, hv, hvmin⟩ := exists_min_image
      (insert c (f '' (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l) ∩ Ioi (f p))) id
      (((hfin.image f).inter_of_left _).insert c) (insert_nonempty _ _)
    have hpv : f p < v := by
      rcases hv with rfl | ⟨-, hv⟩
      exacts [hpc, hv]
    have hvc : v ≤ c := hvmin c (mem_insert _ _)
    refine ⟨(f p + v) / 2, ⟨by linarith, by linarith⟩, fun q hq ↦ ?_⟩
    refine (le_or_gt (f q) (f p)).imp_right fun h ↦ ?_
    have hvq : v ≤ f q := hvmin (f q) (mem_insert_of_mem _ ⟨mem_image_of_mem f hq, h⟩)
    linarith
  -- So `p` is the only critical point with value in `[l, b]`, and `b` is a regular value.
  have hcritb : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc l b = {p} := by
    refine Subset.antisymm (fun q ⟨hq, hql, hqb⟩ ↦ ?_)
      (singleton_subset_iff.2 ⟨hp.1, hlp, hpb.le⟩)
    have hq' : q ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l := ⟨hq, hql⟩
    exact hinj hq' hp (le_antisymm ((hbgap q hq').resolve_right hqb.not_gt) (hpmin q hq'))
  have hbreg : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b := by
    refine isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨q, hq, hqb⟩
    have hlq : l ≤ f q := by rw [hqb]; linarith
    rcases hbgap q ⟨hq, hlq⟩ with h | h <;> linarith
  -- The step across `f p`, and the next level `l'`.
  obtain ⟨s⟩ := hW.exists_isWeinsteinHomotopy_isSteinStructureOn_sublevel hS hlO hl hbreg
    (hnd p hp) hcritb ha
  obtain ⟨δ, hδ, hδc, hnext⟩ := s.exists_pos_forall_mem_Ioo_preimage_Iic_subset hcritb
  obtain ⟨hl'O, hl'reg, hl'crit⟩ := hnext (s.ρ 1 + δ / 2) ⟨by linarith, by linarith⟩
  have hρ := s.apply_lt_ρ 1
  have hc''b := s.c''_lt
  have hfeq (x : M) (hx : b < f x) : s.ft 1 =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem ((isOpen_Ioi.preimage hfcont).mem_nhds (hc''b.trans hx))
      fun y hy ↦ s.ft_apply_of_le 1 (le_of_lt hy)
  have hft (x : M) (hx : x ∈ criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici (s.ρ 1 + δ / 2)) :
      x ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l ∧ b < f x ∧ s.ft 1 x = f x := by
    rw [hl'crit] at hx
    exact ⟨⟨hx.1, hlp.trans (hpb.trans hx.2).le⟩, hx.2, s.ft_apply_of_le 1 (hc''b.trans hx.2).le⟩
  -- The critical points left above `l'` are those of `f` above `b`: fewer than before.
  have hlt : (criticalPoints 𝓘(ℝ, E) (s.ft 1) ∩ s.ft 1 ⁻¹' Ici (s.ρ 1 + δ / 2)).ncard < n := by
    rw [hl'crit, ← hn]
    have hsub : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioi b ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ici l :=
      fun x hx ↦ ⟨hx.1, hlp.trans (hpb.trans hx.2).le⟩
    exact ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
      ⟨p, hp, fun h ↦ (lt_irrefl _) (hpb.trans h.2)⟩) hfin
  obtain ⟨σt, Xt, ft, κ, c₁, hH, hσ0, hX0, hf0, hc'c₁, hc₁c, hκ, hκ0, hκpos, habove, hcritH,
      hregH, l₁, J', O', hl₁, hO', hcrit₁, hS₁⟩ :=
    ih _ hlt (hW := s.isWeinsteinHomotopy.isWeinsteinStructure 1) (hS := s.isSteinStructureOn)
      (hlO := hl'O) (hl := hl'reg) (ha := by linarith) (hlc := by linarith)
      (hnd := fun x hx ↦ (hnd x (hft x hx).1).congr_of_eventuallyEq (hfeq x (hft x hx).2.1).symm)
      (hcrit := fun x hx ↦ by
        rw [mem_preimage, (hft x hx).2.2]
        exact hcrit (hft x hx).1)
      (hinj := fun x hx y hy hxy ↦ by
        rw [(hft x hx).2.2, (hft y hy).2.2] at hxy
        exact hinj (hft x hx).1 (hft y hy).1 hxy)
      (hfin := hfin.subset fun x hx ↦ (hft x hx).1) (hn := rfl)
  -- Glue the step and the homotopy of the induction hypothesis.
  have hbar (v : ℝ) (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v) (hvS : v ∉ Ioc a (max s.c'' c₁))
      (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) v :=
    s.isRegularValue_ft hv (fun h ↦ hvS ⟨h.1, h.2.trans (le_max_left _ _)⟩) t
  obtain ⟨hG, hGreg⟩ := s.isWeinsteinHomotopy.trans_of_isRegularValue hH hσ0.symm hX0.symm
    hf0.symm hW.isGeneralizedMorse hW.isProperMap bddAbove_Ioc hbar
    fun v hv hvS ↦ hregH v (hbar v hv hvS 1) fun h ↦ hvS ⟨h.1, h.2.trans (le_max_right _ _)⟩
  have hexp : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ Real.exp (s.μ * t) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul contMDiff_subtypeVal_Icc)
  refine ⟨collaredConcat s.σt σt, collaredConcat s.Xt Xt, collaredConcat s.ft ft,
    collaredConcat (fun t ↦ Real.exp (s.μ * t)) fun t ↦ Real.exp s.μ * κ t, max s.c'' c₁, hG,
    by rw [collaredConcat_zero, s.σt_zero], by rw [collaredConcat_zero, s.Xt_zero],
    by rw [collaredConcat_zero, s.ft_zero], le_max_of_le_right hc'c₁,
    max_lt (hc''b.trans hbc) hc₁c,
    hexp.collaredConcat (contMDiff_const.mul hκ) (by simp [hκ0]) (by simp),
    by simp, collaredConcat_mem (s := Ioi 0) (fun _ ↦ Real.exp_pos _)
      fun t ↦ mul_pos (Real.exp_pos _) (hκpos t), fun t x hx ↦ ?_, fun t ↦ ?_, hGreg, l₁, J', O',
    hl₁.trans_le (le_max_right _ _),
    by rw [collaredConcat_one]; exact hO', by rw [collaredConcat_one]; exact hcrit₁,
    by rw [collaredConcat_one, collaredConcat_one, collaredConcat_one]; exact hS₁⟩
  · -- Above `max c'' c₁`, the step scales the form by `exp (μ t)`, then the rest by `κ t`.
    have hx'' : s.c'' ≤ f x := (le_max_left _ _).trans hx
    have hx₁ : c₁ ≤ s.ft 1 x := by
      rw [s.ft_apply_of_le 1 hx'']
      exact (le_max_right _ _).trans hx
    simp only [collaredConcat_def]
    split_ifs
    · exact ⟨s.σt_apply_of_le _ hx'', s.Xt_apply_of_le _ hx'', s.ft_apply_of_le _ hx''⟩
    · obtain ⟨h₁, h₂, h₃⟩ := habove _ x hx₁
      refine ⟨?_, h₂.trans (s.Xt_apply_of_le 1 hx''), h₃.trans (s.ft_apply_of_le 1 hx'')⟩
      rw [h₁, s.σt_apply_of_le 1 hx'', smul_smul, Set.Icc.coe_one, mul_one, mul_comm]
  · -- Neither the step nor the rest creates a critical point.
    simp only [collaredConcat_def]
    split_ifs
    exacts [s.criticalPoints_subset _, (hcritH _).trans (s.criticalPoints_subset 1)]

end SymplecticGeometry

end
