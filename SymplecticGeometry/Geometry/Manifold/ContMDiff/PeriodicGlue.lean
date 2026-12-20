/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic

/-!
# Smooth maps glued along a periodic subdivision of the line

Let `τ 0 < τ 1 < ⋯ < τ n = τ 0 + 1` subdivide a period of the `t`-line into the strips
`ℝ × [τ i, τ (i + 1)]` of `ℝ × ℝ`, and let `h i : ℝ × ℝ → M` be smooth near the `i`-th strip,
with `h i` and `h (i + 1)` equal on the line `t = τ (i + 1)` where they meet, and `h (n - 1)` on
`t = τ n` equal to `h 0` on `t = τ 0`. Such pieces need not glue to a smooth map, since their
`t`-derivatives may differ along the cuts. They do once `t` is reparametrized on each strip
`[a, b]` by `SymplecticGeometry.stripReparam a b`, the map
`t ↦ a + (b - a) ρ ((t - a) / (b - a))` built from Tau Ceti's collared smooth transition `ρ`
(`TauCeti.collaredSmoothTransition`, which is `0` up to `1 / 4`, `1` from `3 / 4` on, monotone
and with values in `[0, 1]`). For `a < b` it takes `[a, b]` into itself, is the constant `a`
on the first quarter of `[a, b]` and the constant `b` on the last, so near each cut the
reparametrized pieces do not depend on `t`, and two pieces that agree on the cut agree near it.

The glued map `SymplecticGeometry.periodicGlue τ h` is `h i (r, stripReparam (τ i) (τ (i + 1)) t)`
on the `i`-th strip, extended to all `t` with period one. To find the strip of a point, the file
also shows that the half-open intervals `[τ i, τ (i + 1))` of a monotone `τ` partition
`[τ 0, τ n)`.

## Main results

* `SymplecticGeometry.contDiff_stripReparam`, `SymplecticGeometry.stripReparam_mem_Icc`,
  `SymplecticGeometry.monotone_stripReparam`, `SymplecticGeometry.stripReparam_of_le`,
  `SymplecticGeometry.stripReparam_of_ge`, `SymplecticGeometry.hasDerivAt_stripReparam`,
  `SymplecticGeometry.deriv_stripReparam_mem_Icc`: the reparametrization of a strip.
* `Fin.exists_mem_Ico_castSucc_succ`, `Monotone.eq_of_mem_Ico_castSucc_succ`: the strips of a
  subdivision cover it and are disjoint.
* `SymplecticGeometry.periodicGlue_add_intCast`: the glued map has period one in `t`.
* `SymplecticGeometry.periodicGlue_eq_of_mem_Icc`: on each translate of a closed strip the glued
  map is the piece of that strip composed with the reparametrization.
* `SymplecticGeometry.contMDiff_periodicGlue`: the glued map is `C^k` where the pieces are.
-/

public section

open Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-! ### The reparametrization of a strip -/

/-- The reparametrization `t ↦ a + (b - a) ρ ((t - a) / (b - a))` of the interval `[a, b]`, `ρ`
the collared smooth transition. For `a ≤ b` it is monotone with values in `[a, b]`, and for `a < b`
it is the constant `a` on `t ≤ a + (b - a) / 4` and the constant `b` on `b - (b - a) / 4 ≤ t`. -/
noncomputable def stripReparam (a b t : ℝ) : ℝ :=
  a + (b - a) * collaredSmoothTransition ((t - a) / (b - a))

theorem stripReparam_def (a b t : ℝ) :
    stripReparam a b t = a + (b - a) * collaredSmoothTransition ((t - a) / (b - a)) := (rfl)

/-- The reparametrization of a strip is smooth. -/
theorem contDiff_stripReparam {k : WithTop ℕ∞} (hk : k ≤ ∞) (a b : ℝ) :
    ContDiff ℝ k (stripReparam a b) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_collaredSmoothTransition hk).comp
    ((contDiff_id.sub contDiff_const).div_const _)))

/-- The reparametrization of `[a, b]` takes its values in `[a, b]`. -/
theorem stripReparam_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : stripReparam a b t ∈ Icc a b := by
  obtain ⟨h₀, h₁⟩ := collaredSmoothTransition_mem ((t - a) / (b - a))
  rw [stripReparam_def]
  constructor <;> nlinarith

/-- The reparametrization of `[a, b]` is monotone. -/
theorem monotone_stripReparam {a b : ℝ} (hab : a ≤ b) : Monotone (stripReparam a b) :=
  fun s t hst ↦ by
    have h₁ : (s - a) / (b - a) ≤ (t - a) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hab)
    have h₂ := mul_le_mul_of_nonneg_left (monotone_collaredSmoothTransition h₁) (sub_nonneg.2 hab)
    rw [stripReparam_def, stripReparam_def]
    linarith

@[simp]
theorem stripReparam_left (a b : ℝ) : stripReparam a b a = a := by
  simp [stripReparam_def]

@[simp]
theorem stripReparam_right (a b : ℝ) : stripReparam a b b = b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [stripReparam_def, div_self (sub_ne_zero.2 hab.symm)]

/-- On the first quarter of `[a, b]`, the reparametrization of `[a, b]` is the constant `a`. -/
theorem stripReparam_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a + (b - a) / 4) :
    stripReparam a b t = a := by
  rw [stripReparam_def, collaredSmoothTransition_eq_zero_of_le, mul_zero, add_zero]
  rw [div_le_iff₀ (sub_pos.2 hab)]
  linarith

/-- On the last quarter of `[a, b]`, the reparametrization of `[a, b]` is the constant `b`. -/
theorem stripReparam_of_ge {a b t : ℝ} (hab : a < b) (ht : b - (b - a) / 4 ≤ t) :
    stripReparam a b t = b := by
  rw [stripReparam_def, collaredSmoothTransition_eq_one_of_ge, mul_one, add_sub_cancel]
  rw [le_div_iff₀ (sub_pos.2 hab)]
  linarith

/-- For `a ≠ b`, the derivative of the reparametrization of `[a, b]` at `t` is the derivative of
the collared smooth transition at `(t - a) / (b - a)`. -/
theorem hasDerivAt_stripReparam {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (stripReparam a b) (deriv collaredSmoothTransition ((t - a) / (b - a))) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hψ := ((contDiff_collaredSmoothTransition (n := 1) (by simp)).differentiable one_ne_zero
    ((t - a) / (b - a))).hasDerivAt
  have h := ((hψ.comp t (((hasDerivAt_id t).sub_const a).div_const (b - a))).const_mul
    (b - a)).const_add a
  have e : stripReparam a b = fun x ↦ a + (b - a) *
      (collaredSmoothTransition ∘ fun x ↦ (id x - a) / (b - a)) x :=
    funext fun x ↦ stripReparam_def a b x
  rw [e]
  convert h using 1
  field_simp

/-- The derivative of the reparametrization of a strip lies in `[0, 4]`. -/
theorem deriv_stripReparam_mem_Icc (a b t : ℝ) : deriv (stripReparam a b) t ∈ Icc 0 4 := by
  rcases eq_or_ne a b with rfl | hab
  · have : stripReparam a a = fun _ ↦ a := funext fun t ↦ by simp [stripReparam_def]
    simp [this]
  · rw [(hasDerivAt_stripReparam hab t).deriv]
    exact deriv_collaredSmoothTransition_mem_Icc _

end SymplecticGeometry

section Strips

/-! ### Strips of a subdivision -/

variable {α : Type*} {n : ℕ} {τ : Fin (n + 1) → α}

/-- For `τ : Fin (n + 1) → α`, a point `s` with `τ 0 ≤ s < τ n` lies in some half-open interval
`[τ i, τ (i + 1))`. -/
theorem Fin.exists_mem_Ico_castSucc_succ [LinearOrder α] {s : α} (h₀ : τ 0 ≤ s)
    (hn : s < τ (Fin.last n)) : ∃ i : Fin n, s ∈ Ico (τ i.castSucc) (τ i.succ) := by
  by_contra hne
  simp only [not_exists, mem_Ico, not_and, not_lt] at hne
  have key : ∀ m (hm : m ≤ n), τ ⟨m, by omega⟩ ≤ s := by
    intro m
    induction m with
    | zero => exact fun _ ↦ h₀
    | succ m ih => exact fun hm ↦ hne ⟨m, by omega⟩ (ih (by omega))
  exact (key n le_rfl).not_gt hn

/-- For monotone `τ : Fin (n + 1) → α`, the half-open intervals `[τ i, τ (i + 1))` are pairwise
disjoint. -/
theorem Monotone.eq_of_mem_Ico_castSucc_succ [Preorder α] (hτ : Monotone τ) {s : α}
    {i j : Fin n} (hi : s ∈ Ico (τ i.castSucc) (τ i.succ))
    (hj : s ∈ Ico (τ j.castSucc) (τ j.succ)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl _ (((hτ (Fin.succ_le_castSucc_iff.2 h)).trans hj.1).trans_lt hi.2)
  · exact lt_irrefl _ (((hτ (Fin.succ_le_castSucc_iff.2 h)).trans hi.1).trans_lt hj.2)

end Strips

namespace SymplecticGeometry

/-! ### The glued map -/

section Glue

variable {M : Type*} {n : ℕ} [NeZero n] {τ : Fin (n + 1) → ℝ} {h : Fin n → ℝ × ℝ → M}

variable (τ h) in
/-- The map glued from pieces `h i : ℝ × ℝ → X` along the subdivision `τ` of a period of the
`t`-line: at `(r, t)`, with `s ∈ [τ 0, τ 0 + 1)` congruent to `t` modulo one and `s` in the strip
`[τ i, τ (i + 1))`, it is `h i (r, stripReparam (τ i) (τ (i + 1)) s)`. (Where no strip contains `s`,
which does not happen when `τ` subdivides `[τ 0, τ 0 + 1]`, it is `h 0 (r, s)`.) -/
noncomputable def periodicGlue {X : Type*} (h : Fin n → ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  if hs : ∃ i : Fin n, toIcoMod one_pos (τ 0) z.2 ∈ Ico (τ i.castSucc) (τ i.succ) then
    h hs.choose (z.1, stripReparam (τ hs.choose.castSucc) (τ hs.choose.succ)
      (toIcoMod one_pos (τ 0) z.2))
  else h 0 (z.1, toIcoMod one_pos (τ 0) z.2)

theorem periodicGlue_def {X : Type*} (h : Fin n → ℝ × ℝ → X) (z : ℝ × ℝ) :
    periodicGlue τ h z =
      if hs : ∃ i : Fin n, toIcoMod one_pos (τ 0) z.2 ∈ Ico (τ i.castSucc) (τ i.succ) then
        h hs.choose (z.1, stripReparam (τ hs.choose.castSucc) (τ hs.choose.succ)
          (toIcoMod one_pos (τ 0) z.2))
      else h 0 (z.1, toIcoMod one_pos (τ 0) z.2) := (rfl)

/-- The glued map has period one in `t`. -/
theorem periodicGlue_add_intCast {X : Type*} {h : Fin n → ℝ × ℝ → X} (r t : ℝ) (k : ℤ) :
    periodicGlue τ h (r, t + k) = periodicGlue τ h (r, t) := by
  have : toIcoMod one_pos (τ 0) (t + k) = toIcoMod one_pos (τ 0) t := by
    simpa using toIcoMod_add_intCast_mul one_pos (τ 0) t k
  simp only [periodicGlue_def, this]

/-- The glued map has period one in `t`. -/
theorem periodicGlue_add_one {X : Type*} {h : Fin n → ℝ × ℝ → X} (r t : ℝ) :
    periodicGlue τ h (r, t + 1) = periodicGlue τ h (r, t) := by
  simpa using periodicGlue_add_intCast (τ := τ) (h := h) r t 1

/-- On a half-open strip `[τ i, τ (i + 1))` of a monotone subdivision of `[τ 0, τ 0 + 1]`, the
glued map is `h i` composed with the reparametrization of the strip. -/
theorem periodicGlue_eq_of_mem_Ico {X : Type*} {h : Fin n → ℝ × ℝ → X} (hτ : Monotone τ)
    (hl : τ (Fin.last n) = τ 0 + 1) {i : Fin n} {r t : ℝ}
    (ht : t ∈ Ico (τ i.castSucc) (τ i.succ)) :
    periodicGlue τ h (r, t) = h i (r, stripReparam (τ i.castSucc) (τ i.succ) t) := by
  have hs : toIcoMod one_pos (τ 0) t = t :=
    (toIcoMod_eq_self _).2 ⟨(hτ (Fin.zero_le _)).trans ht.1,
      hl ▸ ht.2.trans_le (hτ (Fin.le_last _))⟩
  simp only [periodicGlue_def, hs]
  split_ifs with hex
  · rw [hτ.eq_of_mem_Ico_castSucc_succ hex.choose_spec ht]
  · exact absurd ⟨i, ht⟩ hex

variable (hτ : StrictMono τ) (hl : τ (Fin.last n) = τ 0 + 1)
  (hcut : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, h i (r, τ i.succ) = h j (r, τ j.castSucc))
  (hwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r, h i (r, τ (Fin.last n)) = h 0 (r, τ 0))
include hτ hl hcut hwrap

/-- On each translate by an integer `k` of a closed strip `[τ i, τ (i + 1)]`, the glued map is
`h i` composed with the reparametrization of the strip. -/
theorem periodicGlue_eq_of_mem_Icc (i : Fin n) (k : ℤ) {r t : ℝ}
    (ht : t ∈ Icc (τ i.castSucc + k) (τ i.succ + k)) :
    periodicGlue τ h (r, t) = h i (r, stripReparam (τ i.castSucc) (τ i.succ) (t - k)) := by
  have e := periodicGlue_add_intCast (τ := τ) (h := h) r (t - k) k
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨ht₁, ht₂⟩ : t - k ∈ Icc (τ i.castSucc) (τ i.succ) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  generalize t - k = s at ht₁ ht₂
  rcases ht₂.lt_or_eq with ht₂ | rfl
  · exact periodicGlue_eq_of_mem_Ico hτ.monotone hl ⟨ht₁, ht₂⟩
  rw [stripReparam_right]
  by_cases hi : i.succ = Fin.last n
  · rw [hi, hwrap i hi, hl, periodicGlue_add_one,
      periodicGlue_eq_of_mem_Ico (i := 0) hτ.monotone hl
        ⟨by simp, by simpa using hτ (Fin.castSucc_lt_succ (i := (0 : Fin n)))⟩]
    simp
  · have hlt : (i : ℕ) + 1 < n := by
      have := Fin.val_lt_last hi
      simpa using this
    have hj : i.succ = (⟨i + 1, hlt⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [hcut i _ hj, hj, periodicGlue_eq_of_mem_Ico hτ.monotone hl
      ⟨le_rfl, hτ Fin.castSucc_lt_succ⟩, stripReparam_left]

omit hτ in
/-- Each cut `τ i` is the right end of a strip `[τ j, τ (j + 1)]` translated by an integer, whose
piece meets `h i` there. -/
private theorem exists_left_strip (i : Fin n) :
    ∃ j : Fin n, ∃ k : ℤ, τ j.succ + k = τ i.castSucc ∧
      ∀ r, h j (r, τ j.succ) = h i (r, τ i.castSucc) := by
  by_cases hi : (i : ℕ) = 0
  · have := NeZero.ne n
    have hj : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    have hi0 : i = 0 := Fin.ext (by simpa using hi)
    refine ⟨⟨n - 1, by omega⟩, -1, ?_, fun r ↦ ?_⟩
    · rw [hj, hl, hi0]; simp
    · rw [hj, hwrap _ hj, hi0, Fin.castSucc_zero]
  · have hj : (⟨i - 1, by omega⟩ : Fin n).succ = i.castSucc := Fin.ext (by simp; omega)
    exact ⟨⟨i - 1, by omega⟩, 0, by simp [hj], hcut _ _ hj⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] in
/-- For a strictly monotone subdivision `τ` of `[τ 0, τ 0 + 1]` and pieces that agree along the
cuts, the glued map is `C^k` as soon as each `h i` is `C^k` at the points of its closed strip
`ℝ × [τ i, τ (i + 1)]`. -/
theorem contMDiff_periodicGlue {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hh : ∀ i r, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (h i) (r, t)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I k (periodicGlue τ h) := by
  -- Smoothness at the points of `[τ 0, τ 0 + 1)` suffices, by periodicity.
  suffices hs : ∀ r s, s ∈ Ico (τ 0) (τ 0 + 1) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (periodicGlue τ h) (r, s) by
    rintro ⟨r, t⟩
    set m := toIcoDiv one_pos (τ 0) t
    have hF : periodicGlue τ h = periodicGlue τ h ∘ fun z : ℝ × ℝ ↦ (z.1, z.2 - m) := by
      ext ⟨r', t'⟩
      simpa using (periodicGlue_add_intCast (τ := τ) (h := h) r' (t' - m) m)
    have hmod : t - m = toIcoMod one_pos (τ 0) t := by
      simpa using self_sub_toIcoDiv_zsmul one_pos (τ 0) t
    rw [hF]
    refine ContMDiffAt.comp (r, t) ?_
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffAt
    simp only
    rw [hmod]
    exact hs r _ (toIcoMod_mem_Ico _ _ _)
  intro r s hs
  obtain ⟨i, hi⟩ := Fin.exists_mem_Ico_castSucc_succ (τ := τ) hs.1 (hl ▸ hs.2)
  have hab : τ i.castSucc < τ i.succ := hτ (Fin.castSucc_lt_succ (i := i))
  rcases hi.1.lt_or_eq with hlt | heq
  · -- Inside a strip, the glued map is the piece composed with the reparametrization.
    have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k
        (fun z : ℝ × ℝ ↦ h i (z.1, stripReparam (τ i.castSucc) (τ i.succ) z.2)) (r, s) :=
      (hh i r _ (stripReparam_mem_Icc hab.le s)).comp (r, s)
        (contDiff_fst.prodMk ((contDiff_stripReparam hk _ _).comp
          contDiff_snd)).contMDiff.contMDiffAt
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.isOpen_preimage _ isOpen_Ioo |>.mem_nhds
      (show (r, s) ∈ Prod.snd ⁻¹' Ioo (τ i.castSucc) (τ i.succ) from ⟨hlt, hi.2⟩)]
      with z hz
    exact periodicGlue_eq_of_mem_Ico hτ.monotone hl ⟨hz.1.le, hz.2⟩
  · -- At a cut, the glued map does not depend on `t` nearby.
    subst heq
    obtain ⟨j, m, hjm, hjh⟩ := exists_left_strip hl hcut hwrap (h := h) i
    have hab' : τ j.castSucc < τ j.succ := hτ (Fin.castSucc_lt_succ (i := j))
    have hC : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (fun z : ℝ × ℝ ↦ h i (z.1, τ i.castSucc))
        (r, τ i.castSucc) :=
      (hh i r _ ⟨le_rfl, hab.le⟩).comp (r, τ i.castSucc)
        (contDiff_fst.prodMk contDiff_const).contMDiff.contMDiffAt
    refine hC.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.isOpen_preimage _ isOpen_Ioo |>.mem_nhds
      (show (r, τ i.castSucc) ∈ Prod.snd ⁻¹' Ioo (τ i.castSucc - (τ j.succ - τ j.castSucc) / 4)
        (τ i.castSucc + (τ i.succ - τ i.castSucc) / 4) from
        ⟨by linarith, by linarith⟩)] with ⟨r', t'⟩ hz
    obtain ⟨hz₁, hz₂⟩ := hz
    simp only at hz₁ hz₂ ⊢
    rcases le_or_gt (τ i.castSucc) t' with ht | ht
    · rw [periodicGlue_eq_of_mem_Icc hτ hl hcut hwrap i 0 (by simp; constructor <;> linarith),
        Int.cast_zero, sub_zero, stripReparam_of_le hab (by linarith)]
    · rw [periodicGlue_eq_of_mem_Icc hτ hl hcut hwrap j m (by constructor <;> linarith),
        stripReparam_of_ge hab' (by linarith), hjh]

end Glue

end SymplecticGeometry

end
