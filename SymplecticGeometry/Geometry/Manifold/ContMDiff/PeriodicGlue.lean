/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.IntervalSucc
import SymplecticGeometry.Order.Fin.Subdivision

/-!
# Smooth maps glued along a periodic subdivision of the line

Let `τ 0 < τ 1 < ⋯ < τ n = τ 0 + 1` subdivide a period of the `t`-line into the strips
`ℝ × [τ i, τ (i + 1)]` of `ℝ × ℝ`, and let `h i : ℝ × ℝ → M` be pieces, the `i`-th smooth near
the `i`-th strip. The map `SymplecticGeometry.periodicPiecewise τ h` is `h i` on the `i`-th strip,
extended to all `t` with period one. The strip of a point is found with
`Fin.exists_mem_Ico_castSucc_succ`, and it is unique by Mathlib's
`Monotone.pairwise_disjoint_on_Ico_succ`. If each piece agrees with the next one, at the last cut
after a shift by one in `t`, on a band `ℝ × (τ (i + 1) - c, τ (i + 1) + c)` around the cut, then
the glued map is smooth.

Pieces that agree only on the cut lines need not glue to a smooth map, since their
`t`-derivatives may differ there. They do once `t` is reparametrized on each strip `[a, b]` by
`SymplecticGeometry.stripReparam a b`, which takes `[a, b]` into itself and is the constant `a`
on the first quarter of `[a, b]` and the constant `b` on the last: the reparametrized pieces do
not depend on `t` near the cuts, so they agree on a band around each cut.
`SymplecticGeometry.periodicGlue τ h` is `periodicPiecewise` applied to the reparametrized
pieces.

## Main results

* `SymplecticGeometry.periodicPiecewise_add_intCast`: the glued map has period one in `t`.
* `SymplecticGeometry.exists_sub_intCast_mem_Ico_castSucc_succ`: every `t` is congruent modulo
  one to a point of a half-open strip.
* `SymplecticGeometry.periodicPiecewise_eq_of_sub_intCast_mem_Ico`: on each translate of a
  half-open strip the glued map is the piece of that strip, translated.
* `SymplecticGeometry.eq_on_cuts_of_eq_on_bands`: pieces that agree on a band around each cut
  agree on the cuts.
* `SymplecticGeometry.periodicPiecewise_eq_of_mem_Icc`: on each translate of a closed strip the
  glued map is the piece of that strip, translated, when the pieces agree on the cuts.
* `SymplecticGeometry.contMDiff_periodicPiecewise`: the glued map is `C^k` where the pieces are,
  when they agree on a band around each cut.
* `SymplecticGeometry.periodicGlue_eq_of_mem_Icc`, `SymplecticGeometry.contMDiff_periodicGlue`:
  the same for the pieces composed with the reparametrization, which need only agree on the cuts.
-/

public section

open Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-! ### The glued map -/

section Piecewise

variable {X : Type*} {n : ℕ} [NeZero n] {τ : Fin (n + 1) → ℝ} {h : Fin n → ℝ × ℝ → X}

variable (τ h) in
/-- The map glued from pieces `h i : ℝ × ℝ → X` along the subdivision `τ` of a period of the
`t`-line: at `(r, t)`, with `s ∈ [τ 0, τ 0 + 1)` congruent to `t` modulo one and `s` in the strip
`[τ i, τ (i + 1))`, it is `h i (r, s)`. (Where no strip contains `s`, which does not happen when
`τ` subdivides `[τ 0, τ 0 + 1]`, it is `h 0 (r, s)`.) -/
noncomputable def periodicPiecewise (z : ℝ × ℝ) : X :=
  if hs : ∃ i : Fin n, toIcoMod one_pos (τ 0) z.2 ∈ Ico (τ i.castSucc) (τ i.succ) then
    h hs.choose (z.1, toIcoMod one_pos (τ 0) z.2)
  else h 0 (z.1, toIcoMod one_pos (τ 0) z.2)

theorem periodicPiecewise_def (z : ℝ × ℝ) :
    periodicPiecewise τ h z =
      if hs : ∃ i : Fin n, toIcoMod one_pos (τ 0) z.2 ∈ Ico (τ i.castSucc) (τ i.succ) then
        h hs.choose (z.1, toIcoMod one_pos (τ 0) z.2)
      else h 0 (z.1, toIcoMod one_pos (τ 0) z.2) := (rfl)

/-- The glued map has period one in `t`. -/
@[simp]
theorem periodicPiecewise_add_intCast (r t : ℝ) (k : ℤ) :
    periodicPiecewise τ h (r, t + k) = periodicPiecewise τ h (r, t) := by
  have : toIcoMod one_pos (τ 0) (t + k) = toIcoMod one_pos (τ 0) t := by
    simpa using toIcoMod_add_intCast_mul one_pos (τ 0) t k
  simp only [periodicPiecewise_def, this]

/-- The glued map has period one in `t`. -/
@[simp]
theorem periodicPiecewise_add_one (r t : ℝ) :
    periodicPiecewise τ h (r, t + 1) = periodicPiecewise τ h (r, t) := by
  simpa using periodicPiecewise_add_intCast (τ := τ) (h := h) r t 1

/-- On a half-open strip `[τ i, τ (i + 1))` of a monotone subdivision of `[τ 0, τ 0 + 1]`, the
glued map is `h i`. -/
theorem periodicPiecewise_eq_of_mem_Ico (hτ : Monotone τ) (hl : τ (Fin.last n) = τ 0 + 1)
    {i : Fin n} {r t : ℝ} (ht : t ∈ Ico (τ i.castSucc) (τ i.succ)) :
    periodicPiecewise τ h (r, t) = h i (r, t) := by
  have hs : toIcoMod one_pos (τ 0) t = t :=
    (toIcoMod_eq_self _).2 ⟨(hτ (Fin.zero_le _)).trans ht.1,
      hl ▸ ht.2.trans_le (hτ (Fin.le_last _))⟩
  simp only [periodicPiecewise_def, hs]
  split_ifs with hex
  · have hi : hex.choose = i := by
      by_contra hne
      have := hτ.pairwise_disjoint_on_Ico_succ ((Fin.castSucc_injective n).ne hne)
      simp only [Function.onFun, Fin.orderSucc_castSucc] at this
      exact this.ne_of_mem hex.choose_spec ht rfl
    rw [hi]
  · exact absurd ⟨i, ht⟩ hex

/-- On a half-open strip `[τ i, τ (i + 1))` of a monotone subdivision of `[τ 0, τ 0 + 1]`,
translated by an integer `k`, the glued map is `(r, t) ↦ h i (r, t - k)`. -/
theorem periodicPiecewise_eq_of_sub_intCast_mem_Ico (hτ : Monotone τ)
    (hl : τ (Fin.last n) = τ 0 + 1) {i : Fin n} (k : ℤ) {r t : ℝ}
    (ht : t - k ∈ Ico (τ i.castSucc) (τ i.succ)) :
    periodicPiecewise τ h (r, t) = h i (r, t - k) := by
  have e := periodicPiecewise_add_intCast (τ := τ) (h := h) r (t - k) k
  rw [sub_add_cancel] at e
  rw [e]
  exact periodicPiecewise_eq_of_mem_Ico hτ hl ht

/-- If, for some `c > 0`, each piece agrees with the next one on the band
`(τ (i + 1) - c, τ (i + 1) + c)` around the cut where they meet, and `h (n - 1) (r, t)` with
`h 0 (r, t - 1)` on the band around the last cut, then they agree on the cuts: `h i` with
`h (i + 1)` at `t = τ (i + 1)`, and `h (n - 1)` at `t = τ n` with `h 0` at `t = τ 0`. -/
theorem eq_on_cuts_of_eq_on_bands (hl : τ (Fin.last n) = τ 0 + 1) {c : ℝ} (hc : 0 < c)
    (hnear : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, ∀ t ∈ Ioo (τ i.succ - c) (τ i.succ + c),
      h i (r, t) = h j (r, t))
    (hnwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r,
      ∀ t ∈ Ioo (τ (Fin.last n) - c) (τ (Fin.last n) + c), h i (r, t) = h 0 (r, t - 1)) :
    (∀ i j : Fin n, i.succ = j.castSucc → ∀ r, h i (r, τ i.succ) = h j (r, τ j.castSucc)) ∧
      ∀ i : Fin n, i.succ = Fin.last n → ∀ r, h i (r, τ (Fin.last n)) = h 0 (r, τ 0) :=
  ⟨fun i j hij r ↦ by rw [hnear i j hij r _ ⟨by linarith, by linarith⟩, hij],
    fun i hi r ↦ by rw [hnwrap i hi r _ ⟨by linarith, by linarith⟩, hl, add_sub_cancel_right]⟩

omit [NeZero n] in
/-- Every real `t` is congruent modulo one to a point of one of the half-open strips
`[τ i, τ (i + 1))` of a subdivision `τ` of `[τ 0, τ 0 + 1]`. -/
theorem exists_sub_intCast_mem_Ico_castSucc_succ (hl : τ (Fin.last n) = τ 0 + 1) (t : ℝ) :
    ∃ i : Fin n, ∃ k : ℤ, t - k ∈ Ico (τ i.castSucc) (τ i.succ) := by
  have hm := toIcoMod_mem_Ico one_pos (τ 0) t
  obtain ⟨i, hi⟩ := Fin.exists_mem_Ico_castSucc_succ (τ := τ) hm.1 (hl ▸ hm.2)
  refine ⟨i, toIcoDiv one_pos (τ 0) t, ?_⟩
  have : t - toIcoDiv one_pos (τ 0) t = toIcoMod one_pos (τ 0) t := by
    simpa using self_sub_toIcoDiv_zsmul one_pos (τ 0) t
  rwa [this]

/-- On each translate by an integer `k` of a closed strip `[τ i, τ (i + 1)]`, the glued map is
`(r, t) ↦ h i (r, t - k)`, provided that each piece agrees with the next one on the cut where
they meet, and `h (n - 1)` on `t = τ n` with `h 0` on `t = τ 0`. -/
theorem periodicPiecewise_eq_of_mem_Icc (hτ : StrictMono τ) (hl : τ (Fin.last n) = τ 0 + 1)
    (hcut : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, h i (r, τ i.succ) = h j (r, τ j.castSucc))
    (hwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r, h i (r, τ (Fin.last n)) = h 0 (r, τ 0))
    (i : Fin n) (k : ℤ) {r t : ℝ} (ht : t ∈ Icc (τ i.castSucc + k) (τ i.succ + k)) :
    periodicPiecewise τ h (r, t) = h i (r, t - k) := by
  have e := periodicPiecewise_add_intCast (τ := τ) (h := h) r (t - k) k
  rw [sub_add_cancel] at e
  rw [e]
  obtain ⟨ht₁, ht₂⟩ : t - k ∈ Icc (τ i.castSucc) (τ i.succ) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  generalize t - k = s at ht₁ ht₂
  rcases ht₂.lt_or_eq with ht₂ | rfl
  · exact periodicPiecewise_eq_of_mem_Ico hτ.monotone hl ⟨ht₁, ht₂⟩
  by_cases hi : i.succ = Fin.last n
  · rw [hi, hwrap i hi, hl, periodicPiecewise_add_one,
      periodicPiecewise_eq_of_mem_Ico (i := 0) hτ.monotone hl
        ⟨by simp, by simpa using hτ (Fin.castSucc_lt_succ (i := (0 : Fin n)))⟩]
  · have hlt : (i : ℕ) + 1 < n := by
      have := Fin.val_lt_last hi
      simpa using this
    have hj : i.succ = (⟨i + 1, hlt⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [hcut i _ hj, hj, periodicPiecewise_eq_of_mem_Ico hτ.monotone hl
      ⟨le_rfl, hτ Fin.castSucc_lt_succ⟩]

/-- Each cut `τ i` is the right end of a strip `[τ j, τ (j + 1)]` translated by an integer `k`,
whose piece, translated by `k`, agrees with `h i` near the cut. -/
private theorem exists_left_strip (hl : τ (Fin.last n) = τ 0 + 1) {c : ℝ}
    (hnear : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, ∀ t ∈ Ioo (τ i.succ - c) (τ i.succ + c),
      h i (r, t) = h j (r, t))
    (hnwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r,
      ∀ t ∈ Ioo (τ (Fin.last n) - c) (τ (Fin.last n) + c), h i (r, t) = h 0 (r, t - 1))
    (i : Fin n) :
    ∃ j : Fin n, ∃ k : ℤ, τ j.succ + k = τ i.castSucc ∧
      ∀ r, ∀ t ∈ Ioo (τ j.succ - c) (τ j.succ + c), h j (r, t) = h i (r, t + k) := by
  by_cases hi : (i : ℕ) = 0
  · have := NeZero.ne n
    have hj : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    have hi0 : i = 0 := Fin.ext (by simpa using hi)
    refine ⟨⟨n - 1, by omega⟩, -1, ?_, fun r t ht ↦ ?_⟩
    · rw [hj, hl, hi0]; simp
    · rw [hj] at ht
      rw [hnwrap _ hj r t ht, hi0]
      simp [sub_eq_add_neg]
  · have hj : (⟨i - 1, by omega⟩ : Fin n).succ = i.castSucc := Fin.ext (by simp; omega)
    refine ⟨⟨i - 1, by omega⟩, 0, by simp [hj], fun r t ht ↦ ?_⟩
    rw [hnear _ _ hj r t ht, Int.cast_zero, add_zero]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] in
/-- For a strictly monotone subdivision `τ` of `[τ 0, τ 0 + 1]`, the glued map is `C^k` as soon as
each `h i` is `C^k` at the points of its closed strip `ℝ × [τ i, τ (i + 1)]` and agrees with the
next piece on the band `ℝ × (τ (i + 1) - c, τ (i + 1) + c)` around the cut where they meet, for
some `c > 0`; at the last cut, `h (n - 1) (r, t)` agrees with `h 0 (r, t - 1)`. -/
theorem contMDiff_periodicPiecewise (hτ : StrictMono τ) (hl : τ (Fin.last n) = τ 0 + 1)
    {c : ℝ} (hc : 0 < c)
    (hnear : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, ∀ t ∈ Ioo (τ i.succ - c) (τ i.succ + c),
      h i (r, t) = h j (r, t))
    (hnwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r,
      ∀ t ∈ Ioo (τ (Fin.last n) - c) (τ (Fin.last n) + c), h i (r, t) = h 0 (r, t - 1))
    {k : WithTop ℕ∞} (hh : ∀ i r, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (h i) (r, t)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I k (periodicPiecewise τ h) := by
  obtain ⟨hcut, hwrap⟩ := eq_on_cuts_of_eq_on_bands hl hc hnear hnwrap
  -- Smoothness at the points of `[τ 0, τ 0 + 1)` suffices, by periodicity.
  suffices hs : ∀ r s, s ∈ Ico (τ 0) (τ 0 + 1) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (periodicPiecewise τ h) (r, s) by
    rintro ⟨r, t⟩
    set m := toIcoDiv one_pos (τ 0) t
    have hF : periodicPiecewise τ h =
        periodicPiecewise τ h ∘ fun z : ℝ × ℝ ↦ (z.1, z.2 - m) := by
      ext ⟨r', t'⟩
      simpa using (periodicPiecewise_add_intCast (τ := τ) (h := h) r' (t' - m) m)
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
  · -- Inside a strip, the glued map is the piece of the strip.
    refine (hh i r s ⟨hi.1, hi.2.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.isOpen_preimage _ isOpen_Ioo |>.mem_nhds
      (show (r, s) ∈ Prod.snd ⁻¹' Ioo (τ i.castSucc) (τ i.succ) from ⟨hlt, hi.2⟩)]
      with z hz
    exact periodicPiecewise_eq_of_mem_Ico hτ.monotone hl ⟨hz.1.le, hz.2⟩
  · -- At a cut, the glued map is the piece on the right of the cut nearby.
    subst heq
    obtain ⟨j, m, hjm, hjh⟩ := exists_left_strip hl hnear hnwrap i
    have hab' : τ j.castSucc < τ j.succ := hτ (Fin.castSucc_lt_succ (i := j))
    set δ := min c (τ j.succ - τ j.castSucc)
    have hδ₁ : δ ≤ c := min_le_left _ _
    have hδ₂ : δ ≤ τ j.succ - τ j.castSucc := min_le_right _ _
    refine (hh i r _ ⟨le_rfl, hab.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.isOpen_preimage _ isOpen_Ioo |>.mem_nhds
      (show (r, τ i.castSucc) ∈ Prod.snd ⁻¹' Ioo (τ i.castSucc - δ) (τ i.succ) from
        ⟨by linarith [lt_min hc (sub_pos.2 hab')], hab⟩)] with ⟨r', t'⟩ hz
    obtain ⟨hz₁, hz₂⟩ := hz
    simp only at hz₁ hz₂ ⊢
    rcases le_or_gt (τ i.castSucc) t' with ht | ht
    · rw [periodicPiecewise_eq_of_mem_Icc hτ hl hcut hwrap i 0
        (by simp only [Int.cast_zero, add_zero]; constructor <;> linarith),
        Int.cast_zero, sub_zero]
    · rw [periodicPiecewise_eq_of_mem_Icc hτ hl hcut hwrap j m (by constructor <;> linarith),
        hjh r' _ ⟨by linarith, by linarith⟩, sub_add_cancel]

end Piecewise

/-! ### The glued map of the reparametrized pieces -/

section Glue

variable {M : Type*} {n : ℕ} [NeZero n] {τ : Fin (n + 1) → ℝ} {h : Fin n → ℝ × ℝ → M}

variable (τ h) in
/-- The map glued from pieces `h i : ℝ × ℝ → X` along the subdivision `τ` of a period of the
`t`-line, after reparametrizing `t` on each strip: at `(r, t)`, with `s ∈ [τ 0, τ 0 + 1)`
congruent to `t` modulo one and `s` in the strip `[τ i, τ (i + 1))`, it is
`h i (r, stripReparam (τ i) (τ (i + 1)) s)`. -/
noncomputable def periodicGlue {X : Type*} (h : Fin n → ℝ × ℝ → X) : ℝ × ℝ → X :=
  periodicPiecewise τ fun i z ↦ h i (z.1, stripReparam (τ i.castSucc) (τ i.succ) z.2)

theorem periodicGlue_def {X : Type*} (h : Fin n → ℝ × ℝ → X) :
    periodicGlue τ h =
      periodicPiecewise τ fun i z ↦ h i (z.1, stripReparam (τ i.castSucc) (τ i.succ) z.2) :=
  (rfl)

/-- The glued map has period one in `t`. -/
@[simp]
theorem periodicGlue_add_intCast {X : Type*} {h : Fin n → ℝ × ℝ → X} (r t : ℝ) (k : ℤ) :
    periodicGlue τ h (r, t + k) = periodicGlue τ h (r, t) := by
  rw [periodicGlue_def, periodicPiecewise_add_intCast]

/-- The glued map has period one in `t`. -/
@[simp]
theorem periodicGlue_add_one {X : Type*} {h : Fin n → ℝ × ℝ → X} (r t : ℝ) :
    periodicGlue τ h (r, t + 1) = periodicGlue τ h (r, t) := by
  rw [periodicGlue_def, periodicPiecewise_add_one]

/-- On a half-open strip `[τ i, τ (i + 1))` of a monotone subdivision of `[τ 0, τ 0 + 1]`, the
glued map is `h i` composed with the reparametrization of the strip. -/
theorem periodicGlue_eq_of_mem_Ico {X : Type*} {h : Fin n → ℝ × ℝ → X} (hτ : Monotone τ)
    (hl : τ (Fin.last n) = τ 0 + 1) {i : Fin n} {r t : ℝ}
    (ht : t ∈ Ico (τ i.castSucc) (τ i.succ)) :
    periodicGlue τ h (r, t) = h i (r, stripReparam (τ i.castSucc) (τ i.succ) t) := by
  rw [periodicGlue_def, periodicPiecewise_eq_of_mem_Ico hτ hl ht]

variable (hτ : StrictMono τ) (hl : τ (Fin.last n) = τ 0 + 1)
  (hcut : ∀ i j : Fin n, i.succ = j.castSucc → ∀ r, h i (r, τ i.succ) = h j (r, τ j.castSucc))
  (hwrap : ∀ i : Fin n, i.succ = Fin.last n → ∀ r, h i (r, τ (Fin.last n)) = h 0 (r, τ 0))
include hτ hl hcut hwrap

/-- On each translate by an integer `k` of a closed strip `[τ i, τ (i + 1)]`, the glued map is
`h i` composed with the reparametrization of the strip. -/
theorem periodicGlue_eq_of_mem_Icc (i : Fin n) (k : ℤ) {r t : ℝ}
    (ht : t ∈ Icc (τ i.castSucc + k) (τ i.succ + k)) :
    periodicGlue τ h (r, t) = h i (r, stripReparam (τ i.castSucc) (τ i.succ) (t - k)) := by
  rw [periodicGlue_def]
  refine periodicPiecewise_eq_of_mem_Icc hτ hl (fun i j hij r ↦ ?_) (fun i hi r ↦ ?_) i k ht
  · simp only [stripReparam_right, stripReparam_left, hcut i j hij]
  · rw [← hi, stripReparam_right, Fin.castSucc_zero, stripReparam_left, hi, hwrap i hi]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] in
/-- For a strictly monotone subdivision `τ` of `[τ 0, τ 0 + 1]` and pieces that agree along the
cuts, the glued map is `C^k` as soon as each `h i` is `C^k` at the points of its closed strip
`ℝ × [τ i, τ (i + 1)]`. -/
theorem contMDiff_periodicGlue {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hh : ∀ i r, ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I k (h i) (r, t)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I k (periodicGlue τ h) := by
  -- Near each cut the reparametrized pieces are constant in `t`, on a band of width `c`.
  set c := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ (τ i.succ - τ i.castSucc) / 4
  have hlen : ∀ i : Fin n, τ i.castSucc + 4 * c ≤ τ i.succ := fun i ↦ by
    have := Finset.inf'_le (fun i : Fin n ↦ (τ i.succ - τ i.castSucc) / 4) (Finset.mem_univ i)
    linarith
  have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun i _ ↦ by
    have := hτ (Fin.castSucc_lt_succ (i := i))
    linarith
  have hab : ∀ i : Fin n, τ i.castSucc ≤ τ i.succ := fun i ↦ (hτ Fin.castSucc_lt_succ).le
  rw [periodicGlue_def]
  refine contMDiff_periodicPiecewise hτ hl hc (fun i j hij r t ht ↦ ?_) (fun i hi r t ht ↦ ?_)
    fun i r t _ ↦ ?_
  · have := hlen i; have := hlen j
    rw [stripReparam_of_ge (hab i) (by rw [← hij] at *; linarith [ht.1]),
      stripReparam_of_le (hab j) (by rw [← hij] at *; linarith [ht.2]), hcut i j hij]
  · have h₁ := hlen i
    have h₀ := hlen 0
    rw [hi] at h₁
    simp only [Fin.castSucc_zero] at h₀ ⊢
    rw [stripReparam_of_ge (hab i) (by rw [hi]; linarith [ht.1]),
      stripReparam_of_le (by simpa using hab 0) (by linarith [ht.2]), hi, hwrap i hi]
  · exact (hh i r _ (stripReparam_mem_Icc (hab i) t)).comp (r, t)
      (contDiff_fst.prodMk ((contDiff_stripReparam hk _ _).comp
        contDiff_snd)).contMDiff.contMDiffAt

end Glue

end SymplecticGeometry

end
