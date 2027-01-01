/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# Rescalings that are not equivalent

A *rescaling* of the plane `ℝ × ℝ` is a sequence of centres `c ν` and of positive scales `ε ν`;
it reads a point `w` of the plane as `c ν + ε ν • w`. Two rescalings `(c, ε)` and `(c', ε')` are
equivalent, in the sense of the bubbling analysis, when the ratio of their scales stays bounded
away from `0` and `∞` and the difference of their centres stays bounded in units of `ε`; they then
see the same bubble. This file gives a sufficient condition for two rescalings not to be
equivalent, in the form that is used to separate the points that they read.

`SymplecticGeometry.Floer.NonequivRescalings c ε c' ε'` says that one of three things happens:

* `ε' / ε → 0` and the rescaled differences `ε⁻¹ • (c' - c)` converge: the second rescaling sees
  a bubble that sits at one point of the first one's plane;
* the same with the two rescalings exchanged;
* `‖c' - c‖ / max ε ε' → ∞`: the centres drift apart faster than either scale.

When the scales are eventually positive, each of these implies that the rescalings are not
equivalent; the converse fails, since the ratio of the scales may oscillate, or the rescaled
differences may stay bounded without converging. The predicate asks nothing of the signs of
the scales, and with zero scales it can hold for a rescaling and itself.

The convergence in the first two cases is what separates the points read by the two rescalings:
a point `w` read by the larger rescaling is eventually not a point read by the smaller one, as
soon as `w` is not the limit of the rescaled differences
(`NonequivRescalings.eventually_add_smul_ne`). Without it, the rescaled differences may accumulate
at many points, and no finite set of places can be excluded. The last case is symmetric so that
the predicate is; it is what two constant levels of a tree of rescaled differences on distinct
branches give, with the scale of their lowest common ancestor in between.

## Main definitions

* `SymplecticGeometry.Floer.NonequivRescalings`: a sufficient condition for two rescalings, with
  eventually positive scales, not to be equivalent.

## Main results

* `SymplecticGeometry.Floer.NonequivRescalings.symm`,
  `SymplecticGeometry.Floer.NonequivRescalings.comp`,
  `SymplecticGeometry.Floer.nonequivRescalings_add_smul_iff`: the relation is symmetric, stays
  true along a reindexing that tends to infinity, such as a subsequence, and does not depend on
  the affine frame `w ↦ a ν + l ν • w`, with `l ν > 0`, in which both rescalings are read;
  `SymplecticGeometry.Floer.nonequivRescalings_add_const_iff` is the case of a translation.
* `SymplecticGeometry.Floer.NonequivRescalings.eventually_add_smul_ne`: fixed points read by two
  rescalings related by `NonequivRescalings` are eventually distinct, unless a point read by the
  larger rescaling is the limit of the rescaled differences of the centres.
* `SymplecticGeometry.Floer.NonequivRescalings.of_tendsto_of_ne`: rescalings whose scales tend
  to `0` and whose centres tend to distinct points are related.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.nonequivRescalings`: distinct constant
  levels of a tree of rescaled differences have rescalings related by `NonequivRescalings`.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.nonequivRescalings_of_ne`: so do any
  two constant levels of two trees of rescaled differences with distinct base points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Chapter 5, on the rescalings at a point where the energy concentrates.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Section 10.
-/

public section

open Filter Function Set Topology TauCeti

namespace SymplecticGeometry.Floer

variable {c c' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ}

/-- **A sufficient condition for two rescalings not to be equivalent.** The rescalings `(c, ε)`
and `(c', ε')` of the plane satisfy it when `ε' / ε → 0` and the rescaled differences
`ε⁻¹ • (c' - c)` converge, or the same holds with the two exchanged, or
`‖c' - c‖ / max ε ε' → ∞`.

If the scales are eventually positive, this implies that the rescalings are not equivalent, but
not conversely: it is the form that `NonequivRescalings.eventually_add_smul_ne` needs. The
definition does not ask for positive scales; since `x / 0 = 0` in Lean, it holds, for instance,
for `(c, 0)` and itself. -/
def NonequivRescalings (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (c' : ℕ → ℝ × ℝ) (ε' : ℕ → ℝ) : Prop :=
  (Tendsto (fun ν ↦ ε' ν / ε ν) atTop (𝓝 0) ∧
      ∃ p, Tendsto (fun ν ↦ (ε ν)⁻¹ • (c' ν - c ν)) atTop (𝓝 p)) ∨
    (Tendsto (fun ν ↦ ε ν / ε' ν) atTop (𝓝 0) ∧
      ∃ p, Tendsto (fun ν ↦ (ε' ν)⁻¹ • (c ν - c' ν)) atTop (𝓝 p)) ∨
    Tendsto (fun ν ↦ ‖c' ν - c ν‖ / max (ε ν) (ε' ν)) atTop atTop

theorem nonequivRescalings_def : NonequivRescalings c ε c' ε' ↔
    (Tendsto (fun ν ↦ ε' ν / ε ν) atTop (𝓝 0) ∧
      ∃ p, Tendsto (fun ν ↦ (ε ν)⁻¹ • (c' ν - c ν)) atTop (𝓝 p)) ∨
    (Tendsto (fun ν ↦ ε ν / ε' ν) atTop (𝓝 0) ∧
      ∃ p, Tendsto (fun ν ↦ (ε' ν)⁻¹ • (c ν - c' ν)) atTop (𝓝 p)) ∨
    Tendsto (fun ν ↦ ‖c' ν - c ν‖ / max (ε ν) (ε' ν)) atTop atTop :=
  Iff.rfl

namespace NonequivRescalings

/-- **The relation `NonequivRescalings` is symmetric.** -/
theorem symm (h : NonequivRescalings c ε c' ε') : NonequivRescalings c' ε' c ε := by
  rw [nonequivRescalings_def] at h ⊢
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (by simpa only [norm_sub_rev, max_comm] using h))

/-- **The relation `NonequivRescalings` along a reindexing**, such as a subsequence: if `χ` tends
to infinity, the rescalings read through `χ` are still related. -/
theorem comp (h : NonequivRescalings c ε c' ε') {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop) :
    NonequivRescalings (c ∘ χ) (ε ∘ χ) (c' ∘ χ) (ε' ∘ χ) := by
  rw [nonequivRescalings_def] at h ⊢
  rcases h with ⟨h, p, hp⟩ | ⟨h, p, hp⟩ | h
  · exact .inl ⟨h.comp hχ, p, hp.comp hχ⟩
  · exact .inr (.inl ⟨h.comp hχ, p, hp.comp hχ⟩)
  · exact .inr (.inr (h.comp hχ))

/-- A point `w` read by a rescaling `(c, ε)` is eventually not a point read by a rescaling whose
scales are infinitely smaller, if `w` is not the limit `p` of the rescaled differences of the
centres. -/
private theorem eventually_add_smul_ne_of_tendsto (hε : ∀ᶠ ν in atTop, ε ν ≠ 0)
    (hr : Tendsto (fun ν ↦ ε' ν / ε ν) atTop (𝓝 0)) {p : ℝ × ℝ}
    (hp : Tendsto (fun ν ↦ (ε ν)⁻¹ • (c' ν - c ν)) atTop (𝓝 p)) {w : ℝ × ℝ} (hw : w ≠ p)
    (w' : ℝ × ℝ) : ∀ᶠ ν in atTop, c ν + ε ν • w ≠ c' ν + ε' ν • w' := by
  have hl := hp.add (hr.smul_const w')
  rw [zero_smul, add_zero] at hl
  filter_upwards [hl.eventually_ne hw.symm, hε] with ν hν hεν heq
  refine hν ?_
  have hd : c' ν - c ν + ε' ν • w' = ε ν • w := by
    rw [sub_add_eq_add_sub, ← heq, add_sub_cancel_left]
  rw [div_eq_inv_mul, mul_smul, ← smul_add, hd, inv_smul_smul₀ hεν]

/-- **Points read by rescalings related by `NonequivRescalings` are eventually distinct.** Let the
rescalings `(c, ε)` and `(c', ε')`, with eventually positive scales, be related, and `w`,
`w'` points of the plane. If `ε' / ε → 0`, assume that `w` is not the limit of the rescaled
differences `ε⁻¹ • (c' - c)`, and if `ε / ε' → 0`, that `w'` is not the limit of
`ε'⁻¹ • (c - c')`. Then `c ν + ε ν • w ≠ c' ν + ε' ν • w'` for all large `ν`.

For two constant levels of a tree of rescaled differences, the limits excluded are places of
children of the larger level that are ancestors of the smaller one, as in
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree.eventually_center_add_smul_ne_of_ne`. -/
theorem eventually_add_smul_ne (h : NonequivRescalings c ε c' ε')
    (hε : ∀ᶠ ν in atTop, 0 < ε ν) (hε' : ∀ᶠ ν in atTop, 0 < ε' ν) {w w' : ℝ × ℝ}
    (hw : Tendsto (fun ν ↦ ε' ν / ε ν) atTop (𝓝 0) →
      ∀ p, Tendsto (fun ν ↦ (ε ν)⁻¹ • (c' ν - c ν)) atTop (𝓝 p) → w ≠ p)
    (hw' : Tendsto (fun ν ↦ ε ν / ε' ν) atTop (𝓝 0) →
      ∀ p, Tendsto (fun ν ↦ (ε' ν)⁻¹ • (c ν - c' ν)) atTop (𝓝 p) → w' ≠ p) :
    ∀ᶠ ν in atTop, c ν + ε ν • w ≠ c' ν + ε' ν • w' := by
  rw [nonequivRescalings_def] at h
  rcases h with ⟨hr, p, hp⟩ | ⟨hr, p, hp⟩ | h
  · exact eventually_add_smul_ne_of_tendsto (hε.mono fun _ h ↦ h.ne') hr hp (hw hr p hp) w'
  · exact (eventually_add_smul_ne_of_tendsto (hε'.mono fun _ h ↦ h.ne') hr hp
      (hw' hr p hp) w).mono fun _ h e ↦ h e.symm
  · filter_upwards [h.eventually_gt_atTop (‖w‖ + ‖w'‖), hε, hε'] with ν hν h₁ h₂ heq
    rw [lt_div_iff₀ (lt_max_of_lt_left h₁)] at hν
    have hd : c' ν - c ν = ε ν • w - ε' ν • w' := by
      calc c' ν - c ν = c' ν + ε' ν • w' - (c ν + ε ν • w) + (ε ν • w - ε' ν • w') := by abel
        _ = ε ν • w - ε' ν • w' := by rw [heq, sub_self, zero_add]
    have hle : ‖ε ν • w - ε' ν • w'‖ ≤ (‖w‖ + ‖w'‖) * max (ε ν) (ε' ν) :=
      calc ‖ε ν • w - ε' ν • w'‖ ≤ ‖ε ν • w‖ + ‖ε' ν • w'‖ := norm_sub_le _ _
        _ = ε ν * ‖w‖ + ε' ν * ‖w'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le]
        _ ≤ max (ε ν) (ε' ν) * ‖w‖ + max (ε ν) (ε' ν) * ‖w'‖ := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
        _ = (‖w‖ + ‖w'‖) * max (ε ν) (ε' ν) := by ring
    rw [hd] at hν
    exact hν.not_ge hle

end NonequivRescalings

/-- **The relation `NonequivRescalings` does not depend on the frame.** Reading both rescalings in
the affine frame `w ↦ a ν + l ν • w`, with `l ν > 0`, that is, replacing `(c, ε)` by
`(a + l • c, l * ε)` and likewise `(c', ε')`, does not change whether the relation holds: the
ratios of the scales and the rescaled differences of the centres are the same. -/
theorem nonequivRescalings_add_smul_iff {a : ℕ → ℝ × ℝ} {l : ℕ → ℝ} (hl : ∀ ν, 0 < l ν) :
    NonequivRescalings (fun ν ↦ a ν + l ν • c ν) (fun ν ↦ l ν * ε ν)
        (fun ν ↦ a ν + l ν • c' ν) (fun ν ↦ l ν * ε' ν) ↔
      NonequivRescalings c ε c' ε' := by
  have h₁ (ε ε' : ℕ → ℝ) :
      (fun ν ↦ l ν * ε' ν / (l ν * ε ν)) = fun ν ↦ ε' ν / ε ν :=
    funext fun ν ↦ mul_div_mul_left _ _ (hl ν).ne'
  have h₂ (c c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) :
      (fun ν ↦ (l ν * ε ν)⁻¹ • (a ν + l ν • c' ν - (a ν + l ν • c ν))) =
        fun ν ↦ (ε ν)⁻¹ • (c' ν - c ν) :=
    funext fun ν ↦ by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (hl ν).ne', mul_one]
  have h₃ : (fun ν ↦ ‖a ν + l ν • c' ν - (a ν + l ν • c ν)‖ / max (l ν * ε ν) (l ν * ε' ν)) =
      fun ν ↦ ‖c' ν - c ν‖ / max (ε ν) (ε' ν) :=
    funext fun ν ↦ by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (hl ν).le,
        ← mul_max_of_nonneg _ _ (hl ν).le, mul_div_mul_left _ _ (hl ν).ne']
  rw [nonequivRescalings_def, nonequivRescalings_def, h₁, h₁, h₂, h₂, h₃]

/-- **Rescalings shrinking to distinct points are not equivalent.** If the centres `c` and `c'`
tend to distinct points `q ≠ q'`, the scales `ε` and `ε'` tend to `0`, and `ε` is eventually
positive, then the rescalings `(c, ε)` and `(c', ε')` are related by `NonequivRescalings`: the
distance of the centres tends to `‖q' - q‖ > 0` while the larger scale tends to `0`. -/
theorem NonequivRescalings.of_tendsto_of_ne {q q' : ℝ × ℝ} (hc : Tendsto c atTop (𝓝 q))
    (hc' : Tendsto c' atTop (𝓝 q')) (hq : q ≠ q') (hε : Tendsto ε atTop (𝓝 0))
    (hε' : Tendsto ε' atTop (𝓝 0)) (hεpos : ∀ᶠ ν in atTop, 0 < ε ν) :
    NonequivRescalings c ε c' ε' := by
  refine nonequivRescalings_def.2 (.inr (.inr ?_))
  have hpos : 0 < ‖q' - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hq.symm)
  have hB : Tendsto (fun ν ↦ max (ε ν) (ε' ν)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hεpos.mono fun ν h ↦ lt_max_of_lt_left h⟩
    simpa only [max_self] using hε.max hε'
  refine ((hc'.sub hc).norm.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hB)).congr
    fun ν ↦ ?_
  simp only [comp_apply, div_eq_mul_inv]

/-- **The relation `NonequivRescalings` does not change under a translation** of both centres by
the same vector `v`: the ratios of the scales and the differences of the centres are the same. -/
@[simp]
theorem nonequivRescalings_add_const_iff (v : ℝ × ℝ) :
    NonequivRescalings (fun ν ↦ c ν + v) ε (fun ν ↦ c' ν + v) ε' ↔
      NonequivRescalings c ε c' ε' := by
  simp only [nonequivRescalings_def, add_sub_add_right_eq_sub]

namespace BubbleLevelTree.IsRescalingTree

variable {w₀ : ℝ × ℝ} {s : Type*} {T : BubbleLevelTree w₀} {z : s → ℕ → ℝ × ℝ} {q : ℝ × ℝ}
  {φ : ℕ → ℕ} {e : s ↪ T.ι} {c : T.ι → ℕ → ℝ × ℝ} {ε : T.ι → ℕ → ℝ}

/-- **Distinct constant levels of a tree of rescaled differences give rescalings that are not
equivalent.** If `x ≠ x'` are constant levels of a tree of rescaled differences along `φ`, the
rescalings `(c x ∘ φ, ε x ∘ φ)` and `(c x' ∘ φ, ε x' ∘ φ)` are related by
`NonequivRescalings`; as their scales are positive, they are not equivalent. If one level lies
below the other, its scales are infinitely smaller and its centres, seen from the other, tend to
the place of a child; otherwise, seen from their lowest common ancestor, the centres of the two
levels tend to the places of two distinct children, while both scales become infinitely
smaller. -/
theorem nonequivRescalings (h : T.IsRescalingTree z q φ e c ε) {x x' : T.ι} (hx : x ∉ range e)
    (hx' : x' ∉ range e) (hne : x ≠ x') :
    NonequivRescalings (c x ∘ φ) (ε x ∘ φ) (c x' ∘ φ) (ε x' ∘ φ) := by
  rw [nonequivRescalings_def]
  rcases (T.isAncestor_root x).isAncestor_or_isAncestor_or_exists_parent_eq_some
      (T.isAncestor_root x') with hxx' | hx'x | ⟨y, b, b', hb, hb', hbb, hbx, hb'x'⟩
  · rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hxx' with rfl | ⟨b, hb, hbx'⟩
    · exact absurd rfl hne
    · exact .inl ⟨h.tendsto_scale_div_of_isAncestor hb hbx' hx', _,
        h.tendsto_smul_center_sub_center_of_isAncestor hb hbx' hx'⟩
  · rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hx'x with rfl | ⟨b, hb, hbx⟩
    · exact absurd rfl hne
    · exact .inr (.inl ⟨h.tendsto_scale_div_of_isAncestor hb hbx hx, _,
        h.tendsto_smul_center_sub_center_of_isAncestor hb hbx hx⟩)
  · -- Read both rescalings in the frame of `y`: there, their centres tend to the places of the
    -- distinct children `b` and `b'`, and their scales tend to `0`.
    have hy := T.notMem_range_of_parent_eq_some e h.parent_ne_some_apply hb
    have hl (ν : ℕ) : 0 < (ε y (φ ν))⁻¹ := inv_pos.2 (h.scale_pos hy _)
    refine nonequivRescalings_def.1 ((nonequivRescalings_add_smul_iff hl
      (a := fun ν ↦ -((ε y (φ ν))⁻¹ • c y (φ ν)))).1 ?_)
    have hc {b x : T.ι} (hb : T.parent b = some y) (hbx : IsAncestor T.parent b x)
        (hx : x ∉ range e) : Tendsto (fun ν ↦ -((ε y (φ ν))⁻¹ • c y (φ ν)) +
          (ε y (φ ν))⁻¹ • (c x ∘ φ) ν) atTop (𝓝 (T.w b)) :=
      (h.tendsto_smul_center_sub_center_of_isAncestor hb hbx hx).congr
        fun ν ↦ by rw [comp_apply, smul_sub, neg_add_eq_sub]
    have hε {b x : T.ι} (hb : T.parent b = some y) (hbx : IsAncestor T.parent b x)
        (hx : x ∉ range e) :
        Tendsto (fun ν ↦ (ε y (φ ν))⁻¹ * (ε x ∘ φ) ν) atTop (𝓝 0) :=
      (h.tendsto_scale_div_of_isAncestor hb hbx hx).congr
        fun ν ↦ by rw [comp_apply, inv_mul_eq_div]
    exact .of_tendsto_of_ne (hc hb hbx hx) (hc hb' hb'x' hx')
      (fun hw ↦ hbb (T.injOn_w y hb hb' hw)) (hε hb hbx hx) (hε hb' hb'x' hx')
      (.of_forall fun ν ↦ mul_pos (hl ν) (h.scale_pos hx _))

/-- **Constant levels of trees with distinct base points give rescalings that are not
equivalent.** If `T` and `T'` are trees of rescaled differences along `φ` whose base points
`q ≠ q'` differ, then for any constant levels `x` of `T` and `x'` of `T'` the rescalings
`(c x ∘ φ, ε x ∘ φ)` and `(c' x' ∘ φ, ε' x' ∘ φ)` are related by `NonequivRescalings`: their
centres tend to `q` and `q'` (`tendsto_center_of_notMem_range`) and their scales to `0`. -/
theorem nonequivRescalings_of_ne {w₁ : ℝ × ℝ} {s' : Type*} {T' : BubbleLevelTree w₁}
    {z' : s' → ℕ → ℝ × ℝ} {q' : ℝ × ℝ} {e' : s' ↪ T'.ι} {c' : T'.ι → ℕ → ℝ × ℝ}
    {ε' : T'.ι → ℕ → ℝ} (h : T.IsRescalingTree z q φ e c ε)
    (h' : T'.IsRescalingTree z' q' φ e' c' ε') (hq : q ≠ q') {x : T.ι} (hx : x ∉ range e)
    {x' : T'.ι} (hx' : x' ∉ range e') :
    NonequivRescalings (c x ∘ φ) (ε x ∘ φ) (c' x' ∘ φ) (ε' x' ∘ φ) :=
  .of_tendsto_of_ne (h.tendsto_center_of_notMem_range hx) (h'.tendsto_center_of_notMem_range hx')
    hq (h.tendsto_scale hx) (h'.tendsto_scale hx') (.of_forall fun ν ↦ h.scale_pos hx (φ ν))

end BubbleLevelTree.IsRescalingTree

end SymplecticGeometry.Floer

end
