/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Handle
import SymplecticGeometry.Analysis.SpecialFunctions.ConstAddMulExp

/-!
# Gluing the model handle function with the collar function

Let `Ψst = modelHandle k m 1 a` be the model handle function `a t - s` on `ℂᵏ × ℂᵐ`, and let
`Hc = H ∘ shape` be a function of the shape coordinates `(s, t)`, given on an open set
`Ω = shape ⁻¹' Ω₀`, smooth there with Levi form positive on the complex tangencies of its levels,
and equal to `Ψst` from a height `γ ²` on. This is what
`SymplecticGeometry.exists_modelHandle_collar_level` gives. Suppose moreover that `H` is
continuous at the points of the closure of `Ω₀` in the quadrant `0 ≤ s, 0 ≤ t`, with the value
`-u₃` at those of its frontier, and that `s < μ` on `Ω` up to the height `γ ²`.

For a level `c₀ > -u₃` the set of the points of `Ω` with `c₀ ≤ Hc` and `t ≤ γ ²` is
compact, so a steep enough exponential `g₀ x = κ + λ exp ((C + 1) x)` makes `g₀ ∘ Hc` strictly
plurisubharmonic on it, and so on all of `V' = {p ∈ Ω | c₀ < Hc p}`, where above `γ ²` it is a
convex increasing function of `Ψst`. Normalizing `g₀` so that `g₀ (c₀ + η) = -μ - d`, the
function `g₀ ∘ Hc` is at most `Ψst - d` near the frontier of `V'`, and the smoothed maximum of
`Ψst` and `g₀ ∘ Hc` of width `d` on `V'`, extended by `Ψst`, is smooth and strictly
plurisubharmonic on all of `ℂᵏ × ℂᵐ`.

## Main results

* `SymplecticGeometry.isClosed_setOf_mem_le_comp_shape`: above the frontier value `-u₃`, the
  superlevel sets of `H ∘ shape` within `Ω` are closed.
* `SymplecticGeometry.exists_modelHandle_glue`: the reparametrization `g₀` with its bounds, the
  strict plurisubharmonicity of `g₀ ∘ H ∘ shape` on `V'`, and the glued function `F`, by
  `SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_glue`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Corollary 4.4.
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {k m : ℕ}

/-- Let `H` be continuous at the points of the closure of `Ω₀` in the closed quadrant, with the
value `-u₃` at those of its frontier. Then for `c > -u₃` the set of the `p` with `shape p ∈ Ω₀`
and `c ≤ H (shape p)` is closed. -/
theorem isClosed_setOf_mem_le_comp_shape {H : ℝ × ℝ → ℝ} {Ω₀ : Set (ℝ × ℝ)} {u₃ c : ℝ}
    (hcl : ∀ q ∈ closure Ω₀, 0 ≤ q.1 → 0 ≤ q.2 →
      ContinuousAt H q ∧ (q ∈ frontier Ω₀ → H q = -u₃))
    (hc : -u₃ < c) :
    IsClosed {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
      shape p ∈ Ω₀ ∧ c ≤ H (shape p)} := by
  refine closure_subset_iff_isClosed.1 fun x hx ↦ ?_
  have hxΩ : shape x ∈ closure Ω₀ := map_mem_closure continuous_shape hx fun p hp ↦ hp.1
  obtain ⟨hHx, hfr⟩ := hcl _ hxΩ (shape_fst_nonneg x) (shape_snd_nonneg x)
  have hle : c ≤ H (shape x) := continuousWithinAt_const.closure_le hx
    (hHx.comp continuous_shape.continuousAt).continuousWithinAt fun p hp ↦ hp.2
  refine ⟨?_, hle⟩
  by_contra hx'
  have : shape x ∈ frontier Ω₀ := ⟨hxΩ, fun h ↦ hx' (interior_subset h)⟩
  linarith [hfr this]

/-- A lower bound for the model handle function `b t - s`, `b ≥ 0`, at a point `p` where
`s < μ` if `t ≤ γ ²`, and where `H (shape p) = b t - s` if `γ ² ≤ t`: if `-u₃ ≤ H (shape p)`
and `u₃ ≤ μ`, then `-μ ≤ b t - s` at `p`. -/
theorem neg_le_modelHandle {b γ μ u₃ : ℝ} {H : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)} (hb : 0 ≤ b) (hu₃μ : u₃ ≤ μ)
    (hs : (shape p).2 ≤ γ ^ 2 → (shape p).1 < μ)
    (hH : γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 b p)
    (hu : -u₃ ≤ H (shape p)) :
    -μ ≤ modelHandle k m 1 b p := by
  rcases le_or_gt (shape p).2 (γ ^ 2) with ht | ht
  · rw [modelHandle_def]
    nlinarith [hs ht, shape_snd_nonneg p]
  · rw [← hH ht.le]
    linarith

/-- **The strictly plurisubharmonic glue of the model handle with the collar.** Let `1 < a`, let
`Ω₀` be a set of the `(s, t)`-plane with `Ω = shape ⁻¹' Ω₀` open in `ℂᵏ × ℂᵐ`, and
`H : ℝ × ℝ → ℝ` smooth at `shape p` for `p ∈ Ω`, with the Levi form of `H ∘ shape` positive on
the complex tangencies of its level at `p`, and `H (shape p) = a t - s` if `γ ² ≤ t`. Suppose
that `s < μ` at the points of `Ω` with `t ≤ γ ²`, and that `H` is continuous at the points of the
closure of `Ω₀` in the closed quadrant, with the value `-u₃` at those of its frontier, where
`u₃ ≤ μ`.

Then for `c₀ > -u₃` and `η, ε, d > 0` with `c₀ + η < -1 - ε`, there are `C ≥ 0`, `κ` and
`λ > 0` such that `g₀ x = κ + λ exp ((C + 1) x)` has `g₀ (c₀ + η) = -μ - d`,
`a γ ² + μ + 2 d ≤ g₀ (-1 - ε) - g₀ (c₀ + η)` and `d / 2 < g₀ (-1) - g₀ (-1 - ε)`, and with
`V' = {p ∈ Ω | c₀ < H (shape p)}`:
* `g₀ ∘ H ∘ shape` is strictly plurisubharmonic at every point of `V'`;
* there is a function `F`, smooth and strictly plurisubharmonic at every point of `ℂᵏ × ℂᵐ`,
  equal to the model handle function `a t - s` off `V'` and to the smoothed maximum
  `smoothedMax d (a t - s) (g₀ (H (shape p)))` on `V'`. -/
theorem exists_modelHandle_glue {a γ μ u₃ c₀ η ε d : ℝ} {H : ℝ × ℝ → ℝ} {Ω₀ : Set (ℝ × ℝ)}
    (ha : 1 < a) (hu₃μ : u₃ ≤ μ)
    (hΩ : IsOpen (shape ⁻¹' Ω₀ : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))))
    (hH : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      ContDiffAt ℝ ∞ H (shape p) ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
        (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p))
    (hs : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      (shape p).2 ≤ γ ^ 2 → (shape p).1 < μ)
    (hcl : ∀ q ∈ closure Ω₀, 0 ≤ q.1 → 0 ≤ q.2 →
      ContinuousAt H q ∧ (q ∈ frontier Ω₀ → H q = -u₃))
    (hc₀u : -u₃ < c₀) (hη : 0 < η) (hε : 0 < ε) (hd : 0 < d)
    (hcη : c₀ + η < -1 - ε) :
    ∃ g₀ : ℝ → ℝ, ∃ C κ l : ℝ, 0 ≤ C ∧ 0 < l ∧ (∀ x, g₀ x = κ + l * exp ((C + 1) * x)) ∧
      g₀ (c₀ + η) = -μ - d ∧ a * γ ^ 2 + μ + 2 * d ≤ g₀ (-1 - ε) - g₀ (c₀ + η) ∧
      d / 2 < g₀ (-1) - g₀ (-1 - ε) ∧
      (∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
        c₀ < H (shape p) → IsStrictlyPlurisubharmonicAt (g₀ ∘ H ∘ shape) p) ∧
      ∃ F : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ,
        (∀ p, ContDiffAt ℝ ∞ F p ∧ IsStrictlyPlurisubharmonicAt F p) ∧
        (∀ p, ¬ (shape p ∈ Ω₀ ∧ c₀ < H (shape p)) → F p = modelHandle k m 1 a p) ∧
        ∀ p, shape p ∈ Ω₀ → c₀ < H (shape p) →
          F p = smoothedMax d (modelHandle k m 1 a p) (g₀ (H (shape p))) := by
  -- The compact part `K` of the superlevel set `{c₀ ≤ H ∘ shape}` below the height `γ ²`.
  set K : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    {p | shape p ∈ Ω₀ ∧ c₀ ≤ H (shape p)} ∩ {p | (shape p).2 ≤ γ ^ 2}
  have hK : IsCompact K := by
    refine (isCompact_setOfPred_shape_le (k := k) (m := m) (γ ^ 2) μ).of_isClosed_subset
      ((isClosed_setOf_mem_le_comp_shape hcl hc₀u).inter
        (isClosed_le (continuous_snd.comp continuous_shape) continuous_const)) ?_
    intro p ⟨⟨hp, _⟩, ht⟩
    exact ⟨ht, (hs p hp ht).le⟩
  have hHc : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      ContDiffAt ℝ ∞ (H ∘ shape) p := fun p hp ↦
    (hH p hp).1.comp p contDiff_shape.contDiffAt
  obtain ⟨C, hC, hCK⟩ := exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact hK
    (fun p hp ↦ (hHc p hp.1.1).of_le (by norm_cast)) fun p hp ↦ (hH p hp.1.1).2.1
  -- The reparametrization `g₀`.
  have hA : 0 < C + 1 := by linarith
  obtain ⟨κ, l, hl, hg₀, hg₁, hg₂⟩ := exists_const_add_mul_exp (B₁ := a * γ ^ 2 + μ + 2 * d)
    (B₂ := d / 2) (y₀ := -μ - d) hA hcη (by linarith : -1 - ε < -1)
  set g₀ : ℝ → ℝ := fun x ↦ κ + l * exp ((C + 1) * x)
  have hg₀s : ContDiff ℝ ∞ g₀ := by fun_prop
  have hg₀' : ∀ x, 0 < deriv g₀ x := fun x ↦ by
    rw [deriv_const_add_mul_exp]
    positivity
  have hg₀'' : ∀ x, C * deriv g₀ x ≤ iteratedDeriv 2 g₀ x :=
    mul_deriv_le_iteratedDeriv_two_const_add_mul_exp hl.le hA.le (by linarith)
  have hΨ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
      IsStrictlyPlurisubharmonicAt (modelHandle k m 1 a) p :=
    isStrictlyPlurisubharmonicAt_modelHandle (by linarith) ha
  -- `g₀ ∘ H ∘ shape` is strictly plurisubharmonic on `V'`.
  have hpsh : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      c₀ < H (shape p) → IsStrictlyPlurisubharmonicAt (g₀ ∘ H ∘ shape) p := by
    intro p hp hcp
    rcases le_or_gt (shape p).2 (γ ^ 2) with ht | ht
    · exact hCK g₀ (fun x _ ↦ (hg₀s.of_le (by norm_cast)).contDiffAt) (fun x _ ↦ hg₀' x)
        (fun x _ ↦ hg₀'' x) p ⟨⟨hp, hcp.le⟩, ht⟩
    · have hEq : g₀ ∘ H ∘ shape =ᶠ[𝓝 p] g₀ ∘ modelHandle k m 1 a := by
        filter_upwards [hΩ.mem_nhds hp, (isOpen_lt continuous_const
          (continuous_snd.comp continuous_shape)).mem_nhds ht] with y hy hyt
        simp only [Function.comp_apply, (hH y hy).2.2 (le_of_lt hyt)]
      refine IsStrictlyPlurisubharmonicAt.congr_of_eventuallyEq ?_ hEq
      refine (hΨ p).scalar_comp (hg₀s.of_le (by norm_cast)).contDiffAt ?_ (hg₀' _) ?_
      · exact (contDiff_modelHandle 1 a).contDiffAt
      · exact (mul_nonneg hC (hg₀' _).le).trans (hg₀'' _)
  refine ⟨g₀, C, κ, l, hC, hl, fun x ↦ rfl, hg₀, hg₁, hg₂, hpsh, ?_⟩
  -- The glue.
  set V' : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    {p | shape p ∈ Ω₀ ∧ c₀ < H (shape p)}
  have hV' : IsOpen V' :=
    (continuousOn_of_forall_continuousAt fun p hp ↦ (hHc p hp).continuousAt).isOpen_inter_preimage
      hΩ isOpen_Ioi
  -- Near a point off `V'`, the points of `V'` have `H ∘ shape < c₀ + η`, so
  -- `g₀ ∘ H ∘ shape + d ≤ -μ ≤ a t - s` there.
  have hfr : ∀ x ∉ V', ∀ᶠ y in 𝓝 x, y ∈ V' →
      g₀ (H (shape y)) + d ≤ modelHandle k m 1 a y := by
    intro x hx
    have hcl' := isClosed_setOf_mem_le_comp_shape (k := k) (m := m) hcl
      (c := c₀ + η) (by linarith)
    have hxK : x ∉ {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
        shape p ∈ Ω₀ ∧ c₀ + η ≤ H (shape p)} := fun ⟨h1, h2⟩ ↦ hx ⟨h1, by linarith⟩
    filter_upwards [hcl'.isOpen_compl.mem_nhds hxK] with y hy ⟨hyΩ, hcy⟩
    have hy' : H (shape y) < c₀ + η := by
      by_contra h
      exact hy ⟨hyΩ, not_lt.1 h⟩
    have hg : g₀ (H (shape y)) ≤ -μ - d :=
      hg₀ ▸ ((strictMono_const_add_mul_exp hl hA) hy').le
    have hΨy : -μ ≤ modelHandle k m 1 a y :=
      neg_le_modelHandle (by linarith) hu₃μ (hs y hyΩ) (hH y hyΩ).2.2 (by linarith)
    linarith
  obtain ⟨F, hF, hFΨ, hFV'⟩ := exists_isStrictlyPlurisubharmonicAt_glue (n := ⊤)
    (by norm_cast) hd hV' (contDiff_modelHandle 1 a)
    (fun p hp ↦ (hg₀s.contDiffAt.comp p (hHc p hp.1)).contDiffWithinAt) hΨ
    (fun p hp ↦ hpsh p hp.1 hp.2) hfr
  exact ⟨F, hF, hFΨ, fun p hp hcp ↦ hFV' p ⟨hp, hcp⟩⟩

end SymplecticGeometry

end
