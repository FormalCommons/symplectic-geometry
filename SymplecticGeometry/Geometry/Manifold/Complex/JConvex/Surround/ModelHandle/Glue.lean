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
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm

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
  `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_glue`.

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
  have hle : c ≤ H (shape x) := by
    have h := ((hHx.comp continuous_shape.continuousAt).continuousWithinAt
      (s := {p | shape p ∈ Ω₀ ∧ c ≤ H (shape p)})).mem_closure_image hx
    refine closure_minimal (s := (H ∘ shape) '' {p | shape p ∈ Ω₀ ∧ c ≤ H (shape p)})
      (t := Ici c) ?_ isClosed_Ici h
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  refine ⟨?_, hle⟩
  by_contra hx'
  have : shape x ∈ frontier Ω₀ := ⟨hxΩ, fun h ↦ hx' (interior_subset h)⟩
  linarith [hfr this]

/-- The constants of the reparametrization: for `x₀ < x₁ < x₂` and any `B`, `d > 0`, `y₀`, there
are `κ` and `λ > 0` such that `g x = κ + λ exp (A x)`, for `A > 0`, has `g x₀ = y₀`,
`B ≤ g x₁ - g x₀` and `d / 2 < g x₂ - g x₁`. -/
private theorem exists_const_add_mul_exp {A x₀ x₁ x₂ B d y₀ : ℝ} (hA : 0 < A) (h₀₁ : x₀ < x₁)
    (h₁₂ : x₁ < x₂) (hd : 0 < d) :
    ∃ κ l : ℝ, 0 < l ∧ κ + l * exp (A * x₀) = y₀ ∧
      B ≤ (κ + l * exp (A * x₁)) - (κ + l * exp (A * x₀)) ∧
      d / 2 < (κ + l * exp (A * x₂)) - (κ + l * exp (A * x₁)) := by
  have e₁ : 0 < exp (A * x₁) - exp (A * x₀) :=
    sub_pos.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left h₀₁ hA))
  have e₂ : 0 < exp (A * x₂) - exp (A * x₁) :=
    sub_pos.2 (exp_lt_exp.2 (mul_lt_mul_of_pos_left h₁₂ hA))
  set l := max (B / (exp (A * x₁) - exp (A * x₀))) (d / (exp (A * x₂) - exp (A * x₁))) + 1
  have hl₂ : d / (exp (A * x₂) - exp (A * x₁)) + 1 ≤ l := by simp [l]
  have hl₁ : B / (exp (A * x₁) - exp (A * x₀)) ≤ l := by
    simp only [l]
    linarith [le_max_left (B / (exp (A * x₁) - exp (A * x₀)))
      (d / (exp (A * x₂) - exp (A * x₁)))]
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hl₂
  refine ⟨y₀ - l * exp (A * x₀), l, hl, by ring, ?_, ?_⟩
  · have := (div_le_iff₀ e₁).1 hl₁
    linarith
  · have := mul_le_mul_of_nonneg_right hl₂ e₂.le
    rw [add_mul, div_mul_cancel₀ _ e₂.ne'] at this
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
  obtain ⟨κ, l, hl, hg₀, hg₁, hg₂⟩ := exists_const_add_mul_exp (B := a * γ ^ 2 + μ + 2 * d)
    (y₀ := -μ - d) hA hcη (by linarith : -1 - ε < -1) hd
  set g₀ : ℝ → ℝ := fun x ↦ κ + l * exp ((C + 1) * x) with hg₀def
  have hg₀s : ContDiff ℝ ∞ g₀ := by fun_prop
  have hg₀d : ∀ x, deriv g₀ x = l * (C + 1) * exp ((C + 1) * x) := fun x ↦ by
    rw [← iteratedDeriv_one, hg₀def, iteratedDeriv_const_add (by norm_num),
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    ring
  have hg₀' : ∀ x, 0 < deriv g₀ x := fun x ↦ by
    rw [hg₀d]
    positivity
  have hg₀'' : ∀ x, C * deriv g₀ x ≤ iteratedDeriv 2 g₀ x := fun x ↦ by
    rw [hg₀d, hg₀def, iteratedDeriv_const_add (by norm_num), iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul]
    have : 0 ≤ l * (C + 1) * exp ((C + 1) * x) := by positivity
    nlinarith
  have hg₀mono : StrictMono g₀ := fun x y hxy ↦ by
    simp only [hg₀def]
    gcongr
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
  -- The glue, on the model space seen as a complex manifold.
  set V' : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    {p | shape p ∈ Ω₀ ∧ c₀ < H (shape p)}
  have hV' : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hp, hcp⟩
    filter_upwards [hΩ.mem_nhds hp, (hHc p hp).continuousAt.eventually (lt_mem_nhds hcp)]
      with y hy hcy using ⟨hy, hcy⟩
  -- Near a point off `V'`, the points of `V'` have `H ∘ shape < c₀ + η`, so
  -- `g₀ ∘ H ∘ shape + d ≤ -μ ≤ a t - s` there.
  have hfr : ∀ x ∈ univ \ V', ∀ᶠ y in 𝓝 x, y ∈ V' →
      g₀ (H (shape y)) + d ≤ modelHandle k m 1 a y := by
    intro x ⟨_, hx⟩
    have hcl' := isClosed_setOf_mem_le_comp_shape (k := k) (m := m) hcl
      (c := c₀ + η) (by linarith)
    have hxK : x ∉ {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) |
        shape p ∈ Ω₀ ∧ c₀ + η ≤ H (shape p)} := fun ⟨h1, h2⟩ ↦ hx ⟨h1, by linarith⟩
    filter_upwards [hcl'.isOpen_compl.mem_nhds hxK] with y hy ⟨hyΩ, hcy⟩
    have hy' : H (shape y) < c₀ + η := by
      by_contra h
      exact hy ⟨hyΩ, not_lt.1 h⟩
    have hg : g₀ (H (shape y)) ≤ -μ - d := hg₀ ▸ (hg₀mono hy').le
    have hΨy : -μ ≤ modelHandle k m 1 a y := by
      rcases le_or_gt (shape y).2 (γ ^ 2) with ht | ht
      · rw [modelHandle_def]
        nlinarith [hs y hyΩ ht, shape_snd_nonneg y]
      · rw [← (hH y hyΩ).2.2 ht.le]
        linarith
    linarith
  obtain ⟨F, hF, hFΨ, -, hFV'⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_glue
    (n := ⊤) (E := EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (by norm_cast) hd
    isOpen_univ hV' (φ := modelHandle k m 1 a) (ψ := g₀ ∘ H ∘ shape)
    (contMDiffOn_iff_contDiffOn.2 (contDiff_modelHandle 1 a).contDiffOn)
    (contMDiffOn_iff_contDiffOn.2 fun p hp ↦
      (hg₀s.contDiffAt.comp p (hHc p hp.1)).contDiffWithinAt)
    (fun p _ ↦ isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2 (hΨ p))
    (fun p hp ↦ isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.2
      (hpsh p hp.1 hp.2))
    hfr (fun x hx ↦ (hx.2 (mem_univ x)).elim)
  refine ⟨F, fun p ↦ ?_, fun p hp ↦ hFΨ ⟨mem_univ p, hp⟩, fun p hp hcp ↦ hFV' p ⟨mem_univ p,
    hp, hcp⟩⟩
  obtain ⟨h1, h2⟩ := hF p (Or.inl (mem_univ p))
  exact ⟨contMDiffAt_iff_contDiffAt.1 h1,
    isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.1 h2⟩

end SymplecticGeometry

end
