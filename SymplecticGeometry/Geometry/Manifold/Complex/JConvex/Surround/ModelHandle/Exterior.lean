/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Collar

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SurroundFamily

/-!
# The `i`-convex model handle outside `Σ''`

Cieliebak and Eliashberg's Theorem 4.2 (i)–(iii) for the standard complex structure on
`ℂᵏ × ℂᵐ`, with the hypersurface `Σ''` of `Surround/ModelHandle/Collar.lean` in place of the
book's `Σ`.

## Main results

* `SymplecticGeometry.exists_modelHandle_exterior`: Theorem 4.2 (i)–(iii) of the book, with
  `Σ''` for the book's `Σ`. It takes the level function of
  `SymplecticGeometry.exists_modelHandle_collar_level`, for `σ = 1`, on the closed outside
  `Ωext ⊆ Ω` of `Σ''`, and adds two things. The first is a convex shape `χ` as in Theorem 4.1 but
  standard of slope `64`, so the shape of that theorem for `a = 64`: the top leaf `χ 1` of
  `SymplecticGeometry.exists_convexShapeFamily_surround` at the same `δ`. Its `Σ` agrees with the
  leaf `1` on `{γ ² ≤ t}`. The second is the strict plurisubharmonicity of `g ∘ Ψ` on
  `Ωext ∩ K` for compact `K` and convex enough `g`, from the Levi clause by
  `SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact`
  (`JConvex/Hypersurface.lean`), since `Ωext ∩ K` is compact. The book's `Σ` has a corner of
  class `C^{1,1}` where its Struwe curve meets the cylinder `r = δ`, so it is not a level of a
  function with nonzero gradient there. `Σ''` is the level `-1` of `Ψ`, where `∂H/∂t > 0`; the
  leaf `1` that it follows up to `t₁` and `Σ` are both the line `s = 64 t + 1` where `γ ² ≤ t`.
  See `ERRATA.md`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- **The model handle outside `Σ''`** (Cieliebak–Eliashberg, Theorem 4.2 (i)–(iii), for the
standard complex structure, with the hypersurface `Σ''` in place of the book's `Σ`). For `1 < a`,
`0 < γ` and every small `δ > 0`: `δ < γ`; there is a shape `χ`, smooth on `(δ, ∞)` and continuous
on `[δ, ∞)`, an `i`-convex shape at every `r > δ`, equal to `√(64 r² + 1)` on `[γ, ∞)`, with
slope tending to `+∞` at `δ` and `1 < χ δ < 1 + γ`. So `χ` is a shape as in Theorem 4.1, but
standard of slope `64`: it is the shape of that theorem for `a = 64`, not for `a`. There are
leaves `ρ`, heights `t₁` and `δ₁`, a function `G` and a function `H` of the shape coordinates with
the properties of `SymplecticGeometry.exists_modelHandle_collar_level` for `σ = 1`, its
pointwise clauses being stated on the closed outside `Ωext = modelHandleExterior k m (ρ 1) t₁ G`
of `Σ''` instead of on the open set `Ω`. Left out are `Ω` and its openness, the bounds `-2 < H`
and `H < -1 ↔ p ∉ Ωext`, and the clause on `H` along the axis `{0} × (t', ∞)` with
`t' < ρ 1 0 ^ 2`. Moreover, for every compact `K` there is `C ≥ 0` such that `g ∘ H ∘ shape` is
strictly plurisubharmonic on `Ωext ∩ K` for every `g` that is `C²` on the values of `H ∘ shape`
there, with `0 < g'` and `C g' ≤ g''`.

The leaves and `χ` come from two separate constructions. Both the leaf `1` and the
hypersurface of `χ` are the line `s = 64 t + 1` where `γ ² ≤ t`, and the cylinder of the
leaf `1` has radius `ρ 1 0 < δ`, so it lies inside that of `χ`. -/
theorem exists_modelHandle_exterior {a γ : ℝ} (ha : 1 < a) (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, δ < γ ∧
      (∃ χ : ℝ → ℝ, ContDiffOn ℝ ∞ χ (Ioi δ) ∧ ContinuousOn χ (Ici δ) ∧
        (∀ r, δ < r → IsConvexShapeAt χ r) ∧ (∀ r, γ ≤ r → χ r = √(64 * r ^ 2 + 1)) ∧
        Tendsto (deriv χ) (𝓝[>] δ) atTop ∧ 1 < χ δ ∧ χ δ < 1 + γ) ∧
      ∃ γ' t₁ : ℝ, 0 < γ' ∧ δ < γ' ∧ γ' ^ 2 < t₁ ∧ t₁ < γ ^ 2 ∧
      ∃ u₂ > 1, u₂ < 1 + γ' ∧ ∃ ε > 0, ∃ σ > 0, ∃ ρ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
        IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
          0 ≤ deriv (ρ u) R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ) σ) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ →
        ρ u R ^ 2 = T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧
        0 ≤ deriv (T u) s ∧
        deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
        deriv (fun u' ↦ T u' s) u < 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
        ρ u R = √(R ^ 2 - u) / 8) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
        (γ' ≤ ρ u R ∨ 64 * γ' ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8) ∧
      (∃ u₁ < 1, ∀ u ∈ Icc u₁ u₂, ∀ R ∈ Icc 0 1, ρ u R = ρ u 0) ∧
      0 < ρ 1 0 ∧ ρ 1 0 < δ ∧
      ∃ δ₁ : ℝ, ρ 1 0 < δ₁ ∧ δ₁ ^ 2 < t₁ ∧
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ EqOn G (fun t ↦ 64 * t) (Iic t₁) ∧
        EqOn G (fun t ↦ a * t) (Ici (γ ^ 2)) ∧
      ∃ H : ℝ × ℝ → ℝ, (∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
        ContinuousAt (H ∘ shape) p ∧
        ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
        fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
        (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
        (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
        ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2))) ∧
      ∀ K : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)), IsCompact K →
        ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ,
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K),
            ContDiffAt ℝ 2 g t) →
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K), 0 < deriv g t) →
          (∀ t ∈ (H ∘ shape) '' (modelHandleExterior k m (ρ 1) t₁ G ∩ K),
            C * deriv g t ≤ iteratedDeriv 2 g t) →
          ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G ∩ K,
            IsStrictlyPlurisubharmonicAt (g ∘ H ∘ shape) p := by
  filter_upwards [exists_modelHandle_collar_level (k := k) (m := m) ha hγ one_pos,
    exists_convexShapeFamily_surround hγ 0, Ioo_mem_nhdsGT hγ] with δ hlev hfam hδγ
  obtain ⟨γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs, hρc, hTs,
    hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG, hG₆₄, hGa, H,
    Ω, -, hΩ, hHΩ, -⟩ := hlev
  -- On `Ωext ⊆ Ω`, the clauses of the level function, without those of its values below `-1`.
  have hH : ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G,
      ContinuousAt (H ∘ shape) p ∧
      ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
      fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
      (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
      (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
      ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2)) :=
    fun p hp ↦ by
      obtain ⟨hc, hs, hd₁, hd₂, hl, hm, -, he, -, hn⟩ := hHΩ p (hΩ hp)
      exact ⟨hc, hs, hd₁, hd₂, hl, hm, he, hn⟩
  obtain ⟨χ, -, hχs, hχc, -, hχconv, -, hχstd, -, -, hχt, -, -, hχ1, hχ1'⟩ := hfam
  have h1 : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith [hδγ.1], le_rfl⟩
  have h1' : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by nlinarith, hu₂.le⟩
  -- The closed outside of `Σ''` is closed, since the leaf `1` is continuous up to the axis.
  have hS : IsClosed (modelHandleExterior k m (ρ 1) t₁ G) :=
    isClosed_modelHandleExterior (continuousOn_cylinderLeaf hσ hρs.continuousOn hTs.continuousOn
      hρT h1' fun R hR ↦ (cylinderLeaf_pos_of_nonneg (fun u hu R hR ↦ (hρc u hu R hR).1.pos_value)
        hconst h1'.1 ⟨hu₁.le, hu₂.le⟩ hR).le) hG.continuous
  refine ⟨hδγ.2, ⟨χ 1, hχs 1 h1, hχc 1 h1, hχconv 1 h1,
    fun r hr ↦ by rw [hχstd 1 h1 r hr]; norm_num,
    hχt 1 h1, hχ1, hχ1'⟩, γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ, hσ, ρ, T, hρs,
    hρc, hTs, hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG, hG₆₄,
    hGa, H, hH, fun K hK ↦ ?_⟩
  -- On a compact set, the Levi clause gives a convex reparametrization.
  refine exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact (hK.inter_left hS) ?_ ?_
  all_goals
    intro p hp
    obtain ⟨-, hHs, -, -, hLevi, -⟩ := hH p hp.1
  · exact (hHs.of_le (by simp)).comp p contDiff_shape.contDiffAt
  · exact hLevi

end SymplecticGeometry

end
