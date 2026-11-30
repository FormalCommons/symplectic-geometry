/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Level

import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Basic

/-!
# The level function of the model handle on an open set around `Ωext`

The function part of Cieliebak and Eliashberg's Corollary 4.3: the level function of
`SymplecticGeometry.exists_modelHandle_exterior_level` keeps its clauses on an open set `Ω`
around the closed outside `Ωext` of `Σ''`, where it takes values above `-1 - σ` and is below
`-1` exactly off `Ωext`.

## Main results

* `SymplecticGeometry.mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le`: up to the height
  `t₀` from which `Σ''` is a graph, the closed outside of `Σ''` in the shape coordinates is the
  closed outside of the leaf `1`.
* `SymplecticGeometry.exists_modelHandle_collar_level`: the data of
  `SymplecticGeometry.exists_modelHandle_exterior_level` together with an open set `Ω ⊇ Ωext` on
  which the clauses of that theorem hold, with values above `-1 - σ`, below `-1` exactly off
  `Ωext`, and smooth with `∂/∂t > 0` on the axis above a height below `ρ 1 0 ²`. The proof
  re-runs that of `exists_modelHandle_exterior_level` with the outer leaf `1` replaced by a leaf
  `u₃ ∈ (1, min u₂ (1 + σ))`: `Ω` is the set of points below `t₀` strictly above the leaf `u₃`,
  together with the points above the height `θ` of the gluing strictly inside the graph
  `s = G t + u₃`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- **Up to `t₀`, the closed outside of `Σ''` is the closed outside of the leaf `1`.** For
leaves as in `SymplecticGeometry.cylinderLeaf_sq_eq_or_lt` and `g` equal to `64 t` up to
`t₀ ≥ γ ²`, a point `q` of the closed quadrant with `0 ≤ ρ 1 √s` and `t ≤ t₀` lies in
`SymplecticGeometry.modelHandleShapeExterior (ρ 1) t₀ g` exactly when `ρ 1 √s ² ≤ t`. -/
theorem mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le {γ δ u₂ ε t₀ : ℝ}
    {ρ T : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hu₂ : 1 ≤ u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) (hγt₀ : γ ^ 2 ≤ t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1) (ht : q.2 ≤ t₀) :
    q ∈ modelHandleShapeExterior (ρ 1) t₀ g ↔ ρ 1 √q.1 ^ 2 ≤ q.2 :=
  ⟨fun hq ↦ cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ hu₂ hε hpos hρu hρT hTu hstd₀ hstd
    hg₆₄ hγt₀ hq₁ hq₂ hρq hq ht,
    fun h ↦ mem_modelHandleShapeExterior.2 (Or.inl ⟨ht, (Real.le_sqrt hρq hq₂).2 h⟩)⟩

/-- **The level function of the model handle on an open set around `Ωext`**, the function part
of Cieliebak–Eliashberg, Corollary 4.3. For `1 < a`, `0 < γ`, `0 < σ` and every small `δ > 0`,
there are data `γ'`, `t₁`, `u₂`, `ε`, `σ₀`, `ρ`, `T`, `δ₁`, `G` with the properties that
`SymplecticGeometry.exists_modelHandle_exterior_level` gives them, a function `H` of the shape
coordinates `(s, t)` and an open set `Ω` containing `Ωext = modelHandleExterior k m (ρ 1) t₁ G`
with the following properties. At each `p ∈ Ω`, the function `H ∘ shape` is continuous at `p`;
`H` is smooth at `shape p` with `∂H/∂t > 0` and `∂H/∂s ≤ 0` there; the Levi form of `H ∘ shape`
at `p` is positive on the complex tangencies of its level; `H ∘ shape` agrees with `a t - s` if
`γ ² ≤ t`; its value is greater than `-1 - σ`; it is `-1` exactly when `p ∈ Σ''`, the points with
`t ≤ t₁` and `ρ 1 √s = √t` or with `t₁ ≤ t` and `s = G t + 1`; it is less than `-1` exactly when
`p ∉ Ωext`; and if `s ≤ 1` and `t ≤ δ₁ ²`, its value is that of `H` at the point `(0, t)` of the
axis. Moreover there is a height `t' < ρ 1 0 ²` such that at each point `(0, t)` of the axis with
`t' < t`, `H` is smooth with `∂H/∂t > 0`. -/
theorem exists_modelHandle_collar_level {a γ σ : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hσ : 0 < σ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ γ' t₁ : ℝ, 0 < γ' ∧ δ < γ' ∧ γ' ^ 2 < t₁ ∧ t₁ < γ ^ 2 ∧
      ∃ u₂ > 1, u₂ < 1 + γ' ∧ ∃ ε > 0, ∃ σ₀ > 0, ∃ ρ T : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi 0) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R →
        IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧
          0 ≤ deriv (ρ u) R) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ioo (-σ₀) σ₀) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → R ^ 2 < σ₀ →
        ρ u R ^ 2 = T u (R ^ 2)) ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ s ∈ Ico 0 σ₀, 0 < T u s ∧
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
      ∃ H : ℝ × ℝ → ℝ, ∃ Ω : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        IsOpen Ω ∧ modelHandleExterior k m (ρ 1) t₁ G ⊆ Ω ∧
        (∀ p ∈ Ω,
          ContinuousAt (H ∘ shape) p ∧
          ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
          fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
          (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
          -1 - σ < H (shape p) ∧
          (H (shape p) = -1 ↔ (shape p).2 ≤ t₁ ∧ ρ 1 √(shape p).1 = √(shape p).2 ∨
            t₁ ≤ (shape p).2 ∧ (shape p).1 = G (shape p).2 + 1) ∧
          (H (shape p) < -1 ↔ p ∉ modelHandleExterior k m (ρ 1) t₁ G) ∧
          ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2))) ∧
        ∃ t' < ρ 1 0 ^ 2, ∀ t, t' < t →
          ContDiffAt ℝ ∞ H (0, t) ∧ 0 < fderiv ℝ H (0, t) (0, 1) := by
  -- The data are chosen as in `exists_modelHandle_exterior_level`.
  obtain ⟨t₀, ⟨G, hG, hG₆₄, hGa, hG'⟩, ht₀, ht₀γ⟩ :=
    ((eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici ha (by norm_num : (1 : ℝ) < 64)
      (pow_pos hγ 2)).and (Ioo_mem_nhdsGT (pow_pos hγ 2))).exists
  set γ' := √(t₀ / 2)
  have hγ' : 0 < γ' := Real.sqrt_pos.2 (by linarith)
  have hγ't₀ : γ' ^ 2 = t₀ / 2 := Real.sq_sqrt (by linarith)
  set θ := 3 * t₀ / 4 with hθdef
  have hθ : γ' ^ 2 < θ := by linarith
  have hθt₀ : θ < t₀ := by linarith
  filter_upwards [exists_shapeFoliation_cylinder hγ', Ioo_mem_nhdsGT hγ'] with δ hδ' hδγ'
  obtain ⟨hδ, hδγ⟩ := hδγ'
  obtain ⟨u₂, hu₂, hu₂γ, ε, hε, σ₀, hσ₀, ρ, T, hρs, hρc, hTs, hρT, hTc, hstd₀, hstd,
    ⟨u₁, hu₁, hconst⟩, hρ1⟩ := hδ'
  obtain ⟨φ, hφ₀, hφ⟩ := exists_contDiff_shapeLevel_overR_overS hσ₀ hρs hρc hTs hρT hTc
  obtain ⟨hpos, hρu, hρT₀, hTu⟩ := cylinderLeaf_pos_and_deriv_neg_of_overR_overS hσ₀ hρc hρT hTc
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have h1 : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hu₂.le⟩
  obtain ⟨u₁', ⟨hu₁'₀, hu₁'₁⟩, hconst', hρ1pos, hδ₁, hδ₁δ⟩ :=
    exists_mem_Ico_cylinderLeaf_eq_apply_zero hδ hu₂.le hε.le hpos hρu hρT₀ hTu hstd₀ hu₁ hconst
  set δ₁ := ρ u₁' 0
  have hδγ' : δ ^ 2 < γ' ^ 2 := pow_lt_pow_left₀ hδγ hδ.le two_ne_zero
  set w := min (min (-64 * δ ^ 2 + ε) 1) (-64 * δ₁ ^ 2)
  have hw : -64 * δ ^ 2 < w := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  set u' := (-64 * δ ^ 2 + w) / 2 with hu'def
  set u'' := (-64 * δ ^ 2 + u') / 2 with hu''def
  have hwε : w ≤ -64 * δ ^ 2 + ε := (min_le_left _ _).trans (min_le_left _ _)
  have hw₁ : w ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hwδ₁ : w ≤ -64 * δ₁ ^ 2 := min_le_right _ _
  have hu''u' : u'' < u' := by linarith
  obtain ⟨χ, hχs, -, -, hχ₀, hχ₁, -⟩ :=
    Real.exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo (neg_lt_neg hu''u') one_pos
  -- The outer leaf `u₃ ∈ (1, min u₂ (1 + σ))` of the open set.
  set u₃ := min ((1 + u₂) / 2) (1 + σ / 2)
  have hu₃₁ : 1 < u₃ := lt_min (by linarith) (by linarith)
  have hu₃₂ : u₃ < u₂ := (min_le_left _ _).trans_lt (by linarith)
  have hu₃σ : u₃ < 1 + σ := (min_le_right _ _).trans_lt (by linarith)
  have h3 : u₃ ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hu₃₂.le⟩
  have hρ3₀ : ∀ R, 0 ≤ R → 0 ≤ ρ u₃ R := fun R hR ↦ by
    rcases hR.eq_or_lt with rfl | hR
    · rw [← hconst u₃ ⟨by linarith, hu₃₂.le⟩ 1 ⟨zero_le_one, le_rfl⟩]
      exact (hpos u₃ h3 1 one_pos).le
    · exact (hpos u₃ h3 R hR).le
  -- The leaf `u₃` is continuous up to the axis, so the open set is open.
  have hρ3 : ContinuousOn (ρ u₃) (Ici 0) :=
    continuousOn_Ici_of_sq_eq_comp_sq hσ₀ (hρs.continuousOn.uncurry_left u₃ h3)
      ((hTs.continuousOn.uncurry_left u₃ h3).continuousAt (Ioo_mem_nhds (by linarith) hσ₀))
      (hρT u₃ h3) hρ3₀
  set Ω₀ : Set (ℝ × ℝ) :=
    {q | q.2 < t₀ ∧ ρ u₃ √q.1 ^ 2 < q.2} ∪ {q | θ < q.2 ∧ q.1 < G q.2 + u₃}
  have hΩ₀ : IsOpen Ω₀ := by
    have hc : Continuous fun q : ℝ × ℝ ↦ ρ u₃ √q.1 :=
      (hρ3.comp_continuous Real.continuous_sqrt fun x ↦ Real.sqrt_nonneg x).comp continuous_fst
    exact ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (hc.pow 2) continuous_snd)).union
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_fst ((hG.continuous.comp continuous_snd).add continuous_const)))
  have hA0 := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT₀ hTu le_rfl h1 h3 hu₃₁
  simp only [Real.sqrt_zero] at hA0
  refine ⟨γ', t₀, hγ', hδγ, by linarith, ht₀γ, u₂, hu₂, hu₂γ, ε, hε, σ₀, hσ₀, ρ, T, hρs, hρc,
    hTs, hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ1pos, hρ1, δ₁, hδ₁, by linarith, G, hG,
    hG₆₄, hGa, glueShapeLevel φ G χ θ, shape ⁻¹' Ω₀, hΩ₀.preimage continuous_shape,
    fun p hp ↦ ?_, fun p hp ↦ ?_, ρ u₃ 0 ^ 2, hA0, fun t ht ↦ ?_⟩
  · -- `Ωext ⊆ Ω`: below `θ` a point of `Ωext` is on or above the leaf `1`, so strictly above
    -- the leaf `u₃`; above `θ` it is inside the graph `s = G t + 1`.
    replace hp := mem_modelHandleExterior.1 hp
    have hq₁ := shape_fst_nonneg p
    have hq₂ := shape_snd_nonneg p
    have hρq : 0 ≤ ρ 1 √(shape p).1 := by
      rcases hq₁.eq_or_lt with h | h
      · rw [← h, Real.sqrt_zero]
        exact hρ1pos.le
      · exact (hpos 1 h1 _ (Real.sqrt_pos.2 h)).le
    have hin : (shape p).2 ≤ t₀ → ρ 1 √(shape p).1 ^ 2 ≤ (shape p).2 :=
      cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ hu₂.le hε.le hpos hρu hρT₀ hTu hstd₀ hstd
        hG₆₄ (by linarith) hq₁ hq₂ hρq hp
    refine mem_preimage.2 ?_
    rcases le_or_gt (shape p).2 θ with hθp | hθp
    · have := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT₀ hTu hq₁ h1 h3 hu₃₁
      exact Or.inl ⟨by linarith, by simp only at this; linarith [hin (by linarith)]⟩
    · refine Or.inr ⟨hθp, ?_⟩
      rcases le_or_gt (shape p).2 t₀ with ht | ht
      · have := (cylinderLeaf_sq_le_iff hδ hδγ h1 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hq₁
          (by linarith)).1 (hin ht)
        rw [hG₆₄ (mem_Iic.2 ht)]
        linarith
      · rcases mem_modelHandleShapeExterior.1 hp with ⟨h, -⟩ | ⟨-, h⟩
        · linarith
        · linarith
  · -- The clauses at a point of `Ω`.
    replace hp : shape p ∈ Ω₀ := mem_preimage.1 hp
    have hq₁ := shape_fst_nonneg p
    have hq₂ := shape_snd_nonneg p
    have hρq : 0 ≤ ρ 1 √(shape p).1 := by
      rcases hq₁.eq_or_lt with h | h
      · rw [← h, Real.sqrt_zero]
        exact hρ1pos.le
      · exact (hpos 1 h1 _ (Real.sqrt_pos.2 h)).le
    -- Up to `t₀`, the point is on or above the leaf `u₃`.
    have hle : (shape p).2 ≤ t₀ → ρ u₃ √(shape p).1 ^ 2 ≤ (shape p).2 := fun ht ↦ by
      rcases hp with ⟨-, h⟩ | ⟨hθp, h⟩
      · exact h.le
      · rw [hG₆₄ (mem_Iic.2 ht)] at h
        exact (cylinderLeaf_sq_le_iff hδ hδγ h3 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hq₁
          (by linarith)).2 h.le
    have hq : ρ u₃ √(shape p).1 ^ 2 ≤ (shape p).2 ∨ θ < (shape p).2 := by
      rcases hp with ⟨-, h⟩ | ⟨hθp, -⟩
      · exact Or.inl h.le
      · exact Or.inr hθp
    obtain ⟨hc, hd₁, hd₂, hl⟩ := contDiffAt_glueShapeLevel hδ hδγ hu₃₂ hpos hρu hρT₀ hTu hstd₀
      hstd hφ₀ hφ hG hG₆₄ hG' hχs hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ
      hθt₀ hq₁ hq₂ hq
    -- The glued level is above `-u₃ > -1 - σ`, and below `-1` exactly off `Ωext`.
    have hlow : -1 - σ < glueShapeLevel φ G χ θ (shape p) ∧
        (glueShapeLevel φ G χ θ (shape p) < -1 ↔ p ∉ modelHandleExterior k m (ρ 1) t₀ G) := by
      rw [mem_modelHandleExterior]
      rcases le_or_gt (shape p).2 t₀ with ht | ht
      · obtain ⟨hN₁, hN₂, -⟩ := neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff hδ hδγ
          hu₃₂.le hpos hρu hρT₀ hTu hstd₀ hstd hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u'
          (by linarith) (by linarith) hu₃₁.le hθ hq₁ hq₂ ht (hle ht)
        rw [hN₂, mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le hδ hδγ hu₂.le hε.le hpos
          hρu hρT₀ hTu hstd₀ hstd hG₆₄ (by linarith) hq₁ hq₂ hρq ht, not_le]
        exact ⟨by linarith, Iff.rfl⟩
      · have hs : (shape p).1 < G (shape p).2 + u₃ := by
          rcases hp with ⟨h, -⟩ | ⟨-, h⟩
          · linarith
          · exact h
        rw [glueShapeLevel_of_le φ G χ (by linarith), mem_modelHandleShapeExterior]
        refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
        · rintro (⟨h', -⟩ | ⟨-, h'⟩) <;> linarith
        · push Not at h
          linarith [h.2 ht.le]
    refine ⟨hc.continuousAt.comp continuous_shape.continuousAt, hc, hd₁, hd₂,
      isLeviPosShapeLevelAt_iff.1 hl p rfl, fun ht ↦ ?_, hlow.1, ?_, hlow.2, fun hs ht ↦ ?_⟩
    · -- From `γ ²` on, the glued level is `G t - s = a t - s`.
      rw [glueShapeLevel_of_le φ G χ (by linarith), hGa (mem_Ici.2 ht), modelHandle_def]
      ring
    · -- On `Ωext` this is the level `-1` there; off `Ωext` both sides fail.
      by_cases hpe : p ∈ modelHandleExterior k m (ρ 1) t₀ G
      · exact glueShapeLevel_eq_neg_one_iff_of_mem_exterior hδ hδγ hu₂.le hpos hρu hρT₀ hTu
          hstd₀ hstd hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ hθt₀
          hq₁ hq₂ hρq (mem_modelHandleExterior.1 hpe)
      · refine iff_of_false (hlow.2.2 hpe).ne fun h ↦ hpe (mem_modelHandleExterior.2 ?_)
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact mem_modelHandleShapeExterior.2 (Or.inl ⟨h, h'.le⟩)
        · exact mem_modelHandleShapeExterior.2 (Or.inr ⟨h, h'.le⟩)
    · -- Near the cylinder, the glued level depends on `t` alone.
      exact glueShapeLevel_eq_glueShapeLevel_zero_snd (g := G) (θ := θ) hpos hρu hρT₀ hTu hφ₀
        hχ₀ (by linarith) (hu₁'₁.trans hu₃₁).le hu₃₂.le
        (fun u hu ↦ hconst' u ⟨hu.1, hu.2.trans hu₃₂.le⟩) (by linarith) (by linarith) hq₁ hs
        (by linarith) (hle (by linarith))
  · -- On the axis above the leaf `u₃`, the glued level is smooth with `∂/∂t > 0`.
    have hq : ρ u₃ √(0 : ℝ) ^ 2 ≤ t ∨ θ < t := Or.inl (by rw [Real.sqrt_zero]; exact ht.le)
    obtain ⟨hc, hd₁, -, -⟩ := contDiffAt_glueShapeLevel (q := (0, t)) hδ hδγ hu₃₂ hpos hρu hρT₀
      hTu hstd₀ hstd hφ₀ hφ hG hG₆₄ hG' hχs hχ₀ hχ₁ (by linarith) hu''u' (by linarith)
      (by linarith) hθ hθt₀ le_rfl ((sq_nonneg _).trans ht.le) hq
    exact ⟨hc, hd₁⟩

end SymplecticGeometry

end
