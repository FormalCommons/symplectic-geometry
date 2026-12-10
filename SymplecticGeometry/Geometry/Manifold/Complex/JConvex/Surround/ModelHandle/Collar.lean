/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Level
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.StrictMonoExtension
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ModelHandle.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SurroundFamily

/-!
# The level function and the collar of the model handle

The function of Cieliebak and Eliashberg's Theorem 4.2 (i)–(iii) for the standard complex
structure on `ℂᵏ × ℂᵐ`, without its plurisubharmonic clause, and their Corollary 4.3: the level
function keeps its clauses on an open set `Ω` around the closed outside `Ωext` of `Σ''`, where it
takes values above `-1 - σ` and is below `-1` exactly off `Ωext`; on compact subsets of `Ω` it
is strictly plurisubharmonic after a convex enough reparametrization; and near the cylinder `√t`
is a smooth increasing function of it.

## Main results

* `SymplecticGeometry.exists_modelHandle_collar_level`: the hypersurface `Σ''`, the leaf `1`
  up to a height `t₁` and then the graph `s = G t + 1`, with the leaves stated with every
  property of `SymplecticGeometry.exists_shapeFoliation_cylinder` for a `γ'` with `γ' ² < t₁`,
  so that later steps can use what the leaf `1` is, and a function `H` of the shape coordinates
  and an open set `Ω ⊇ Ωext` on which `H ∘ shape` is smooth with the signs of the book,
  Levi-positive on its levels, equal to `a t - s` from `γ ²` on, above `-1 - σ`, `-1` exactly
  on `Σ''`, below `-1` exactly off `Ωext`, and a function of `t` alone near the cylinder; `H`
  is also smooth with `∂/∂t > 0` on the axis above a height below `ρ 1 0 ²`. The data are
  chosen in this order: `t₁ = t₀` and `G` from
  `SymplecticGeometry.eventually_exists_contDiff_eqOn_mul_Iic_eqOn_mul_Ici`, then `γ'` and `θ`
  with `γ' ² < θ < t₀`, then `δ` and the leaves of
  `SymplecticGeometry.exists_shapeFoliation_cylinder` for `γ'`, then the band `u'' < u'` of the
  cutoff `χ`, below the label `-64 δ₁ ²` of the leaf through the axis at the height `δ₁ ²`
  (`SymplecticGeometry.exists_mem_Ico_cylinderLeaf_eq_apply_zero`), with `χ` from
  `Real.exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo`, and last a leaf
  `u₃ ∈ (1, min u₂ (1 + σ))`: `Ω` is the set of points below `t₀` strictly above the leaf `u₃`,
  together with the points above the height `θ` of the gluing strictly inside the graph
  `s = G t + u₃`. The theorem exports `u₃` and this set `Ω₀` of the `(s, t)`-plane, whose
  frontier in the quadrant is the leaf `u₃` below `t₀` and the graph from `t₀` on, where the
  level is `-u₃`, and the bounds `min 64 a * t ≤ G t ≤ max 64 a * t` and
  `s < max 64 a * γ ² + 1 + σ` on `Ω` up to the height `γ ²`. The clauses at a point come from
  `SymplecticGeometry.contDiffAt_glueShapeLevel`,
  `SymplecticGeometry.glueShapeLevel_eq_neg_one_iff_of_mem_exterior` and
  `SymplecticGeometry.glueShapeLevel_eq_glueShapeLevel_zero_snd`.
* `SymplecticGeometry.exists_modelHandle_collar`: Corollary 4.3 of the book, with `Σ''` for the
  book's `Σ`. It adds to `exists_modelHandle_collar_level` the shape `χ`, the top leaf `χ 1` of
  `SymplecticGeometry.exists_convexShapeFamily_surround` at the same `δ`, the strict
  plurisubharmonicity of `g ∘ Ψ` on compact subsets of `Ω`, from the Levi clause by
  `SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact`, and a
  smooth `f` with `0 < f'` and `f (Ψ p) = √t` where `s ≤ 1` and `t ≤ ρ 1 0 ²`. The open set is
  that of `exists_modelHandle_collar_level` less the closed set `{s ≤ 1, t ≤ e}` for a height
  `e` between the height `t'` of that theorem and `ρ 1 0 ²`, which `Ωext` does not meet; there
  `Ψ` is `H (0, t)`, and `f` comes from `ContDiffOn.exists_contDiff_deriv_pos_comp_eq` applied
  to `t ↦ H (0, t)` and `√`. It leaves out the bound on `G`, and the bound on `Ω` below `γ ²`,
  the leaf `u₃` and the clauses on `Ω₀`, which concern the open set of
  `exists_modelHandle_collar_level`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Real Set Filter Topology TauCeti
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- A point of the closed collar `t ≤ t₀`, `ρ v √s ² ≤ t` or `θ ≤ t`, `s ≤ g t + v` around the
leaf `v` is on or above the leaf `v` up to `t₀`. -/
private theorem cylinderLeaf_sq_le_of_mem_collar {γ δ u₂ ε t₀ θ v : ℝ} {ρ T : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hv : v ∈ Icc (-64 * δ ^ 2) u₂) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) (hθ : γ ^ 2 < θ) {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1)
    (hq : q.2 ≤ t₀ ∧ ρ v √q.1 ^ 2 ≤ q.2 ∨ θ ≤ q.2 ∧ q.1 ≤ g q.2 + v) (ht : q.2 ≤ t₀) :
    ρ v √q.1 ^ 2 ≤ q.2 := by
  rcases hq with ⟨-, h⟩ | ⟨hθq, h⟩
  · exact h
  · rw [hg₆₄ (mem_Iic.2 ht)] at h
    exact (cylinderLeaf_sq_le_iff hδ hδγ hv hε hpos hρu hρT hTu hstd₀ hstd hq₁
      (by linarith)).2 h

/-- The closed outside of `Σ''` lies in the collar `t < t₀`, `ρ v √s ² < t` or `θ < t`,
`s < g t + v` around a leaf `v > 1`. -/
private theorem mem_collar_of_mem_modelHandleShapeExterior {γ δ u₂ ε t₀ θ v : ℝ}
    {ρ T : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hv : v ∈ Icc (-64 * δ ^ 2) u₂)
    (hv₁ : 1 < v) (hε : 0 ≤ ε)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀)) (hθ : γ ^ 2 < θ) (hθt₀ : θ < t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1)
    (hq : q ∈ modelHandleShapeExterior (ρ 1) t₀ g) :
    q.2 < t₀ ∧ ρ v √q.1 ^ 2 < q.2 ∨ θ < q.2 ∧ q.1 < g q.2 + v := by
  have hδ₀ : -64 * δ ^ 2 < 0 := by nlinarith
  have h1 : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, by linarith [hv.2]⟩
  have hin : q.2 ≤ t₀ → ρ 1 √q.1 ^ 2 ≤ q.2 :=
    cylinderLeaf_one_sq_le_of_mem_exterior hδ hδγ h1.2 hε hpos hρu hρT hTu hstd₀ hstd hg₆₄
      (by linarith) hq₁ hq₂ hρq hq
  rcases le_or_gt q.2 θ with hθq | hθq
  · -- Below `θ`, the point is on or above the leaf `1`, so strictly above the leaf `v`.
    have := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT hTu hq₁ h1 hv hv₁
    exact Or.inl ⟨by linarith, by simp only at this; linarith [hin (by linarith)]⟩
  · -- Above `θ`, it is inside the graph `s = g t + 1`.
    refine Or.inr ⟨hθq, ?_⟩
    rcases le_or_gt q.2 t₀ with ht | ht
    · have := (cylinderLeaf_sq_le_iff hδ hδγ h1 hε hpos hρu hρT hTu hstd₀ hstd hq₁
        (by linarith)).1 (hin ht)
      rw [hg₆₄ (mem_Iic.2 ht)]
      linarith
    · rcases mem_modelHandleShapeExterior.1 hq with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith

/-- On the collar `t < t₀`, `ρ v √s ² < t` or `θ < t`, `s < g t + v` around a leaf `v ≥ 1`,
the glued level is at least `-v`, and it is below `-1` exactly off the closed outside of
`Σ''`. -/
private theorem neg_le_glueShapeLevel_and_lt_neg_one_iff_of_mem_collar
    {γ δ u₂ ε t₀ θ u' u'' v : ℝ} {ρ T : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {g χ : ℝ → ℝ} (hδ : 0 < δ)
    (hδγ : δ < γ) (hvu₂ : v ≤ u₂) (hv₁ : 1 ≤ v)
    (hpos : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, deriv (fun u' ↦ T u' 0) u < 0)
    (hstd₀ : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + ε), ∀ R, 0 ≤ R →
      ρ u R = √(R ^ 2 - u) / 8)
    (hstd : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R →
      (γ ≤ ρ u R ∨ 64 * γ ^ 2 + u ≤ R ^ 2) → ρ u R = √(R ^ 2 - u) / 8)
    (hH₀ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hg₆₄ : EqOn g (fun t ↦ 64 * t) (Iic t₀))
    (hχ₀ : EqOn χ 0 (Iic (-u'))) (hχ₁ : EqOn χ 1 (Ici (-u'')))
    (hu'' : -64 * δ ^ 2 < u'') (hu''u' : u'' < u') (hu'ε : u' < -64 * δ ^ 2 + ε)
    (hu'₁ : u' < 1) (hθ : γ ^ 2 < θ) (hθt₀ : θ < t₀)
    {q : ℝ × ℝ} (hq₁ : 0 ≤ q.1) (hq₂ : 0 ≤ q.2) (hρq : 0 ≤ ρ 1 √q.1)
    (hq : q.2 < t₀ ∧ ρ v √q.1 ^ 2 < q.2 ∨ θ < q.2 ∧ q.1 < g q.2 + v) :
    -v ≤ glueShapeLevel H g χ θ q ∧
      (glueShapeLevel H g χ θ q < -1 ↔ q ∉ modelHandleShapeExterior (ρ 1) t₀ g) := by
  have hε : 0 ≤ ε := by linarith
  rcases le_or_gt q.2 t₀ with ht | ht
  · -- Up to `t₀`, the point is on or above the leaf `v`, and the closed outside of `Σ''` is
    -- that of the leaf `1`.
    have hv : v ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hvu₂⟩
    obtain ⟨hN₁, hN₂, -⟩ := neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff hδ hδγ hvu₂ hpos
      hρu hρT hTu hstd₀ hstd hH₀ hg₆₄ hχ₀ hχ₁ hu'' hu''u' hu'ε hu'₁ hv₁ hθ hq₁ hq₂ ht
      (cylinderLeaf_sq_le_of_mem_collar hδ hδγ hv hε hpos hρu hρT hTu hstd₀ hstd hg₆₄ hθ hq₁
        (hq.imp (fun h ↦ ⟨h.1.le, h.2.le⟩) fun h ↦ ⟨h.1.le, h.2.le⟩) ht)
    rw [hN₂, mem_modelHandleShapeExterior_iff_cylinderLeaf_one_sq_le hδ hδγ (hv₁.trans hvu₂) hε
      hpos hρu hρT hTu hstd₀ hstd hg₆₄ (by linarith) hq₁ hq₂ hρq ht, not_le]
    exact ⟨hN₁, Iff.rfl⟩
  · -- Above `t₀`, the glued level is `g t - s`.
    have hs : q.1 < g q.2 + v := by
      rcases hq with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h
    rw [glueShapeLevel_of_le H g χ (by linarith), mem_modelHandleShapeExterior]
    refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · rintro (⟨h', -⟩ | ⟨-, h'⟩) <;> linarith
    · push Not at h
      linarith [h.2 ht.le]

/-- The set of the `(s, t)` with `t < t₀` and `r √s ² < t`, or with `θ < t` and `s < G t + u`,
is open, and its closure lies in the set given by the same inequalities, made weak. -/
private theorem isOpen_collarSet_and_mem_closure {r G : ℝ → ℝ} (hr : ContinuousOn r (Ici 0))
    (hG : Continuous G) (t₀ θ u : ℝ) :
    IsOpen ({q : ℝ × ℝ | q.2 < t₀ ∧ r √q.1 ^ 2 < q.2} ∪ {q | θ < q.2 ∧ q.1 < G q.2 + u}) ∧
      ∀ q ∈ closure ({q : ℝ × ℝ | q.2 < t₀ ∧ r √q.1 ^ 2 < q.2} ∪
        {q | θ < q.2 ∧ q.1 < G q.2 + u}),
        q.2 ≤ t₀ ∧ r √q.1 ^ 2 ≤ q.2 ∨ θ ≤ q.2 ∧ q.1 ≤ G q.2 + u := by
  have hc : Continuous fun q : ℝ × ℝ ↦ r √q.1 ^ 2 :=
    ((hr.comp_continuous Real.continuous_sqrt fun x ↦ Real.sqrt_nonneg x).comp
      continuous_fst).pow 2
  have hG' : Continuous fun q : ℝ × ℝ ↦ G q.2 + u := (hG.comp continuous_snd).add continuous_const
  refine ⟨((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt hc continuous_snd)).union
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_fst hG')),
    fun q hq ↦ closure_minimal
      (s := {q : ℝ × ℝ | q.2 < t₀ ∧ r √q.1 ^ 2 < q.2} ∪ {q | θ < q.2 ∧ q.1 < G q.2 + u})
      (t := {q : ℝ × ℝ | q.2 ≤ t₀ ∧ r √q.1 ^ 2 ≤ q.2} ∪ {q | θ ≤ q.2 ∧ q.1 ≤ G q.2 + u})
      (union_subset_union (fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩) (fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩))
      (((isClosed_le continuous_snd continuous_const).inter (isClosed_le hc continuous_snd)).union
        ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_fst hG')))
      hq⟩

/-- **The level function of the model handle on an open set around `Ωext`**, the function of
Cieliebak–Eliashberg, Theorem 4.2 (i)–(iii), and the function part of their Corollary 4.3. For
`1 < a`, `0 < γ`, `0 < σ` and every small `δ > 0`, there are `γ' > δ` and a height `t₁` with
`γ' ² < t₁ < γ ²`, leaves `ρ` with all the properties that
`SymplecticGeometry.exists_shapeFoliation_cylinder` gives for `γ'` at `δ`, among them
`0 < ρ 1 0 < δ`, a radius `δ₁ > ρ 1 0` with `δ₁ ² < t₁`, a smooth `G` equal to `64 t` up to
`t₁` and to `a t` from `γ ²` on, with `min 64 a * t ≤ G t ≤ max 64 a * t` for `t ≥ 0`, a
function `H` of the shape coordinates `(s, t)` and an open
set `Ω` containing `Ωext = modelHandleExterior k m (ρ 1) t₁ G` with the following properties.
Here `Ωext` is the set of the `p` with `t ≤ t₁` and `ρ 1 √s ≤ √t`, or with `t₁ ≤ t` and
`s ≤ G t + 1`, and `Σ''` is the set of the `p` with `t ≤ t₁` and `ρ 1 √s = √t`, or with
`t₁ ≤ t` and `s = G t + 1`. At each `p ∈ Ω`, the function `H ∘ shape` is continuous at `p`;
`H` is smooth at `shape p` with `∂H/∂t > 0` and `∂H/∂s ≤ 0` there; the Levi form of `H ∘ shape`
at `p` is positive on the complex tangencies of its level; `H ∘ shape` agrees with `a t - s` if
`γ ² ≤ t`; its value is greater than `-1 - σ`; it is `-1` exactly when `p ∈ Σ''`, the set of
the `p` whose shape coordinates lie in `modelHandleShapeHypersurface (ρ 1) t₁ G`; it is less
than `-1` exactly when `p ∉ Ωext`; and if `s ≤ 1` and `t ≤ δ₁ ²`, its value is that of `H` at
the point `(0, t)` of the axis. Moreover there is a height `t' < ρ 1 0 ²` such that at each
point `(0, t)` of the axis with `t' < t`, `H` is smooth with `∂H/∂t > 0`. Every `p ∈ Ω` with
`t ≤ γ ²` has `s < max 64 a * γ ² + 1 + σ`. Last, there is a leaf `u₃ ∈ (1, min u₂ (1 + σ))`
and a set `Ω₀` of the `(s, t)`-plane with `Ω = shape ⁻¹' Ω₀`, such that `H` is continuous at
each point of the closure of `Ω₀` in the closed quadrant `0 ≤ s`, `0 ≤ t`, and equal to `-u₃`
at each such point of the frontier of `Ω₀`; every `p ∈ Ω` has `ρ u₃ 0 ² < t`; and every `p`
with `γ ² ≤ t` and `s < a t + u₃` lies in `Ω`. -/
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
        (∀ t, 0 ≤ t → min 64 a * t ≤ G t ∧ G t ≤ max 64 a * t) ∧
      ∃ H : ℝ × ℝ → ℝ, ∃ Ω : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        IsOpen Ω ∧ modelHandleExterior k m (ρ 1) t₁ G ⊆ Ω ∧
        (∀ p ∈ Ω,
          ContinuousAt (H ∘ shape) p ∧
          ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
          fderiv ℝ H (shape p) (1, 0) ≤ 0 ∧ IsLeviPosLevelAt (H ∘ shape) p ∧
          (γ ^ 2 ≤ (shape p).2 → H (shape p) = modelHandle k m 1 a p) ∧
          -1 - σ < H (shape p) ∧
          (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
          (H (shape p) < -1 ↔ p ∉ modelHandleExterior k m (ρ 1) t₁ G) ∧
          ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2))) ∧
        (∃ t' < ρ 1 0 ^ 2, ∀ t, t' < t →
          ContDiffAt ℝ ∞ H (0, t) ∧ 0 < fderiv ℝ H (0, t) (0, 1)) ∧
        (∀ p ∈ Ω, (shape p).2 ≤ γ ^ 2 → (shape p).1 < max 64 a * γ ^ 2 + 1 + σ) ∧
        ∃ u₃ ∈ Ioo 1 (min u₂ (1 + σ)), ∃ Ω₀ : Set (ℝ × ℝ), Ω = shape ⁻¹' Ω₀ ∧
          (∀ q ∈ closure Ω₀, 0 ≤ q.1 → 0 ≤ q.2 →
            ContinuousAt H q ∧ (q ∈ frontier Ω₀ → H q = -u₃)) ∧
          (∀ p ∈ Ω, ρ u₃ 0 ^ 2 < (shape p).2) ∧
          ∀ p, γ ^ 2 ≤ (shape p).2 → (shape p).1 < a * (shape p).2 + u₃ → p ∈ Ω := by
  -- First the height `t₀ < γ ²` and the function `G`, then `γ'` and `θ` below `t₀`.
  obtain ⟨t₀, ⟨G, hG, hG₆₄, hGa, hG', hGb⟩, ht₀, ht₀γ⟩ :=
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
  -- The leaves `v ∈ [1, u₂]` are nonnegative on `[0, ∞)`.
  have hρ₀ : ∀ v, 1 ≤ v → v ≤ u₂ → ∀ R, 0 ≤ R → 0 ≤ ρ v R := fun v hv hvu₂ R hR ↦
    (cylinderLeaf_pos_of_nonneg hpos hconst (by linarith) ⟨by linarith, hvu₂⟩ hR).le
  -- The outer leaf `u₃ ∈ (1, min u₂ (1 + σ))` of the open set.
  set u₃ := min ((1 + u₂) / 2) (1 + σ / 2)
  have hu₃₁ : 1 < u₃ := lt_min (by linarith) (by linarith)
  have hu₃₂ : u₃ < u₂ := (min_le_left _ _).trans_lt (by linarith)
  have hu₃σ : u₃ < 1 + σ := (min_le_right _ _).trans_lt (by linarith)
  have h3 : u₃ ∈ Icc (-64 * δ ^ 2) u₂ := ⟨by linarith, hu₃₂.le⟩
  -- The leaf `u₃` is continuous up to the axis, so the open set is open.
  have hρ3 : ContinuousOn (ρ u₃) (Ici 0) :=
    continuousOn_cylinderLeaf hσ₀ hρs.continuousOn hTs.continuousOn hρT h3
      (hρ₀ u₃ hu₃₁.le hu₃₂.le)
  obtain ⟨hΩ₀, hcl⟩ := isOpen_collarSet_and_mem_closure hρ3 hG.continuous t₀ θ u₃
  set Ω₀ : Set (ℝ × ℝ) :=
    {q | q.2 < t₀ ∧ ρ u₃ √q.1 ^ 2 < q.2} ∪ {q | θ < q.2 ∧ q.1 < G q.2 + u₃}
  have hA0 := strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT₀ hTu le_rfl h1 h3 hu₃₁
  simp only [Real.sqrt_zero] at hA0
  have hρδ : ρ 1 0 ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hρ1 hρ1pos.le two_ne_zero
  -- The leaf `u₃` does not decrease in `R`.
  have hmono : MonotoneOn (ρ u₃) (Ici 0) := by
    have hd : DifferentiableOn ℝ (ρ u₃) (Ioi 0) :=
      (hρs.uncurry_left u₃ h3).differentiableOn (by simp)
    exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hρ3 (by rwa [interior_Ici])
      fun R hR ↦ (hρc u₃ h3 R (by rwa [interior_Ici] at hR)).2.2
  refine ⟨γ', t₀, hγ', hδγ, by linarith, ht₀γ, u₂, hu₂, hu₂γ, ε, hε, σ₀, hσ₀, ρ, T, hρs, hρc,
    hTs, hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ1pos, hρ1, δ₁, hδ₁, by linarith, G, hG,
    hG₆₄, hGa, fun t ht ↦ by rw [min_comm, max_comm]; exact hGb t ht,
    glueShapeLevel φ G χ θ, shape ⁻¹' Ω₀, hΩ₀.preimage continuous_shape,
    fun p hp ↦ ?_, fun p hp ↦ ?_, ⟨ρ u₃ 0 ^ 2, hA0, fun t ht ↦ ?_⟩, fun p hp ht ↦ ?_, u₃,
    ⟨hu₃₁, lt_min hu₃₂ hu₃σ⟩, Ω₀, rfl, fun q hq hq₁ hq₂ ↦ ?_, fun p hp ↦ ?_, fun p ht hs ↦ ?_⟩
  · -- `Ωext ⊆ Ω`.
    exact mem_collar_of_mem_modelHandleShapeExterior hδ hδγ h3 hu₃₁ hε.le hpos hρu hρT₀ hTu
      hstd₀ hstd hG₆₄ (by linarith) hθt₀ (shape_fst_nonneg p) (shape_snd_nonneg p)
      (hρ₀ 1 le_rfl hu₂.le _ (Real.sqrt_nonneg _)) (mem_modelHandleExterior.1 hp)
  · -- The clauses at a point of `Ω`.
    replace hp : shape p ∈ Ω₀ := mem_preimage.1 hp
    have hq₁ := shape_fst_nonneg p
    have hq₂ := shape_snd_nonneg p
    have hρq : 0 ≤ ρ 1 √(shape p).1 := hρ₀ 1 le_rfl hu₂.le _ (Real.sqrt_nonneg _)
    -- Up to `t₀`, the point is on or above the leaf `u₃`.
    have hle : (shape p).2 ≤ t₀ → ρ u₃ √(shape p).1 ^ 2 ≤ (shape p).2 :=
      cylinderLeaf_sq_le_of_mem_collar hδ hδγ h3 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hG₆₄
        (by linarith) hq₁ (hp.imp (fun h ↦ ⟨h.1.le, h.2.le⟩) fun h ↦ ⟨h.1.le, h.2.le⟩)
    have hq : ρ u₃ √(shape p).1 ^ 2 ≤ (shape p).2 ∨ θ < (shape p).2 :=
      hp.imp (fun h ↦ h.2.le) fun h ↦ h.1
    obtain ⟨hc, hd₁, hd₂, hl⟩ := contDiffAt_glueShapeLevel hδ hδγ hu₃₂ hpos hρu hρT₀ hTu hstd₀
      hstd hφ₀ hφ hG hG₆₄ hG' hχs hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ
      hθt₀ hq₁ hq₂ hq
    -- The glued level is at least `-u₃ > -1 - σ`, and below `-1` exactly off `Ωext`.
    have hlow := neg_le_glueShapeLevel_and_lt_neg_one_iff_of_mem_collar hδ hδγ hu₃₂.le hu₃₁.le
      hpos hρu hρT₀ hTu hstd₀ hstd hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u' (by linarith)
      (by linarith) hθ hθt₀ hq₁ hq₂ hρq hp
    rw [← mem_modelHandleExterior] at hlow
    refine ⟨hc.continuousAt.comp continuous_shape.continuousAt, hc, hd₁, hd₂,
      isLeviPosShapeLevelAt_iff.1 hl p rfl, fun ht ↦ ?_, by linarith [hlow.1], ?_, hlow.2,
      fun hs ht ↦ ?_⟩
    · -- From `γ ²` on, the glued level is `G t - s = a t - s`.
      rw [glueShapeLevel_of_le φ G χ (by linarith), hGa (mem_Ici.2 ht), modelHandle_def]
      ring
    · -- On `Ωext` this is the level `-1` there; off `Ωext` both sides fail.
      by_cases hpe : p ∈ modelHandleExterior k m (ρ 1) t₀ G
      · exact glueShapeLevel_eq_neg_one_iff_of_mem_exterior hδ hδγ hu₂.le hpos hρu hρT₀ hTu
          hstd₀ hstd hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ hθt₀
          hq₁ hq₂ hρq (mem_modelHandleExterior.1 hpe)
      · exact iff_of_false (hlow.2.2 hpe).ne fun h ↦ hpe (mem_modelHandleExterior.2
          (modelHandleShapeHypersurface_subset_modelHandleShapeExterior h))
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
  · -- Below `γ ²`, `Ω` lies below the line `s = max 64 a * γ ² + u₃`.
    have hq₁ := shape_fst_nonneg p
    have hq₂ := shape_snd_nonneg p
    have hm₀ : (64 : ℝ) ≤ max 64 a := le_max_left _ _
    have hm : max 64 a * (shape p).2 ≤ max 64 a * γ ^ 2 :=
      mul_le_mul_of_nonneg_left ht (by linarith)
    have h64 : 64 * (shape p).2 ≤ max 64 a * (shape p).2 := mul_le_mul_of_nonneg_right hm₀ hq₂
    have h64γ : 64 * γ ^ 2 ≤ max 64 a * γ ^ 2 := mul_le_mul_of_nonneg_right hm₀ (sq_nonneg γ)
    rcases mem_preimage.1 hp with ⟨-, h⟩ | ⟨-, h⟩
    · rcases cylinderLeaf_sq_eq_or_lt hδ hδγ h3 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hq₁ with
        ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [h'] at h
        linarith
      · linarith
    · have := (hGb _ hq₂).2
      rw [max_comm] at this
      linarith
  · -- On the closure of `Ω₀`, the glued level is smooth; on its frontier, which is the leaf
    -- `u₃` below `t₀` and the graph `s = G t + u₃` from `t₀` on, it is `-u₃`.
    have hle : q.2 ≤ t₀ → ρ u₃ √q.1 ^ 2 ≤ q.2 :=
      cylinderLeaf_sq_le_of_mem_collar hδ hδγ h3 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hG₆₄
        (by linarith) hq₁ (hcl q hq)
    have hq : ρ u₃ √q.1 ^ 2 ≤ q.2 ∨ θ < q.2 := by
      rcases le_or_gt q.2 θ with h | h
      · exact Or.inl (hle (by linarith))
      · exact Or.inr h
    obtain ⟨hcq, -⟩ := contDiffAt_glueShapeLevel hδ hδγ hu₃₂ hpos hρu hρT₀ hTu hstd₀ hstd hφ₀ hφ
      hG hG₆₄ hG' hχs hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) hθ hθt₀ hq₁ hq₂ hq
    refine ⟨hcq.continuousAt, fun hfr ↦ ?_⟩
    rw [hΩ₀.frontier_eq] at hfr
    obtain ⟨hq', hnot⟩ := hfr
    simp only [Ω₀, mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
    obtain ⟨hnA, hnB⟩ := hnot
    rcases lt_or_ge q.2 t₀ with ht | ht
    · -- Below `t₀`, the point is on the leaf `u₃`.
      exact (neg_le_glueShapeLevel_and_lt_neg_iff_and_eq_neg_iff hδ hδγ hu₃₂.le hpos hρu hρT₀
        hTu hstd₀ hstd hφ₀ hG₆₄ hχ₀ hχ₁ (by linarith) hu''u' (by linarith) (by linarith) le_rfl
        hθ hq₁ hq₂ ht.le (hle ht.le)).2.2.2 (le_antisymm (hle ht.le) (hnA ht))
    · -- From `t₀` on, it is on the graph `s = G t + u₃`.
      have hs : q.1 ≤ G q.2 + u₃ := by
        rcases hcl q hq' with ⟨ht', h⟩ | ⟨-, h⟩
        · rw [hG₆₄ (mem_Iic.2 ht')]
          exact (cylinderLeaf_sq_le_iff hδ hδγ h3 hε.le hpos hρu hρT₀ hTu hstd₀ hstd hq₁
            (by linarith)).1 h
        · exact h
      rw [glueShapeLevel_of_le φ G χ (by linarith)]
      linarith [hnB (by linarith)]
  · -- `Ω` lies above the height `ρ u₃ 0 ²`: below `θ` it is above the leaf `u₃`, which does
    -- not decrease in `R`, and `ρ u₃ 0 ² < ρ 1 0 ² < θ`.
    rcases mem_preimage.1 hp with ⟨-, h⟩ | ⟨hθp, -⟩
    · exact (pow_le_pow_left₀ (hρ₀ u₃ hu₃₁.le hu₃₂.le 0 le_rfl)
        (hmono (mem_Ici.2 le_rfl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) 2).trans_lt h
    · linarith
  · -- From `γ ²` on, `G t = a t`, so `p` lies in the part of `Ω` above `θ`.
    refine mem_preimage.2 (mem_union_right _ ⟨by linarith, ?_⟩)
    rwa [hGa (mem_Ici.2 ht)]

/-- **The collar of the model handle** (Cieliebak–Eliashberg, Corollary 4.3, for the standard
complex structure, with the hypersurface `Σ''` in place of the book's `Σ`). For `1 < a`, `0 < γ`,
`0 < σ` and every small `δ > 0`: `δ < γ`; there is a surrounding shape `χ` of the cylinder of
radius `δ` that is standard of slope `64` from `γ` on (`SymplecticGeometry.IsSurroundShape`),
equal to `√(1 + 64 r²)` on `[γ, ∞)`; there are data `γ'`, `t₁`,
`u₂`, `ε`, `σ₀`, `ρ`, `T`, `δ₁`, `G` with the properties that
`SymplecticGeometry.exists_modelHandle_collar_level` gives them, except the bound on `G`, a
function `H` of the shape
coordinates `(s, t)`, and an open set `Ω` containing the closed outside
`Ωext = modelHandleExterior k m (ρ 1) t₁ G` of `Σ''`, such that:
* at each `p ∈ Ω`, the clauses of `SymplecticGeometry.exists_modelHandle_collar_level` hold:
  `H ∘ shape` is continuous at `p`, `H` is smooth at `shape p` with `∂H/∂t > 0` and
  `∂H/∂s ≤ 0`, the Levi form of `H ∘ shape` is positive on the complex tangencies of its level,
  `H ∘ shape = a t - s` if `γ ² ≤ t`, its value is greater than `-1 - σ`, equal to `-1` exactly
  on `Σ''`, less than `-1` exactly off `Ωext`, and equal to `H (0, t)` if `s ≤ 1` and
  `t ≤ δ₁ ²`;
* for every compact `K ⊆ Ω` there is `C ≥ 0` such that `g ∘ H ∘ shape` is strictly
  plurisubharmonic on `K` for every `g` that is `C²` on the values of `H ∘ shape` on `K`, with
  `0 < g'` and `C g' ≤ g''`;
* there is a smooth `f : ℝ → ℝ` with `0 < f'` everywhere such that `f (H (shape p)) = √t` at
  each `p ∈ Ω` with `t ≤ ρ 1 0 ²` and `s ≤ 1`: there `√t` is a smooth increasing function of
  the level. -/
theorem exists_modelHandle_collar {a γ σ : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hσ : 0 < σ) :
    ∀ᶠ δ in 𝓝[>] 0, δ < γ ∧
      (∃ χ : ℝ → ℝ, IsSurroundShape χ δ γ 64) ∧
      ∃ γ' t₁ : ℝ, 0 < γ' ∧ δ < γ' ∧ γ' ^ 2 < t₁ ∧ t₁ < γ ^ 2 ∧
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
          (H (shape p) = -1 ↔ shape p ∈ modelHandleShapeHypersurface (ρ 1) t₁ G) ∧
          (H (shape p) < -1 ↔ p ∉ modelHandleExterior k m (ρ 1) t₁ G) ∧
          ((shape p).1 ≤ 1 → (shape p).2 ≤ δ₁ ^ 2 → H (shape p) = H (0, (shape p).2))) ∧
        (∀ K : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)), IsCompact K → K ⊆ Ω →
          ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ,
            (∀ t ∈ (H ∘ shape) '' K, ContDiffAt ℝ 2 g t) →
            (∀ t ∈ (H ∘ shape) '' K, 0 < deriv g t) →
            (∀ t ∈ (H ∘ shape) '' K, C * deriv g t ≤ iteratedDeriv 2 g t) →
            ∀ p ∈ K, IsStrictlyPlurisubharmonicAt (g ∘ H ∘ shape) p) ∧
        ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
          ∀ p ∈ Ω, (shape p).2 ≤ ρ 1 0 ^ 2 → (shape p).1 ≤ 1 →
            f (H (shape p)) = √(shape p).2 := by
  filter_upwards [exists_modelHandle_collar_level (k := k) (m := m) ha hγ hσ,
    exists_convexShapeFamily_surround hγ 0, Ioo_mem_nhdsGT hγ] with δ hlev hfam hδγ
  obtain ⟨γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ₀, hσ₀, ρ, T, hρs, hρc, hTs,
    hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG, hG₆₄, hGa, -, H,
    Ω, hΩ, hΩext, hH, ⟨t', ht', hax⟩, -⟩ := hlev
  obtain ⟨χ, -, hχs, hχc, -, hχconv, -, hχstd, -, -, hχt, -, -, hχ1, hχ1'⟩ := hfam
  have h1 : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith [hδγ.1], le_rfl⟩
  -- Below the height `e`, between `t'` and `ρ 1 0 ²`, the points with `s ≤ 1` are taken out of
  -- `Ω`; none of them lies in `Ωext`.
  set c := ρ 1 0 ^ 2
  have hc : 0 < c := pow_pos hρ10 2
  have hcδ₁ : c < δ₁ ^ 2 := pow_lt_pow_left₀ hδ₁ hρ10.le two_ne_zero
  set t₂ := max t' (c / 2)
  have ht₂c : t₂ < c := max_lt ht' (by linarith)
  have ht₂ : 0 < t₂ := (half_pos hc).trans_le (le_max_right _ _)
  obtain ⟨e, ht₂e, hec⟩ := exists_between ht₂c
  set B : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :=
    {p | (shape p).1 ≤ 1 ∧ (shape p).2 ≤ e}
  have hB : IsClosed B :=
    (isClosed_le (continuous_fst.comp continuous_shape) continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_shape) continuous_const)
  have hBext : ∀ p ∈ modelHandleExterior k m (ρ 1) t₁ G, p ∉ B := by
    rintro p hp ⟨hs, ht⟩
    exact notMem_modelHandleShapeExterior_of_snd_lt hρ10.le (hconst 1 ⟨hu₁.le, hu₂.le⟩)
      (hcδ₁.trans hδ₁t₁).le hs (shape_snd_nonneg p) (ht.trans_lt hec)
      (mem_modelHandleExterior.1 hp)
  -- The level on the axis, `t ↦ H (0, t)`, is smooth with positive derivative above `t'`.
  have hax' : ∀ t ∈ Ioo t₂ (c + 1), ContDiffAt ℝ ∞ (fun t ↦ H (0, t)) t ∧
      0 < deriv (fun t ↦ H (0, t)) t := fun t ht ↦ by
    obtain ⟨hHc, hHd⟩ := hax t ((le_max_left _ _).trans_lt ht.1)
    have hd : HasDerivAt (fun t ↦ H (0, t)) (fderiv ℝ H (0, t) (0, 1)) t :=
      (hHc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    exact ⟨hHc.comp t (contDiff_const.prodMk contDiff_id).contDiffAt, hd.deriv ▸ hHd⟩
  obtain ⟨f, hf, hf', hfH⟩ := ContDiffOn.exists_contDiff_deriv_pos_comp_eq
    (fun t ht ↦ (hax' t ht).1.contDiffWithinAt) (fun t ht ↦ (hax' t ht).2)
    (fun t ht ↦ (Real.contDiffAt_sqrt (ht₂.trans ht.1).ne').contDiffWithinAt)
    (fun t ht ↦ by
      rw [(Real.hasDerivAt_sqrt (ht₂.trans ht.1).ne').deriv]
      exact one_div_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (ht₂.trans ht.1))))
    ht₂e (lt_add_one c)
  refine ⟨hδγ.2, ⟨χ 1, hχs 1 h1, hχc 1 h1, hχconv 1 h1,
    fun r hr ↦ by rw [hχstd 1 h1 r hr]; norm_num [add_comm],
    hχt 1 h1, hχ1, hχ1'⟩, γ', t₁, hγ', hδγ', hγ't₁, ht₁γ, u₂, hu₂, hu₂γ, ε, hε, σ₀, hσ₀, ρ, T,
    hρs, hρc, hTs, hρT, hTc, hstd₀, hstd, ⟨u₁, hu₁, hconst⟩, hρ10, hρ1δ, δ₁, hδ₁, hδ₁t₁, G, hG,
    hG₆₄, hGa, H, Ω \ B, hΩ.sdiff hB, fun p hp ↦ ⟨hΩext hp, hBext p hp⟩,
    fun p hp ↦ hH p hp.1, fun K hK hKΩ ↦ ?_, f, hf, hf', fun p hp ht hs ↦ ?_⟩
  · -- On a compact set, the Levi clause gives a convex reparametrization.
    refine exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact hK ?_ ?_
    all_goals
      intro p hp
      obtain ⟨-, hHs, -, -, hLevi, -⟩ := hH p (hKΩ hp).1
    · exact (hHs.of_le (by simp)).comp p contDiff_shape.contDiffAt
    · exact hLevi
  · -- Near the cylinder, `H ∘ shape` is the level on the axis, a function of `t` alone.
    have he : e < (shape p).2 := not_le.1 fun h ↦ hp.2 ⟨hs, h⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, hax⟩ := hH p hp.1
    rw [hax hs (ht.trans hcδ₁.le)]
    exact hfH _ ⟨he.le, ht⟩

end SymplecticGeometry

end
