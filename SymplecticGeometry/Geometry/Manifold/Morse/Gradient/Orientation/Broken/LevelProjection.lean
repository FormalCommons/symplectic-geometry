/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.LinearAlgebra.Orientation.Basis
import SymplecticGeometry.LinearAlgebra.Orientation.Transvection

/-!
# Projecting a two-block basis onto a level slice

Let the negative gradient of `f` for `g` be Morse–Smale, and `p`, `q` nondegenerate critical
points with `ind p = m₁ + 1 + (m₂ + 1) + ind q`, oriented by `op` and `oq`. At a point `y` of the
level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, let `B` be a basis of the tangent space of
`W^u(p) ∩ W^s(q)` made of two blocks: vectors `a i` (`i < m₁`) followed by a vector `v` with
`df_y v < 0`, such as `-∇f(y)`, and vectors `c' j` (`j < m₂`) followed by a vector `γ`. Write
`π x = x - (df_y x / df_y v) • v` for the projection onto the kernel of `df_y` along `v`. This
file proves that `π γ`, the `π (a i)` and the `π (c' j)`, in this order, form a basis `b` of the
tangent space of the level slice at `y`, and that `B` is positive for
`unstableSetInterStableSetOrientation` exactly when `b` has the orientation `(-1) ^ (m₁ + 1)`
times `unstableSetInterStableSetLevelOrientation`.

This is the computation at one point that turns the positive bases of
`eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken`
(`Orientation/Broken/TwoBlocks.lean`), near a trajectory broken once, into bases of the level
slices; no limit enters.

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `exists_unstableSetInterStableSetOrientation_eq_orientation_iff_neg_one_pow_level`: the projected
  vectors form a basis of the tangent space of the level slice, with the sign `(-1) ^ (m₁ + 1)`.

The proof: projecting every vector of `B` but `v` along `v` is a transvection and keeps the
orientation (`Module.Basis.exists_coe_eq_sub_div_smul_and_orientation_eq`); moving `π γ` to the
front and `v` to the end costs `(-1) ^ (m₁ + 1)`
(`Module.Basis.exists_coe_eq_snoc_cons_append_and_orientation_eq`); and a basis of the level slice
followed by `v` is positive for the orientation of `W^u(p) ∩ W^s(q)` exactly when the basis is
positive for the orientation of the level slice
(`unstableSetInterStableSetOrientation_eq_orientation_iff_level`).

Tau Ceti's `Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons`
(`TauCeti/LinearAlgebra/Orientation/Breaking.lean`) finds the same sign, for the same order of the
vectors, on the kernel of a glued limit of comparison maps; there is no such map here, and the
proof does not use it.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q y : M}

/-- **Projecting a two-block basis onto a level slice.** Let `p`, `q` be nondegenerate critical
points with `ind p = m₁ + 1 + (m₂ + 1) + ind q`, and `y` a point of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`. Let `B` be a basis of the tangent space of `W^u(p) ∩ W^s(q)` at `y`
made of vectors `a i` (`i < m₁`), a vector `v` with `df_y v < 0`, vectors `c' j` (`j < m₂`) and a
vector `γ`, in this order. Then the projections `x - (df_y x / df_y v) • v` of `γ`, of the `a i`
and of the `c' j`, in this order, form a basis `b` of the tangent space of the level slice at `y`,
and `B` is positive for the orientation of `W^u(p) ∩ W^s(q)` exactly when `b` has orientation
`(-1) ^ (m₁ + 1)` times that of the level slice. -/
theorem exists_unstableSetInterStableSetOrientation_eq_orientation_iff_neg_one_pow_level
    (h : IsMorseSmaleGradient g f)
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {m₁ m₂ : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + (m₂ + 1) + manifoldMorseIndex 𝓘(ℝ, E) f q)
    {c : ℝ}
    (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (B : Module.Basis (Fin (m₁ + 1 + (m₂ + 1))) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)))
    {a : Fin m₁ → Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)}
    {v γ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)}
    {c' : Fin m₂ → Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)}
    (hB : ⇑B = Fin.append (Fin.snoc a v) (Fin.snoc c' γ))
    (hv : mvfderiv 𝓘(ℝ, E) f y v.val < 0) :
    ∃ b : Module.Basis (Fin (m₁ + m₂ + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) y)),
      (∀ i, Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf)
          (b i) = (Fin.cons γ (Fin.append a c') : Fin (m₁ + m₂ + 1) → _) i -
            (mvfderiv 𝓘(ℝ, E) f y ((Fin.cons γ (Fin.append a c') : Fin (m₁ + m₂ + 1) → _) i).val /
              mvfderiv 𝓘(ℝ, E) f y v.val) • v) ∧
      (h.unstableSetInterStableSetOrientation hf hp hq op oq hk hy.1 = B.orientation ↔
        b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) •
          h.unstableSetInterStableSetLevelOrientation hf hp hq op oq
            (hk.trans (by omega)) hy) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)),
      ∀ x, φ x = mvfderiv 𝓘(ℝ, E) f y x.val :=
    ⟨(mvfderiv 𝓘(ℝ, E) f y : E →L[ℝ] ℝ).toLinearMap ∘ₗ Submodule.subtype _, fun _ ↦ rfl⟩
  simp only [← hφ] at hv ⊢
  have hφv : φ v ≠ 0 := hv.ne
  have hvi : B (Fin.castAdd (m₂ + 1) (Fin.last m₁)) = v := by simp [hB]
  -- Project every vector of `B` but `v` along `v`.
  obtain ⟨B₁, hB₁v, hB₁, hB₁o⟩ := B.exists_coe_eq_sub_div_smul_and_orientation_eq φ
    (i := Fin.castAdd (m₂ + 1) (Fin.last m₁)) (hvi ▸ hφv)
  rw [hvi] at hB₁v hB₁
  have hB₁' : ⇑B₁ = Fin.append (Fin.snoc (fun i ↦ a i - (φ (a i) / φ v) • v) v)
      (Fin.snoc (fun j ↦ c' j - (φ (c' j) / φ v) • v) (γ - (φ γ / φ v) • v)) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.lastCases with
      | last => simpa using hB₁v
      | cast t =>
        rw [hB₁ _ (by simp [Fin.ext_iff]; omega)]
        simp [hB]
    | right j =>
      rw [hB₁ _ (by simp [Fin.ext_iff]; omega)]
      induction j using Fin.lastCases with
      | last => simp only [hB, Fin.append_right, Fin.snoc_last]
      | cast t => simp [hB]
  -- Move the projection of `γ` to the front and `v` to the end.
  obtain ⟨P, hP, hPo⟩ := B₁.exists_coe_eq_snoc_cons_append_and_orientation_eq hB₁'
  have hk' : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + m₂ + 1 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q :=
    hk.trans (by omega)
  set x : Fin (m₁ + m₂ + 1) → _ := Fin.cons γ (Fin.append a c')
  have hPx : ∀ i, P (Fin.castSucc i) = x i - (φ (x i) / φ v) • v := by
    intro i
    rw [hP, Fin.snoc_castSucc]
    induction i using Fin.cases with
    | zero => simp [x]
    | succ s =>
      induction s using Fin.addCases with
      | left t => simp [x]
      | right t => simp [x]
  -- The first `m₁ + m₂ + 1` vectors of `P` are tangent to the level slice.
  have hex := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq
    (ne_of_manifoldMorseIndex_eq_add_one_add hk') hy
  choose l hl using fun i ↦ (hex (P (Fin.castSucc i))).1 (by
    rw [fst_negGradientTrajectoryComparison_comp_inclusion_apply, ← hφ, hPx]
    simp [hφv])
  have hli : LinearIndependent ℝ l :=
    LinearIndependent.of_comp (Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf)) (by
        convert P.linearIndependent.comp _ (Fin.castSucc_injective _)
        exact funext hl)
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin, h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq
      hk' hy])
  have hb : ∀ i, Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf)
      (b i) = P (Fin.castSucc i) := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, hl]
  refine ⟨b, fun i ↦ by rw [hb, hPx], ?_⟩
  have H := h.unstableSetInterStableSetOrientation_eq_orientation_iff_level hf hp hq op oq hk' hy
    b P (fun i ↦ (hb i).symm) (by rw [← hφ, hP, Fin.snoc_last]; exact hv)
  -- Compare the two indexings of the orientation of `W^u(p) ∩ W^s(q)`.
  have hre : ∀ {k k' : ℕ} (e : k = k')
      (hk₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = k + manifoldMorseIndex 𝓘(ℝ, E) f q)
      (hk₀' : manifoldMorseIndex 𝓘(ℝ, E) f p = k' + manifoldMorseIndex 𝓘(ℝ, E) f q),
      h.unstableSetInterStableSetOrientation hf hp hq op oq hk₀' hy.1 =
        Orientation.reindex ℝ _ (finCongr e)
          (h.unstableSetInterStableSetOrientation hf hp hq op oq hk₀ hy.1) := by
    rintro k _ rfl _ _
    simp
  have he : m₁ + 1 + (m₂ + 1) = m₁ + m₂ + 1 + 1 := by omega
  have hB₁r : (B₁.reindex (finCongr he)).orientation = (B.reindex (finCongr he)).orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex, hB₁o]
  rw [hre he hk, hPo, hB₁r] at H
  rcases neg_one_pow_eq_or ℝˣ (m₁ + 1) with hs | hs <;> rw [hs] at H ⊢
  · rw [one_smul] at H ⊢
    rw [eq_comm (a := b.orientation), ← H, Basis.orientation_reindex,
      (Orientation.reindex ℝ _ _).injective.eq_iff]
  · rw [Module.Ray.neg_units_smul, one_smul, ← Basis.orientation_ne_iff_eq_neg] at H
    rw [Module.Ray.neg_units_smul, one_smul, eq_comm (a := b.orientation)]
    rw [show ∀ x y : Orientation ℝ _ (Fin (m₁ + m₂ + 1)), -x = y ↔ x = -y from
        fun x y ↦ ⟨fun h ↦ h ▸ (neg_neg x).symm, fun h ↦ h ▸ neg_neg y⟩,
      ← Basis.orientation_ne_iff_eq_neg, ne_eq, ← H, not_not, Basis.orientation_reindex,
      (Orientation.reindex ℝ _ _).injective.eq_iff]

end IsMorseSmaleGradient

end SymplecticGeometry

end
