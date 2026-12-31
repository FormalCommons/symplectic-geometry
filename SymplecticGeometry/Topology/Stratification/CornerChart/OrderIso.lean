/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Stratification.CornerChart
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Corner charts along an order isomorphism of the poset

Let `τ : Y → S` be corner charted on `U` in dimension `n`
(`SymplecticGeometry.IsCornerChartedOn`) and `e : S ≃o S'` an order isomorphism. Then `e ∘ τ` is
corner charted on `U` in dimension `n` (`SymplecticGeometry.IsCornerChartedOn.orderIso_comp`): `e`
sends the covers of `τ x` bijectively onto those of `e (τ x)` (`apply_covBy_apply_iff`), and a
chart of `τ` at `x`, followed by the reindexing of its orthant coordinates along this bijection,
is a chart of `e ∘ τ` at `x`. With `e.symm` this gives the converse
(`SymplecticGeometry.isCornerChartedOn_orderIso_comp_iff`).

This is what the change of poset of a cell-like stratification of an implicit atlas
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.comap`) needs to keep the corner charts
of its regular loci, as in the local model of [Pardon2016], §7.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §7
-/

public section

open Set NNReal

namespace SymplecticGeometry

variable {Y S S' : Type*} [TopologicalSpace Y] [Preorder S] [Preorder S']

/-- **Change of poset.** If `τ : Y → S` is corner charted on `U` in dimension `n` and
`e : S ≃o S'` is an order isomorphism, then `e ∘ τ` is corner charted on `U` in dimension `n`.
At `x`, the covers of `e (τ x)` are the images under `e` of those of `τ x`, and the chart is the
chart of `τ` with its orthant coordinates reindexed along this bijection. -/
theorem IsCornerChartedOn.orderIso_comp {τ : Y → S} {U : Set Y} {n : ℕ}
    (h : IsCornerChartedOn τ U n) (e : S ≃o S') : IsCornerChartedOn (e ∘ τ) U n := by
  rw [isCornerChartedOn_def] at h ⊢
  intro x hx
  obtain ⟨hfin, N, hN, c, hxc, hcU, hc⟩ := h x hx
  -- The covers of `τ x` and of `e (τ x)` correspond under `e`.
  let φ : {u // τ x ⋖ u} ≃ {u' // (e ∘ τ) x ⋖ u'} :=
    e.toEquiv.subtypeEquiv fun u ↦ (apply_covBy_apply_iff e).symm
  let H : ({u // τ x ⋖ u} → ℝ≥0) × EuclideanSpace ℝ (Fin N) ≃ₜ
      ({u' // (e ∘ τ) x ⋖ u'} → ℝ≥0) × EuclideanSpace ℝ (Fin N) :=
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ≥0) φ).prodCongr (Homeomorph.refl _)
  have hH (p) (g) : (H p).1 (φ g) = p.1 g := Homeomorph.piCongrLeft_apply_apply ..
  refine ⟨Finite.of_equiv _ φ, N, by rw [← Nat.card_congr φ, hN],
    c.trans H.toOpenPartialHomeomorph, ?_, ?_, fun y hy ↦ ?_⟩
  · simpa [OpenPartialHomeomorph.trans_source] using hxc
  · simpa [OpenPartialHomeomorph.trans_source] using hcU
  simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ] at hy
  obtain ⟨hle, hc⟩ := hc y hy
  refine ⟨e.monotone hle, fun u' hu' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  replace hu' : τ x ≤ u := e.le_iff_le.1 hu'
  refine e.le_iff_le.trans ?_
  rw [hc u hu', ← φ.forall_congr_right]
  simp only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
    Function.comp_apply, Function.mem_support, hH]
  refine forall₂_congr fun g _ ↦ ?_
  rw [Equiv.subtypeEquiv_apply]
  exact e.le_iff_le.symm

/-- Being corner charted is unchanged by an order isomorphism `e : S ≃o S'` of the poset: `e ∘ τ`
is corner charted on `U` in dimension `n` exactly when `τ` is. -/
theorem isCornerChartedOn_orderIso_comp_iff {τ : Y → S} {U : Set Y} {n : ℕ} (e : S ≃o S') :
    IsCornerChartedOn (e ∘ τ) U n ↔ IsCornerChartedOn τ U n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.orderIso_comp e⟩
  exact (h.orderIso_comp e.symm).congr fun y _ ↦ by simp

end SymplecticGeometry

end
