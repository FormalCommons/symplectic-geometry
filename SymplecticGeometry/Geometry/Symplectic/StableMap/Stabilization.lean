/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Confluence

/-!
# Stabilization of prestable domains does not depend on the order

Let `C` be a prestable domain of genus `g` (`SymplecticGeometry.IsPrestableDomain g C`) with
finitely many marks, in the stable range `2 < 2g + #marks`. Contracting genus-zero tails carrying
at most one mark and genus-zero bridges carrying no mark, one at a time, reaches a curve that
admits no further contraction step
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_forall_not`). This
file shows that the curve reached does not depend on the order of the contractions: any two curves
reached from `C` that admit no further step are isomorphic in
`unorderedAuxiliaryIsomorphismGroupoid`.

The argument is Newman's: every step removes a component, and two steps out of a curve in the
stable range can be completed to a diamond up to isomorphism
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_reflGen_iso`). The induction on
the number of components carries chains of steps along isomorphisms
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso`), and
stays among prestable domains of genus `g`, hence in the stable range
(`SymplecticGeometry.IsPrestableDomain.of_reflTransGen_contractionStep`).

## Main results

* `SymplecticGeometry.IsPrestableDomain.nonempty_iso_of_reflTransGen_contractionStep`: two curves
  reached from a prestable domain in the stable range by contraction steps, and admitting no
  further step, are isomorphic.

The proof adapts Tau Ceti's
`TauCeti.DualGraph.exists_iso_of_reflTransGen_labelledStabilizationStep`
(`DualGraph/Stabilization.lean`) from labelled dual graphs to curves: the same strong induction,
on the number of components in place of the number of vertices, with arrows of curves in place
of isomorphisms of labelled graphs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"*, Ann. of Math.
  43 (1942), 223–243][Newman1942], for the passage from the diamond property to the uniqueness of
  normal forms, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry.IsPrestableDomain

variable {N R : Type} {g : ℕ}

/-- **Stabilization does not depend on the order of the contractions.** Let `C` be a prestable
domain of genus `g` with finitely many marks, in the stable range `2 < 2g + #marks`. Any two curves
`D₁` and `D₂` reached from `C` by finitely many contraction steps, and admitting no further step,
are isomorphic: there is an arrow `D₁ ⟶ D₂` of `unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem nonempty_iso_of_reflTransGen_contractionStep [Finite N] [Finite R]
    {C D₁ D₂ : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} (h : IsPrestableDomain g C)
    (hr : 2 < 2 * g + Nat.card (N ⊕ R))
    (h₁ : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep C D₁)
    (h₂ : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep C D₂)
    (hD₁ : ∀ D, ¬ AuxiliaryMarkedCurve.ContractionStep D₁ D)
    (hD₂ : ∀ D, ¬ AuxiliaryMarkedCurve.ContractionStep D₂ D) :
    Nonempty (D₁ ⟶ D₂) := by
  induction hk : Nat.card C.ι using Nat.strong_induction_on generalizing C D₁ D₂ with
  | _ k ih =>
  rcases h₁.cases_head with rfl | ⟨C₁, hC₁, hC₁D₁⟩
  · rcases h₂.cases_head with rfl | ⟨C₂, hC₂, -⟩
    · exact ⟨𝟙 _⟩
    · exact (hD₁ _ hC₂).elim
  rcases h₂.cases_head with rfl | ⟨C₂, hC₂, hC₂D₂⟩
  · exact (hD₂ _ hC₁).elim
  -- Complete the diamond from `C`, run one corner to a curve admitting no step, and carry that
  -- chain along the arrow to the other corner.
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := isPrestableDomain_iff.mp h
  have := Fintype.ofFinite N
  have := Fintype.ofFinite R
  obtain ⟨E₁, E₂, hE₁, hE₂, ⟨f⟩⟩ := hC₁.exists_reflGen_iso
    (by rw [hg, ← Nat.card_eq_fintype_card]; omega) hC₂
  have h₁' := h.of_contractionStep hC₁
  have h₂' := h.of_contractionStep hC₂
  have hE₁' := h₁'.of_reflTransGen_contractionStep hE₁.to_reflTransGen
  have hE₂' := h₂'.of_reflTransGen_contractionStep hE₂.to_reflTransGen
  obtain ⟨_, -⟩ := isPrestableDomain_iff.mp hE₁'
  obtain ⟨S₁, hS₁, hS₁'⟩ := E₁.exists_reflTransGen_contractionStep_forall_not
  have := hE₁'.connectedSpace
  have := hE₂'.connectedSpace
  obtain ⟨S₂, hS₂, ⟨f'⟩⟩ := AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso hS₁ f
  have hS₂' (D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R) :
      ¬ AuxiliaryMarkedCurve.ContractionStep S₂ D := fun hD ↦ by
    have := (hE₁'.of_reflTransGen_contractionStep hS₁).connectedSpace
    have := (hE₂'.of_reflTransGen_contractionStep hS₂).connectedSpace
    obtain ⟨D', hD', -⟩ := hD.exists_iso (Groupoid.inv f')
    exact hS₁' D' hD'
  obtain ⟨a⟩ := ih _ (hk ▸ hC₁.natCard_ι_lt) h₁' hC₁D₁ (hE₁.to_reflTransGen.trans hS₁) hD₁ hS₁'
    rfl
  obtain ⟨b⟩ := ih _ (hk ▸ hC₂.natCard_ι_lt) h₂' hC₂D₂ (hE₂.to_reflTransGen.trans hS₂) hD₂ hS₂'
    rfl
  exact ⟨a ≫ f' ≫ Groupoid.inv b⟩

end SymplecticGeometry.IsPrestableDomain

end
