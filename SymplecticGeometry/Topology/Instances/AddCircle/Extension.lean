/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Topology.TietzeExtension

/-!
# Extending circle-valued maps by zero from a closed set

Let `A` and `F` be closed sets of a normal space `X`, and `g` a continuous real function on `F`,
the lift of the circle-valued map `x ↦ (g x : AddCircle p)`. If that map vanishes on `A ∩ F`, it
need not extend to a continuous map on `X` that vanishes on `A`: on `A ∩ F` the lift `g` only
takes values in the multiples of `p`, and it may take two different ones there. It does extend
in two cases:

* when `g` itself vanishes on `A ∩ F`: extend `g` to a real function on `X` that vanishes on `A`
  (Tau Ceti's `ContinuousMap.exists_extension_eqOn_const`, a form of Tietze's theorem) and
  project it to the circle;
* when `A ∩ F` is preconnected: then `g` is constant on `A ∩ F`, its values lying in the discrete
  set of multiples of `p`, and `g` less that constant is a lift of the same map which vanishes on
  `A ∩ F`.

## Main results

* `AddCircle.exists_continuousMap_eq_of_eq_zero`: the extension when the lift vanishes on
  `A ∩ F`.
* `AddCircle.exists_continuousMap_eq_of_isPreconnected`: the extension when `A ∩ F` is
  preconnected.
-/

public section

open Set

namespace AddCircle

universe u

variable {X : Type u} [TopologicalSpace X] [NormalSpace X] {p : ℝ} {A F : Set X}

/-- **Extension by zero of a circle-valued map with a lift that vanishes.** Let `A` and `F` be
closed sets of a normal space `X`, and `g` a continuous real function on `F` that vanishes on
`A ∩ F`. Then some continuous map from `X` to `AddCircle p` agrees with the class of `g` on `F`
and vanishes on `A`. -/
theorem exists_continuousMap_eq_of_eq_zero (hA : IsClosed A) (hF : IsClosed F) (g : C(F, ℝ))
    (hg : ∀ x : F, x.val ∈ A → g x = 0) :
    ∃ χ : C(X, AddCircle p), (∀ x : F, χ x = g x) ∧ ∀ x ∈ A, χ x = 0 := by
  -- Extend `g` to a real function on `X` that vanishes on `A`, and project it to the circle.
  obtain ⟨h, hhF, hhA, -⟩ := ContinuousMap.exists_extension_eqOn_const
    hF.isClosedEmbedding_subtypeVal g hA isClosed_empty (disjoint_empty A) (a := (0 : ℝ)) (b := 0)
    hg fun _ hx => hx.elim
  refine ⟨⟨fun x => (h x : AddCircle p), (continuous_quotient_mk').comp h.continuous⟩,
    fun x => ?_, fun x hx => ?_⟩
  · simpa using congrArg ((↑) : ℝ → AddCircle p) (congrFun hhF x)
  · simpa using congrArg ((↑) : ℝ → AddCircle p) (hhA hx)

/-- **Extension by zero of a circle-valued map from a closed set, along a preconnected
intersection.** Let `A` and `F` be closed sets of a normal space `X` such that `A ∩ F` is
preconnected, and `g` a continuous real function on `F` whose class in `AddCircle p` vanishes on
`A ∩ F`. Then some continuous map from `X` to `AddCircle p` agrees with the class of `g` on `F`
and vanishes on `A`. -/
theorem exists_continuousMap_eq_of_isPreconnected (hA : IsClosed A) (hF : IsClosed F)
    (hAF : IsPreconnected (A ∩ F)) (g : C(F, ℝ))
    (hg : ∀ x : F, x.val ∈ A → (g x : AddCircle p) = 0) :
    ∃ χ : C(X, AddCircle p), (∀ x : F, χ x = g x) ∧ ∀ x ∈ A, χ x = 0 := by
  by_cases hne : ∃ x₀ : F, x₀.val ∈ A
  · obtain ⟨x₀, hx₀⟩ := hne
    -- On the preconnected set `A ∩ F`, `g` takes values in the discrete set of multiples of `p`,
    -- so it is constant there.
    have hpre : IsPreconnected (((↑) : F → X) ⁻¹' A) := by
      rwa [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_comm]
    have hmem (x : F) (hx : x.val ∈ A) : g x ∈ (AddSubgroup.zmultiples p : Set ℝ) :=
      (QuotientAddGroup.eq_zero_iff _).mp (hg x hx)
    have hconst (x : F) (hx : x.val ∈ A) : g x = g x₀ :=
      hpre.constant_of_mapsTo (isDiscrete_iff_discreteTopology.mpr
        (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples p))))
        g.continuous.continuousOn hmem hx hx₀
    obtain ⟨χ, hχF, hχA⟩ := exists_continuousMap_eq_of_eq_zero (p := p) hA hF
      (g - ContinuousMap.const F (g x₀)) fun x hx => by simp [hconst x hx]
    refine ⟨χ, fun x => ?_, hχA⟩
    rw [hχF x, sub_apply, ContinuousMap.const_apply, coe_sub,
      (QuotientAddGroup.eq_zero_iff _).mpr (hmem x₀ hx₀), sub_zero]
  · push Not at hne
    exact exists_continuousMap_eq_of_eq_zero hA hF g fun x hx => absurd hx (hne x)

end AddCircle

end
