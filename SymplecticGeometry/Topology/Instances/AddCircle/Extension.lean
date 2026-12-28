/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.TietzeExtension

/-!
# Extending circle-valued maps from a closed set

Let `e : Y → X` be a closed embedding into a normal space, `A` a closed set of `X`, and `g` a
continuous real function on `Y`, the lift of the circle-valued map `y ↦ (g y : AddCircle p)`. If
that map vanishes on `e ⁻¹' A`, it need not extend along `e` to a continuous map on `X` that
vanishes on `A`: on `e ⁻¹' A` the lift `g` only takes values in the multiples of `p`, and it may
take two different ones there. It does extend in two cases:

* when `g` itself vanishes on `e ⁻¹' A`: extend `g` to a real function on `X` that vanishes on
  `A` (Tau Ceti's `ContinuousMap.exists_extension_eqOn_const`, a form of Tietze's theorem) and
  project it to the circle;
* when `e ⁻¹' A` is preconnected: then `g` is constant on `e ⁻¹' A`, its values lying in the
  discrete set of multiples of `p`, and `g` less that constant is a lift of the same map which
  vanishes on `e ⁻¹' A`.

Taking for `e` the inclusion of a closed set `F` gives these extensions from `F`, with `e ⁻¹' A`
the intersection `A ∩ F`. The steps follow the proof of Lemma 8.7.10 in [Pardon2016].

With nothing to vanish on, the first case gives the extension of any continuous map from a simply
connected, locally path-connected `Y`, such as a contractible and locally path-connected one, to
the circle: such a map has a real lift (Tau Ceti's `AddCircle.exists_continuousMap_lift`), and
the lift extends.

## Main results

* `AddCircle.exists_extension_eqOn_zero`: the extension when the lift vanishes on `e ⁻¹' A`.
* `AddCircle.exists_extension_eqOn_zero_of_isPreconnected`: the extension when `e ⁻¹' A` is
  preconnected.
* `AddCircle.exists_extension`: the extension of any circle-valued map from a simply connected,
  locally path-connected `Y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

open Set Topology

namespace AddCircle

universe u v

variable {X : Type u} [TopologicalSpace X] [NormalSpace X] {Y : Type v} [TopologicalSpace Y]
  {p : ℝ} {A : Set X} {e : Y → X}

/-- **Extension by zero of a circle-valued map with a lift that vanishes.** Let `e : Y → X` be a
closed embedding into a normal space, `A` a closed set of `X`, and `g` a continuous real function
on `Y` that vanishes on `e ⁻¹' A`. Then some continuous map from `X` to `AddCircle p` restricts
along `e` to the class of `g` and vanishes on `A`. -/
theorem exists_extension_eqOn_zero (he : IsClosedEmbedding e) (g : C(Y, ℝ)) (hA : IsClosed A)
    (hg : EqOn g 0 (e ⁻¹' A)) :
    ∃ χ : C(X, AddCircle p), χ ∘ e = (↑) ∘ g ∧ EqOn χ 0 A := by
  -- Extend `g` to a real function on `X` that vanishes on `A`, and project it to the circle.
  obtain ⟨h, hhe, hhA, -⟩ := ContinuousMap.exists_extension_eqOn_const he g hA isClosed_empty
    (disjoint_empty A) (a := (0 : ℝ)) (b := 0) hg fun _ hx => hx.elim
  refine ⟨⟨fun x => (h x : AddCircle p), (continuous_quotient_mk').comp h.continuous⟩,
    funext fun y => ?_, fun x hx => ?_⟩
  · simp [← hhe]
  · simp [hhA hx]

/-- **Extension by zero of a circle-valued map, along a preconnected preimage.** Let `e : Y → X`
be a closed embedding into a normal space, `A` a closed set of `X` such that `e ⁻¹' A` is
preconnected, and `g` a continuous real function on `Y` whose class in `AddCircle p` vanishes on
`e ⁻¹' A`. Then some continuous map from `X` to `AddCircle p` restricts along `e` to the class of
`g` and vanishes on `A`. -/
theorem exists_extension_eqOn_zero_of_isPreconnected (he : IsClosedEmbedding e) (g : C(Y, ℝ))
    (hA : IsClosed A) (hAe : IsPreconnected (e ⁻¹' A))
    (hg : EqOn ((↑) ∘ g : Y → AddCircle p) 0 (e ⁻¹' A)) :
    ∃ χ : C(X, AddCircle p), χ ∘ e = (↑) ∘ g ∧ EqOn χ 0 A := by
  rcases (e ⁻¹' A).eq_empty_or_nonempty with hne | ⟨y₀, hy₀⟩
  · exact exists_extension_eqOn_zero he g hA (by simp [hne])
  -- On the preconnected set `e ⁻¹' A`, `g` takes values in the discrete set of multiples of `p`,
  -- so it is constant there.
  have hmem (y : Y) (hy : y ∈ e ⁻¹' A) : g y ∈ (AddSubgroup.zmultiples p : Set ℝ) :=
    (QuotientAddGroup.eq_zero_iff _).mp (by simpa using hg hy)
  have hconst (y : Y) (hy : y ∈ e ⁻¹' A) : g y = g y₀ :=
    hAe.constant_of_mapsTo (isDiscrete_iff_discreteTopology.mpr
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples p))))
      g.continuous.continuousOn hmem hy hy₀
  obtain ⟨χ, hχe, hχA⟩ := exists_extension_eqOn_zero (p := p) he
    (g - ContinuousMap.const Y (g y₀)) hA fun y hy => by simp [hconst y hy]
  refine ⟨χ, hχe.trans (funext fun y => ?_), hχA⟩
  rw [Function.comp_apply, Function.comp_apply, sub_apply,
    ContinuousMap.const_apply, coe_sub, (QuotientAddGroup.eq_zero_iff _).mpr (hmem y₀ hy₀),
    sub_zero]

/-- **Extension of a circle-valued map from a simply connected subspace.** Let `e : Y → X` be a
closed embedding into a normal space, with `Y` simply connected and locally path-connected, for
instance contractible and locally path-connected. Then every continuous map from `Y` to
`AddCircle p` is the restriction along `e` of a continuous map on `X`. -/
theorem exists_extension [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (he : IsClosedEmbedding e) (f : C(Y, AddCircle p)) :
    ∃ χ : C(X, AddCircle p), χ ∘ e = f := by
  -- Lift `f` to `ℝ`, then extend the lift with nothing to vanish on.
  obtain ⟨g, hg⟩ := exists_continuousMap_lift f
  obtain ⟨χ, hχ, -⟩ := exists_extension_eqOn_zero (p := p) (A := ∅) he g isClosed_empty (by simp)
  exact ⟨χ, hχ.trans (funext hg)⟩

end AddCircle

end
