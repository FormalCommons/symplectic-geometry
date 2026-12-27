/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close

/-!
# Close cylinders with asymptotic ends have one class

Let `w w' : ℝ × ℝ → X` be continuous cylinders, `w (s, 0) = w (s, 1)`, whose loops converge to
the loop of the same `x` as `s → -∞` and of the same `y` as `s → +∞`, so that both have a class
`SymplecticGeometry.CylinderClass.ofAsymptotic` from `x` to `y`. If the pairs of their values
`(w (s, t), w' (s, t))` with `t ∈ [0, 1]` all lie in the domain `W` of an equiconnecting map `l` of
`X` (Tau Ceti's `TauCeti.IsEquiconnecting`), they have one class. The cylinders are compared on the
whole strip `ℝ × [0, 1]`, ends included, without cutting them at finite heights.

The class `ofAsymptotic` is the class of the homotopy `asymptoticHomotopy` of maps from the
circle (`SymplecticGeometry.CylinderClass.ofAsymptotic_def`). At an interior time that homotopy is
a value of the cylinder, and at the times `0` and `1` it is a value of the loop of `x` or of `y`,
the same for `w` and `w'`, so that the pair lies on the diagonal and so in `W`
(`TauCeti.IsEquiconnecting.mk_self_mem`). Then
`SymplecticGeometry.CylinderClass.mk_eq_mk_of_isEquiconnecting` applies to the two homotopies.

When the end loops differ, `w` converging to `a` and `b` and `w'` to `x` and `y`, with the pairs
`(a θ, x θ)` and `(b θ, y θ)` in `W` too, the same reading of the two homotopies gives their pairs
of values in `W`, and `SymplecticGeometry.CylinderClass.mk_eq_ofEquiconnecting_trans` writes the
class of `w` as the class along the connecting paths from `a` to `x`
(`SymplecticGeometry.CylinderClass.ofEquiconnecting`), then the class of `w'`, then the reverse of
the class along the connecting paths from `b` to `y`.

In a compact locally equiconnected space, closeness can be measured by the distance read through
a continuous injective map `e` into a metric space, as in
`SymplecticGeometry.CylinderClass.exists_pos_mk_eq_mk_of_dist_lt`, whose proof, from Tau Ceti's
`TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt`, is followed here.

## Main results

* `SymplecticGeometry.CylinderClass.ofAsymptotic_eq_of_isEquiconnecting`: cylinders with
  asymptotic ends whose pairs of values lie in the domain of an equiconnecting map have one class.
* `SymplecticGeometry.CylinderClass.exists_pos_ofAsymptotic_eq_of_dist_lt`: in a compact locally
  equiconnected space, `ε`-close cylinders with asymptotic ends have one class.
* `SymplecticGeometry.CylinderClass.ofAsymptotic_eq_ofEquiconnecting_trans`: for close
  cylinders whose end loops are close but not equal, the class of one is the class of the other
  between the classes along the connecting paths of the end loops.
* `SymplecticGeometry.CylinderClass.exists_ofAsymptotic_eq_ofEquiconnecting_trans_of_dist_lt`: its
  version with `ε`-closeness in a compact locally equiconnected space.
-/

public section

open Filter Topology Function
open scoped unitInterval

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)} {w w' : ℝ × ℝ → X}

/-- **Close cylinders with asymptotic ends have one class.** Let `w w' : ℝ × ℝ → X` be continuous
cylinders, `w (s, 0) = w (s, 1)` and the same for `w'`, whose loops both converge to the loop of
`x` as `s → -∞` and to the loop of `y` as `s → +∞`. If every pair of values `(w (s, t), w' (s, t))`
with `t ∈ [0, 1]` lies in the domain `W` of an equiconnecting map, then `w` and `w'` have the same
class from `x` to `y`. -/
theorem ofAsymptotic_eq_of_isEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) (hww' : ∀ s (t : I), (w (s, t), w' (s, t)) ∈ W)
    (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))
    (hw' : Continuous w') (hloop' : ∀ s, w' (s, 0) = w' (s, 1))
    (h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
    (h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))) :
    ofAsymptotic hw hloop h₀ h₁ = ofAsymptotic hw' hloop' h₀' h₁' := by
  rw [ofAsymptotic_def, ofAsymptotic_def]
  refine mk_eq_mk_of_isEquiconnecting h fun ⟨r, θ⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [asymptoticHomotopy_apply_ofUnitInterval, asymptoticHomotopy_apply_ofUnitInterval,
    asymptoticLoopHomotopy_eq_asymptoticLoopMap, asymptoticLoopHomotopy_eq_asymptoticLoopMap,
    asymptoticLoopMap_def, asymptoticLoopMap_def]
  split_ifs
  · exact h.mk_self_mem _
  · exact h.mk_self_mem _
  · exact hww' _ _


/-- **Close cylinders with close asymptotic ends.** Let `w w' : ℝ × ℝ → X` be continuous cylinders,
`w (s, 0) = w (s, 1)` and the same for `w'`, whose loops converge to the loops of `a` and `b` for
`w` and of `x` and `y` for `w'`, as `s → -∞` and `s → +∞`. If every pair of values
`(w (s, t), w' (s, t))` with `t ∈ [0, 1]`, and every pair `(a θ, x θ)` and `(b θ, y θ)`, lies in
the domain `W` of an equiconnecting map `l`, then the class of `w` is the class along the
connecting paths from `a` to `x`, followed by the class of `w'`, followed by the reverse of the
class along the connecting paths from `b` to `y`. For `a = x` and `b = y` the two outer classes
are trivial (`SymplecticGeometry.CylinderClass.ofEquiconnecting_self`), and this is
`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_of_isEquiconnecting`. -/
theorem ofAsymptotic_eq_ofEquiconnecting_trans {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {a b : C(AddCircle (1 : ℝ), X)}
    (hww' : ∀ s (t : I), (w (s, t), w' (s, t)) ∈ W) (hax : ∀ θ, (a θ, x θ) ∈ W)
    (hby : ∀ θ, (b θ, y θ) ∈ W) (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (a.toLoop t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (b.toLoop t)))
    (hw' : Continuous w') (hloop' : ∀ s, w' (s, 0) = w' (s, 1))
    (h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
    (h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))) :
    ofAsymptotic hw hloop h₀ h₁ = (ofEquiconnecting h a x hax).trans
      ((ofAsymptotic hw' hloop' h₀' h₁').trans (ofEquiconnecting h b y hby).symm) := by
  rw [ofAsymptotic_def, ofAsymptotic_def]
  refine mk_eq_ofEquiconnecting_trans h _ _ (fun ⟨r, θ⟩ ↦ ?_) hax hby
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [asymptoticHomotopy_apply_ofUnitInterval, asymptoticHomotopy_apply_ofUnitInterval,
    asymptoticLoopHomotopy_eq_asymptoticLoopMap, asymptoticLoopHomotopy_eq_asymptoticLoopMap,
    asymptoticLoopMap_def, asymptoticLoopMap_def]
  split_ifs
  · simpa [ContinuousMap.toLoop_apply] using hax _
  · simpa [ContinuousMap.toLoop_apply] using hby _
  · exact hww' _ _
variable [CompactSpace X] [TauCeti.LocallyEquiconnectedSpace X] {F : Type*} [MetricSpace F]
  {e : X → F}

/-- **Close cylinders with asymptotic ends have one class.** For a continuous injective map `e` of
a compact locally equiconnected space `X` into a metric space, there is `ε > 0` such that any two
continuous cylinders `w w' : ℝ × ℝ → X`, `w (s, 0) = w (s, 1)` and the same for `w'`, whose loops
both converge to the loop of `x` as `s → -∞` and to the loop of `y` as `s → +∞`, and with
`dist (e (w (s, t))) (e (w' (s, t))) < ε` for every `s` and every `t ∈ [0, 1]`, have the same class
from `x` to `y`.

Compact Hausdorff boundaryless smooth manifolds are locally equiconnected by Tau Ceti's
`Manifold.locallyEquiconnectedSpace`. -/
theorem exists_pos_ofAsymptotic_eq_of_dist_lt (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {x y : C(AddCircle (1 : ℝ), X)} {w w' : ℝ × ℝ → X} (hw : Continuous w)
      (hloop : ∀ s, w (s, 0) = w (s, 1))
      (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
      (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))
      (hw' : Continuous w') (hloop' : ∀ s, w' (s, 0) = w' (s, 1))
      (h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
      (h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t))),
      (∀ s (t : I), dist (e (w (s, t))) (e (w' (s, t))) < ε) →
        ofAsymptotic hw hloop h₀ h₁ = ofAsymptotic hw' hloop' h₀' h₁' := by
  obtain ⟨W, l, h, ε, hε, hεW⟩ :=
    TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt he he'
  exact ⟨ε, hε, fun hw hloop h₀ h₁ hw' hloop' h₀' h₁' hww' ↦
    ofAsymptotic_eq_of_isEquiconnecting h (fun s t ↦ hεW _ _ (hww' s t)) hw hloop h₀ h₁ hw' hloop'
      h₀' h₁'⟩


/-- **Close cylinders with close asymptotic ends.** For a continuous injective map `e` of a compact
locally equiconnected space `X` into a metric space, there are an equiconnecting map `l` of `X` on
some `W` and `ε > 0` with the following property. The set `W` contains the pairs `(p, q)` with
`dist (e p) (e q) < ε`. Let `w w' : ℝ × ℝ → X` be continuous cylinders, `w (s, 0) = w (s, 1)` and
the same for `w'`, whose loops converge to the loops of `a` and `b` for `w` and of `x` and `y` for
`w'`, as `s → -∞` and `s → +∞`, with `dist (e (w (s, t))) (e (w' (s, t))) < ε` for every `s` and
every `t ∈ [0, 1]`, and with `dist (e (a θ)) (e (x θ)) < ε` and `dist (e (b θ)) (e (y θ)) < ε` for
every `θ`. Then the class of `w` is the class along the connecting paths of `l` from `a` to `x`,
followed by the class of `w'`, followed by the reverse of the class along the connecting paths
from `b` to `y`. -/
theorem exists_ofAsymptotic_eq_ofEquiconnecting_trans_of_dist_lt (he : Continuous e)
    (he' : Injective e) :
    ∃ (W : Set (X × X)) (l : X × X → I → X) (h : TauCeti.IsEquiconnecting W l) (ε : ℝ) (_ : 0 < ε)
      (hεW : ∀ p q, dist (e p) (e q) < ε → (p, q) ∈ W),
      ∀ {a b x y : C(AddCircle (1 : ℝ), X)} {w w' : ℝ × ℝ → X} (hw : Continuous w)
        (hloop : ∀ s, w (s, 0) = w (s, 1))
        (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (a.toLoop t)))
        (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (b.toLoop t)))
        (hw' : Continuous w') (hloop' : ∀ s, w' (s, 0) = w' (s, 1))
        (h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
        (h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))
        (hax : ∀ θ, dist (e (a θ)) (e (x θ)) < ε) (hby : ∀ θ, dist (e (b θ)) (e (y θ)) < ε),
        (∀ s (t : I), dist (e (w (s, t))) (e (w' (s, t))) < ε) →
          ofAsymptotic hw hloop h₀ h₁ =
            (ofEquiconnecting h a x fun θ ↦ hεW _ _ (hax θ)).trans
              ((ofAsymptotic hw' hloop' h₀' h₁').trans
                (ofEquiconnecting h b y fun θ ↦ hεW _ _ (hby θ)).symm) := by
  obtain ⟨W, l, h, ε, hε, hεW⟩ :=
    TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt he he'
  exact ⟨W, l, h, ε, hε, hεW, fun hw hloop h₀ h₁ hw' hloop' h₀' h₁' _ _ hww' ↦
    ofAsymptotic_eq_ofEquiconnecting_trans h (fun s t ↦ hεW _ _ (hww' s t)) _ _ hw hloop h₀ h₁ hw'
      hloop' h₀' h₁'⟩
end SymplecticGeometry.CylinderClass

end
