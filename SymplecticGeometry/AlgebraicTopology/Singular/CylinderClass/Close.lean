/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
public import SymplecticGeometry.Topology.Homotopy.Equiconnecting
import SymplecticGeometry.Topology.Homotopy.Square

/-!
# Close cylinders have one class

Two cylinders `w w'` from a loop `x` to a loop `y` agree on the ends `{0, 1} × AddCircle 1`. If
their values are close, in the sense of an equiconnecting map `l` of `X` (Tau Ceti's
`TauCeti.IsEquiconnecting`) defined at every pair `(w p, w' p)`, then they have one class. The
last paragraph below says how this is proved.

In a compact locally equiconnected space, such as a compact Hausdorff boundaryless smooth
manifold (Tau Ceti's `Manifold.locallyEquiconnectedSpace`), closeness can be measured by the
distance read through a continuous injective map `e` into a metric space: there is `ε > 0` such
that cylinders whose values are `ε`-close have one class, and so have cylinders that agree on
some set, such as a neighbourhood of the ends, and are `ε`-close off it.

Cylinders whose ends differ can be compared in the same way. For loops `a b` with every pair
`(a θ, b θ)` in the domain `W` of `l`, the cylinder `(r, θ) ↦ l (a θ, b θ) r` gives a class
`SymplecticGeometry.CylinderClass.ofEquiconnecting` from `a` to `b`. If `w` runs from `a` to `b`,
`w'` from `x` to `y`, and every pair `(w p, w' p)` lies in `W`, then `(r, p) ↦ l (w p, w' p) r` is
a square whose sides are `w`, `w'` and the cylinders along the connecting paths at the two ends.
So `w` is homotopic relative to its ends to the path around the three other sides
(`ContinuousMap.Homotopy.homotopic_trans_trans_symm_of_continuous`), and its class is the class
from `a` to `x`, then the class of `w'`, then the reverse of the class from `b` to `y`.
When `a = x` and `b = y`, the two outer classes are trivial, and the file proves the case of
equal ends, `SymplecticGeometry.CylinderClass.mk_eq_mk_of_isEquiconnecting`, this way.

## Main results

* `SymplecticGeometry.CylinderClass.mk_eq_mk_of_isEquiconnecting`: cylinders whose pairs of
  values lie in the domain of an equiconnecting map have one class.
* `SymplecticGeometry.CylinderClass.exists_pos_mk_eq_mk_of_dist_lt`: in a compact locally
  equiconnected space, `ε`-close cylinders have one class.
* `SymplecticGeometry.CylinderClass.exists_pos_mk_eq_mk_of_eqOn_of_dist_lt`: the same for
  cylinders that agree on a set and are `ε`-close off it.
* `SymplecticGeometry.CylinderClass.ofEquiconnecting`: the class of cylinders between two close
  loops along the connecting paths.
* `SymplecticGeometry.CylinderClass.mk_eq_ofEquiconnecting_trans`: the class of a cylinder in terms
  of the class of a close cylinder whose ends are close to its own.
* `SymplecticGeometry.CylinderClass.cast_ofEquiconnecting_trans_trans_symm`: a class conjugated by
  the classes along the connecting paths, read between equal loops.
* `SymplecticGeometry.CylinderClass.ofEquiconnecting_trans_cast_trans_symm`: the same with the
  middle class read between equal loops.
-/

public section

open Set Function unitInterval

namespace SymplecticGeometry

namespace CylinderClass

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

/-! ### The class along the connecting paths between close loops -/

/-- The class of cylinders from the loop `a` to the loop `b` along the connecting paths of an
equiconnecting map `l` defined at every pair `(a θ, b θ)`: the class of the cylinder
`(r, θ) ↦ l (a θ, b θ) r` (`TauCeti.IsEquiconnecting.homotopyRel`). -/
def ofEquiconnecting {W : Set (X × X)} {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l)
    (a b : C(AddCircle (1 : ℝ), X)) (hab : ∀ θ, (a θ, b θ) ∈ W) : CylinderClass a b :=
  mk (h.homotopyRel a b hab).toHomotopy

theorem ofEquiconnecting_def {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) (a b : C(AddCircle (1 : ℝ), X))
    (hab : ∀ θ, (a θ, b θ) ∈ W) :
    ofEquiconnecting h a b hab = mk (h.homotopyRel a b hab).toHomotopy :=
  (rfl)

/-- The connecting paths from a loop to itself are constant, so the class along them is the class
of the constant cylinder. -/
@[simp]
theorem ofEquiconnecting_self {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) (a : C(AddCircle (1 : ℝ), X)) (haa : ∀ θ, (a θ, a θ) ∈ W) :
    ofEquiconnecting h a a haa = refl a := by
  rw [ofEquiconnecting_def, ← mk_refl]
  congr 1
  ext p
  simp [h.apply_self]

/-- The class along the connecting paths, transported along equalities of its end loops, is the
class along the connecting paths between the new end loops. -/
theorem cast_ofEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {a a' b b' : C(AddCircle (1 : ℝ), X)} (ha : a = a')
    (hb : b = b') (hab : ∀ θ, (a θ, b θ) ∈ W) (hab' : ∀ θ, (a' θ, b' θ) ∈ W) :
    (ofEquiconnecting h a b hab).cast ha hb = ofEquiconnecting h a' b' hab' := by
  subst ha hb
  exact cast_rfl _

/-- A class `Q` from `x` to `y`, conjugated by the classes along the connecting paths from the
loops `a` and `b` to `x` and `y`, and transported along `a = a'` and `b = b'`, is `Q` conjugated
by the classes along the connecting paths from `a'` and `b'`. -/
theorem cast_ofEquiconnecting_trans_trans_symm {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {a a' b b' : C(AddCircle (1 : ℝ), X)} (ha : a = a')
    (hb : b = b') (Q : CylinderClass x y) (hax : ∀ θ, (a θ, x θ) ∈ W)
    (hax' : ∀ θ, (a' θ, x θ) ∈ W) (hby : ∀ θ, (b θ, y θ) ∈ W) (hby' : ∀ θ, (b' θ, y θ) ∈ W) :
    ((ofEquiconnecting h a x hax).trans (Q.trans (ofEquiconnecting h b y hby).symm)).cast ha hb =
      (ofEquiconnecting h a' x hax').trans (Q.trans (ofEquiconnecting h b' y hby').symm) := by
  rw [cast_trans ha rfl hb, cast_ofEquiconnecting h ha rfl hax hax']
  subst hb
  rw [cast_rfl]

/-- A class `Q` from `x` to `y`, read between `x'` and `y'` along `x = x'` and `y = y'`, and
conjugated by the classes along the connecting paths from the loops `a` and `b` to `x'` and `y'`,
is `Q` conjugated by the classes along the connecting paths from `a` and `b` to `x` and `y`. -/
theorem ofEquiconnecting_trans_cast_trans_symm {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {a b x' y' : C(AddCircle (1 : ℝ), X)} (hx : x = x')
    (hy : y = y') (Q : CylinderClass x y) (hax : ∀ θ, (a θ, x θ) ∈ W)
    (hax' : ∀ θ, (a θ, x' θ) ∈ W) (hby : ∀ θ, (b θ, y θ) ∈ W) (hby' : ∀ θ, (b θ, y' θ) ∈ W) :
    (ofEquiconnecting h a x' hax').trans
        ((Q.cast hx hy).trans (ofEquiconnecting h b y' hby').symm) =
      (ofEquiconnecting h a x hax).trans (Q.trans (ofEquiconnecting h b y hby).symm) := by
  subst hx hy
  rw [cast_rfl]

/-- **Close cylinders with close ends.** Let `w` be a cylinder from `a` to `b` and `w'` one from
`x` to `y`, whose pairs of values `(w p, w' p)` all lie in the domain `W` of an equiconnecting map
`l`. Their pairs at the ends, `(a θ, x θ)` and `(b θ, y θ)`, are also given as `hax` and `hby`,
which the classes along the connecting paths need. Then the class of `w` is the class along the
connecting paths from `a` to `x`, followed by the class of `w'`, followed by the reverse of the
class along the connecting paths from `b` to `y`. -/
theorem mk_eq_ofEquiconnecting_trans {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {a b : C(AddCircle (1 : ℝ), X)}
    (w : ContinuousMap.Homotopy a b) (w' : ContinuousMap.Homotopy x y)
    (hww' : ∀ p, (w p, w' p) ∈ W) (hax : ∀ θ, (a θ, x θ) ∈ W) (hby : ∀ θ, (b θ, y θ) ∈ W) :
    mk w =
      (ofEquiconnecting h a x hax).trans ((mk w').trans (ofEquiconnecting h b y hby).symm) := by
  rw [ofEquiconnecting_def, ofEquiconnecting_def, ← mk_symm, ← mk_trans, ← mk_trans]
  refine mk_eq_mk_of_homotopic <|
    ContinuousMap.Homotopy.homotopic_trans_trans_symm_of_continuous
      (fun q ↦ l (w (q.2.1, q.2.2), w' (q.2.1, q.2.2)) q.1)
      (h.continuous_comp (by fun_prop) (by fun_prop) (by fun_prop) fun q ↦ hww' _)
      (fun t θ ↦ h.apply_zero _ (hww' _)) (fun t θ ↦ h.apply_one _ (hww' _))
      (fun r θ ↦ ?_) (fun r θ ↦ ?_) <;> simp

/-- Two cylinders from `x` to `y` whose pairs of values `(w p, w' p)` all lie in the domain `W` of
an equiconnecting map have one class. This is the case of equal ends of
`SymplecticGeometry.CylinderClass.mk_eq_ofEquiconnecting_trans`, where both classes along the
connecting paths are trivial. -/
theorem mk_eq_mk_of_isEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) {w w' : ContinuousMap.Homotopy x y}
    (hww' : ∀ p, (w p, w' p) ∈ W) : mk w = mk w' := by
  simpa using mk_eq_ofEquiconnecting_trans h w w' hww' (fun _ ↦ h.mk_self_mem _)
    (fun _ ↦ h.mk_self_mem _)

variable [CompactSpace X] [TauCeti.LocallyEquiconnectedSpace X] {F : Type*} [MetricSpace F]
  {e : X → F}

/-- **Close cylinders have one class.** For a continuous injective map `e` of a compact locally
equiconnected space `X` into a metric space, there is `ε > 0` such that any two cylinders `w w'`
from a loop `x` to a loop `y` with `dist (e (w p)) (e (w' p)) < ε` for every `p` have one class.

Compact Hausdorff boundaryless smooth manifolds are locally equiconnected by Tau Ceti's
`Manifold.locallyEquiconnectedSpace`. -/
theorem exists_pos_mk_eq_mk_of_dist_lt (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {x y : C(AddCircle (1 : ℝ), X)} (w w' : ContinuousMap.Homotopy x y),
      (∀ p, dist (e (w p)) (e (w' p)) < ε) → mk w = mk w' := by
  obtain ⟨W, l, h, ε, hε, hεW⟩ :=
    TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt he he'
  exact ⟨ε, hε, fun w w' hww' ↦ mk_eq_mk_of_isEquiconnecting h fun p ↦ hεW _ _ (hww' p)⟩

/-- **Cylinders that agree on a set and are close off it have one class.** For a continuous
injective map `e` of a compact locally equiconnected space `X` into a metric space, there is
`ε > 0` such that any two cylinders `w w'` from a loop `x` to a loop `y` that agree on a set `S`,
such as a neighbourhood of the ends, and satisfy `dist (e (w p)) (e (w' p)) < ε` off `S`, have one
class. -/
theorem exists_pos_mk_eq_mk_of_eqOn_of_dist_lt (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {x y : C(AddCircle (1 : ℝ), X)} (w w' : ContinuousMap.Homotopy x y)
      (S : Set (I × AddCircle (1 : ℝ))), EqOn w w' S →
      (∀ p ∉ S, dist (e (w p)) (e (w' p)) < ε) → mk w = mk w' := by
  obtain ⟨ε, hε, hclose⟩ := exists_pos_mk_eq_mk_of_dist_lt he he'
  refine ⟨ε, hε, fun w w' S hS hoff ↦ hclose w w' fun p ↦ ?_⟩
  by_cases hp : p ∈ S
  · simpa [hS hp] using hε
  · exact hoff p hp

end CylinderClass

end SymplecticGeometry

end
