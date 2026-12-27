/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.Algebra.Algebra
import SymplecticGeometry.Topology.UniformSpace.Compact

/-!
# Close maps into a locally equiconnected space are homotopic

Let `l` be an equiconnecting map of `X` on the neighbourhood `W` of the diagonal, in the sense of
Tau Ceti's `TauCeti.IsEquiconnecting`. If two continuous maps `f g : Y → X` are `W`-close, that
is `(f y, g y) ∈ W` for every `y`, then `(t, y) ↦ l (f y, g y) t` is a homotopy from `f` to `g`.
Since `l (x, x)` is the constant path, it fixes every point where `f` and `g` agree.

On a compact space, closeness in the sense of `W` follows from closeness in any metric read
through a continuous injective map `e : X → F`
(`exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet`). So a compact locally equiconnected space
has an `ε > 0` such that maps `f g` with `dist (e (f y)) (e (g y)) < ε` for every `y` are homotopic
relative to the set where they agree. By Tau Ceti's `Manifold.locallyEquiconnectedSpace`, this
applies to every compact Hausdorff boundaryless smooth manifold.

The homotopy is the one of Tau Ceti's private `TauCeti.Floer.equiconnectingHomotopy` (in
`TauCeti/Geometry/Symplectic/Floer/Cap/CloseHomotopy.lean`), there for free homotopies of loops,
here for any two close maps.

## Main results

* `TauCeti.IsEquiconnecting.homotopyRel`: the homotopy along the connecting paths between two
  `W`-close maps, relative to the set where they agree.
* `TauCeti.IsEquiconnecting.pinch`: a map pinched towards a point along the connecting paths, for
  the times given by a function `φ : C(Y, I)`, and `TauCeti.IsEquiconnecting.pinchHomotopy`, the
  homotopy to it from the map itself, which scales `φ` by the time.
* `TauCeti.LocallyEquiconnectedSpace.exists_homotopicRel`: a locally equiconnected space has an
  open neighbourhood `W` of the diagonal such that `W`-close maps are homotopic relative to the
  set where they agree.
* `TauCeti.LocallyEquiconnectedSpace.exists_pos_homotopicRel_of_dist_lt`: the same with an `ε` in
  place of `W`, on a compact locally equiconnected space.

## References

* R. H. Fox, *On fibre spaces. II*, Bull. Amer. Math. Soc. 49 (1943), 733–735.
* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

universe u

open Set Function unitInterval

variable {X F : Type*} [TopologicalSpace X]

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y]

namespace IsEquiconnecting

variable {W : Set (X × X)} {l : X × X → I → X}

/-- The homotopy `(t, y) ↦ l (f y, g y) t` from `f` to `g` along the connecting paths of an
equiconnecting map `l` defined at every pair `(f y, g y)`. It is relative to the set where `f` and
`g` agree, since the connecting path from a point to itself is constant. -/
def homotopyRel (h : IsEquiconnecting W l) (f g : C(Y, X)) (hfg : ∀ y, (f y, g y) ∈ W) :
    f.HomotopyRel g {y | f y = g y} where
  toFun p := l (f p.2, g p.2) p.1
  continuous_toFun := h.continuous_comp (by fun_prop) (by fun_prop) (by fun_prop) fun p ↦ hfg p.2
  map_zero_left y := h.apply_zero _ (hfg y)
  map_one_left y := h.apply_one _ (hfg y)
  -- membership in `{y | f y = g y}` is the equation itself
  prop' t y (hy : f y = g y) := by simp [hy, h.apply_self]

/-- The homotopy `h.homotopyRel f g hfg` takes the value `l (f y, g y) t` at `(t, y)`. -/
@[simp]
theorem homotopyRel_apply (h : IsEquiconnecting W l) (f g : C(Y, X)) (hfg : ∀ y, (f y, g y) ∈ W)
    (p : I × Y) : h.homotopyRel f g hfg p = l (f p.2, g p.2) p.1 :=
  (rfl)

/-- Two maps whose pairs of values lie in the domain `W` of an equiconnecting map are homotopic
relative to the set where they agree. -/
theorem homotopicRel (h : IsEquiconnecting W l) {f g : C(Y, X)} (hfg : ∀ y, (f y, g y) ∈ W) :
    f.HomotopicRel g {y | f y = g y} :=
  ⟨h.homotopyRel f g hfg⟩

section Pinch

noncomputable section

variable {K : Set Y}

open scoped Classical in
/-- The map `w : C(Y, X)` **pinched** towards the point `c` by `φ : C(Y, I)`: at each `y` of the
closed set `K` it is `l (w y, c) (φ y)`, the point reached along the connecting path from `w y` to
`c` at the time `φ y`; off `K` it is `w y`. This needs `(w y, c) ∈ W` on `K`, and `φ` to vanish
off `K`. It is `w` where `φ` is `0` and `c` where `φ` is `1`. -/
def pinch (h : IsEquiconnecting W l) (w : C(Y, X)) (c : X) (φ : C(Y, I)) (hK : IsClosed K)
    (hφ : ∀ y, φ y ≠ 0 → y ∈ K) (hw : ∀ y ∈ K, (w y, c) ∈ W) : C(Y, X) where
  toFun y := if y ∈ K then l (w y, c) (φ y) else w y
  continuous_toFun := by
    refine continuous_if (fun y hy => ?_) ?_ w.continuous.continuousOn
    · rw [ofPred_mem_eq] at hy
      have hφy : φ y = 0 := by
        by_contra hne
        exact hy.2 <| interior_maximal (fun y => hφ y)
          (isOpen_ne_fun φ.continuous continuous_const) hne
      rw [hφy]
      exact h.apply_zero _ (hw y (hK.frontier_subset hy))
    · rw [ofPred_mem_eq, hK.closure_eq]
      exact h.continuousOn_comp w.continuous.continuousOn continuousOn_const
        φ.continuous.continuousOn hw

variable (h : IsEquiconnecting W l) (w : C(Y, X)) (c : X) (φ : C(Y, I)) (hK : IsClosed K)
  (hφ : ∀ y, φ y ≠ 0 → y ∈ K) (hw : ∀ y ∈ K, (w y, c) ∈ W)

open scoped Classical in
theorem pinch_apply (y : Y) :
    h.pinch w c φ hK hφ hw y = if y ∈ K then l (w y, c) (φ y) else w y :=
  (rfl)

/-- On `K`, the pinched map follows the connecting path from `w y` to `c` for the time `φ y`. -/
theorem pinch_apply_of_mem {y : Y} (hy : y ∈ K) :
    h.pinch w c φ hK hφ hw y = l (w y, c) (φ y) := by
  rw [pinch_apply, ite_eq_left hy]

/-- Where `φ` vanishes, the pinched map is `w`. -/
theorem pinch_apply_of_eq_zero {y : Y} (hy : φ y = 0) : h.pinch w c φ hK hφ hw y = w y := by
  rw [pinch_apply]
  split_ifs with hyK
  · rw [hy]
    exact h.apply_zero _ (hw y hyK)
  · rfl

/-- Where `φ` is `1`, the pinched map is `c`. -/
theorem pinch_apply_of_eq_one {y : Y} (hy : φ y = 1) : h.pinch w c φ hK hφ hw y = c := by
  have hyK : y ∈ K := hφ y (by simp [hy])
  rw [h.pinch_apply_of_mem w c φ hK hφ hw hyK, hy]
  exact h.apply_one _ (hw y hyK)

/-- The homotopy from `w` to the pinched map `h.pinch w c φ hK hφ hw`: at time `t` it is the map
pinched by `t * φ`. -/
def pinchHomotopy : w.Homotopy (h.pinch w c φ hK hφ hw) where
  toContinuousMap := h.pinch (w.comp .snd) c ⟨fun q => q.1 * φ q.2, by fun_prop⟩
    (hK.preimage continuous_snd) (fun q hq => hφ q.2 (right_ne_zero_of_mul hq))
    (fun q hq => by simpa using hw q.2 hq)
  map_zero_left y := by
    rw [ContinuousMap.toFun_eq_coe, pinch_apply_of_eq_zero _ _ _ _ _ _ _ (by simp)]
    simp
  map_one_left y := by by_cases hy : y ∈ K <;> simp [pinch_apply, hy]

open scoped Classical in
theorem pinchHomotopy_apply (q : I × Y) :
    h.pinchHomotopy w c φ hK hφ hw q =
      if q.2 ∈ K then l (w q.2, c) (q.1 * φ q.2) else w q.2 := by
  rw [← ContinuousMap.Homotopy.coe_toContinuousMap, pinchHomotopy, pinch_apply]
  simp

/-- The pinched map is homotopic to `w`. -/
theorem pinch_homotopic : (h.pinch w c φ hK hφ hw).Homotopic w :=
  ⟨(h.pinchHomotopy w c φ hK hφ hw).symm⟩

end

end Pinch

end IsEquiconnecting

namespace LocallyEquiconnectedSpace

variable [LocallyEquiconnectedSpace X]

/-- **Close maps are homotopic.** A locally equiconnected space `X` has an open neighbourhood `W`
of the diagonal of `X × X` such that any two continuous maps `f g : Y → X` with `(f y, g y) ∈ W`
for every `y` are homotopic relative to the set where they agree. -/
theorem exists_homotopicRel :
    ∃ W : Set (X × X), IsOpen W ∧ diagonal X ⊆ W ∧ ∀ {Y : Type u} [TopologicalSpace Y]
      (f g : C(Y, X)), (∀ y, (f y, g y) ∈ W) → f.HomotopicRel g {y | f y = g y} := by
  obtain ⟨W, l, h⟩ := exists_isEquiconnecting (X := X)
  exact ⟨W, h.isOpen, h.diagonal_subset, fun _ _ ↦ h.homotopicRel⟩

/-- **Uniformly close maps into a compact locally equiconnected space are homotopic.** For a
continuous injective map `e` of a compact locally equiconnected space `X` into a metric space,
there is `ε > 0` such that any two continuous maps `f g : Y → X` with
`dist (e (f y)) (e (g y)) < ε` for every `y` are homotopic relative to the set where they agree.

Compact Hausdorff boundaryless smooth manifolds are locally equiconnected by Tau Ceti's
`Manifold.locallyEquiconnectedSpace`. -/
theorem exists_pos_homotopicRel_of_dist_lt [CompactSpace X] [MetricSpace F] {e : X → F}
    (he : Continuous e) (he' : Injective e) :
    ∃ ε > 0, ∀ {Y : Type u} [TopologicalSpace Y] (f g : C(Y, X)),
      (∀ y, dist (e (f y)) (e (g y)) < ε) → f.HomotopicRel g {y | f y = g y} := by
  obtain ⟨W, hW, hdiag, hclose⟩ := exists_homotopicRel (X := X)
  obtain ⟨ε, hε, hεW⟩ :=
    exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet (hW.mem_nhdsSet.2 hdiag) he he'
  exact ⟨ε, hε, fun f g hfg ↦ hclose f g fun y ↦ hεW _ _ (hfg y)⟩

end LocallyEquiconnectedSpace

end TauCeti

end
