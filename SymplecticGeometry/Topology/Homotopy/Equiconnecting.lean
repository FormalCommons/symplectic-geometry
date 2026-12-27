/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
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

The map pinched on finitely many sets is built as the library's
`SymplecticGeometry.sphereCutOuterFinset` is: it chooses, at a point of some `K i`, the index of
that set, and its continuity follows by induction on the family, adding one set at a time
(`TauCeti.IsEquiconnecting.pinchFinset_insert`), each step being a single `pinch`.

## Main results

* `TauCeti.IsEquiconnecting.homotopyRel`: the homotopy along the connecting paths between two
  `W`-close maps, relative to the set where they agree.
* `TauCeti.IsEquiconnecting.pinch`: a map pinched towards a point along the connecting paths, for
  the times given by a function `φ : C(Y, I)`, and `TauCeti.IsEquiconnecting.pinchHomotopy`, the
  homotopy to it from the map itself, which scales `φ` by the time.
* `TauCeti.IsEquiconnecting.pinchFinset`: a map pinched at once on finitely many pairwise disjoint
  closed sets `K i`, towards a point `c i` on each, and
  `TauCeti.IsEquiconnecting.pinchFinset_homotopic`: it is homotopic to the map itself.
* `TauCeti.LocallyEquiconnectedSpace.exists_homotopicRel`: a locally equiconnected space has an
  open neighbourhood `W` of the diagonal such that `W`-close maps are homotopic relative to the
  set where they agree.
* `TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt`: on a compact locally
  equiconnected space, an equiconnecting map whose domain contains the pairs of points that are
  `ε`-close in a metric read through a continuous injective map, for some `ε > 0`.
* `TauCeti.LocallyEquiconnectedSpace.exists_pos_homotopicRel_of_dist_lt`: close maps are
  homotopic, with an `ε` in
  place of `W`, on a compact locally equiconnected space.
* `TauCeti.IsEquiconnecting.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt`: on a compact
  space, the connecting paths between points that are `δ`-close in such a metric stay `ε`-close
  to their endpoint.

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

section PinchFinset

noncomputable section

variable {ι : Type*} {K : ι → Set Y} {s : Finset ι}

open scoped Classical in
/-- The function behind `pinchFinset`: at a point of `K i` for some `i ∈ s`, the point reached
along the connecting path from `w y` to `c i` at the time `φ i y`; `w` elsewhere. -/
private def pinchFinsetFun (l : X × X → I → X) (w : C(Y, X)) (c : ι → X) (φ : ι → C(Y, I))
    (K : ι → Set Y) (s : Finset ι) (y : Y) : X :=
  if hy : ∃ i ∈ s, y ∈ K i then l (w y, c hy.choose) (φ hy.choose y) else w y

private theorem pinchFinsetFun_of_mem (w : C(Y, X)) (c : ι → X) (φ : ι → C(Y, I))
    (hd : (s : Set ι).PairwiseDisjoint K) {i : ι} (hi : i ∈ s) {y : Y} (hy : y ∈ K i) :
    pinchFinsetFun l w c φ K s y = l (w y, c i) (φ i y) := by
  have hy' : ∃ i ∈ s, y ∈ K i := ⟨i, hi, hy⟩
  rw [pinchFinsetFun, dite_eq_left hy',
    hd.elim hy'.choose_spec.1 hi (not_disjoint_iff.2 ⟨y, hy'.choose_spec.2, hy⟩)]

private theorem pinchFinsetFun_of_forall_notMem (w : C(Y, X)) (c : ι → X) (φ : ι → C(Y, I))
    {y : Y} (hy : ∀ i ∈ s, y ∉ K i) : pinchFinsetFun l w c φ K s y = w y := by
  rw [pinchFinsetFun, dite_eq_right]
  rintro ⟨i, hi, hyi⟩
  exact hy i hi hyi

/-- Adding the set `K j`, `j ∉ s`, to the family pinches the map once more, on `K j`. -/
private theorem pinchFinsetFun_insert [DecidableEq ι] (h : IsEquiconnecting W l) (w : C(Y, X))
    (c : ι → X) (φ : ι → C(Y, I)) {j : ι} (hj : j ∉ s) (hK : IsClosed (K j))
    (hφ : ∀ y, φ j y ≠ 0 → y ∈ K j) (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint K)
    (g : C(Y, X)) (hg : ⇑g = pinchFinsetFun l w c φ K s) (hg' : ∀ y ∈ K j, (g y, c j) ∈ W) :
    pinchFinsetFun l w c φ K (insert j s) = h.pinch g (c j) (φ j) hK hφ hg' := by
  have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
  ext y
  by_cases hyj : y ∈ K j
  · rw [h.pinch_apply_of_mem _ _ _ _ _ _ hyj,
      pinchFinsetFun_of_mem w c φ hd (Finset.mem_insert_self j s) hyj, hg,
      pinchFinsetFun_of_forall_notMem w c φ fun i hi =>
        (hd (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi hj).symm).notMem_of_mem_left hyj]
  rw [h.pinch_apply, ite_eq_right hyj, hg]
  by_cases hys : ∃ i ∈ s, y ∈ K i
  · obtain ⟨i, hi, hyi⟩ := hys
    rw [pinchFinsetFun_of_mem w c φ hd (Finset.mem_insert_of_mem hi) hyi,
      pinchFinsetFun_of_mem w c φ hds hi hyi]
  · push Not at hys
    rw [pinchFinsetFun_of_forall_notMem w c φ (Finset.forall_mem_insert _ _ _ |>.2 ⟨hyj, hys⟩),
      pinchFinsetFun_of_forall_notMem w c φ hys]

private theorem continuous_pinchFinsetFun (h : IsEquiconnecting W l) (w : C(Y, X)) (c : ι → X)
    (φ : ι → C(Y, I)) (hK : ∀ i ∈ s, IsClosed (K i)) (hφ : ∀ i ∈ s, ∀ y, φ i y ≠ 0 → y ∈ K i)
    (hw : ∀ i ∈ s, ∀ y ∈ K i, (w y, c i) ∈ W) (hd : (s : Set ι).PairwiseDisjoint K) :
    Continuous (pinchFinsetFun l w c φ K s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert w.continuous using 1
    ext y
    exact pinchFinsetFun_of_forall_notMem w c φ (by simp)
  | insert j s hj ih =>
    let g : C(Y, X) := ⟨_, ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hw i (Finset.mem_insert_of_mem hi)) (hd.subset (by simp))⟩
    have hg' : ∀ y ∈ K j, (g y, c j) ∈ W := fun y hy => by
      rw [ContinuousMap.coe_mk, pinchFinsetFun_of_forall_notMem w c φ fun i hi =>
        (hd (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi hj).symm).notMem_of_mem_left hy]
      exact hw j (Finset.mem_insert_self j s) y hy
    rw [pinchFinsetFun_insert h w c φ hj (hK j (Finset.mem_insert_self j s))
      (hφ j (Finset.mem_insert_self j s)) hd g rfl hg']
    exact (h.pinch g _ _ _ _ hg').continuous

/-- The map `w : C(Y, X)` **pinched** at once on the closed sets `K i`, `i ∈ s`, which are
pairwise disjoint: on `K i` it is `h.pinch w (c i) (φ i)`, the point reached along the connecting
path from `w y` to `c i` at the time `φ i y`; off every `K i` it is `w y`. This needs
`(w y, c i) ∈ W` on `K i`, and `φ i` to vanish off `K i`. -/
def pinchFinset (h : IsEquiconnecting W l) (w : C(Y, X)) (c : ι → X) (φ : ι → C(Y, I))
    (hK : ∀ i ∈ s, IsClosed (K i)) (hφ : ∀ i ∈ s, ∀ y, φ i y ≠ 0 → y ∈ K i)
    (hw : ∀ i ∈ s, ∀ y ∈ K i, (w y, c i) ∈ W) (hd : (s : Set ι).PairwiseDisjoint K) :
    C(Y, X) where
  toFun := pinchFinsetFun l w c φ K s
  continuous_toFun := continuous_pinchFinsetFun h w c φ hK hφ hw hd

variable (h : IsEquiconnecting W l) (w : C(Y, X)) (c : ι → X) (φ : ι → C(Y, I))
  (hK : ∀ i ∈ s, IsClosed (K i)) (hφ : ∀ i ∈ s, ∀ y, φ i y ≠ 0 → y ∈ K i)
  (hw : ∀ i ∈ s, ∀ y ∈ K i, (w y, c i) ∈ W) (hd : (s : Set ι).PairwiseDisjoint K)

/-- On `K i`, `i ∈ s`, the map pinched on the family follows the connecting path from `w y` to
`c i` for the time `φ i y`. -/
theorem pinchFinset_apply_of_mem {i : ι} (hi : i ∈ s) {y : Y} (hy : y ∈ K i) :
    h.pinchFinset w c φ hK hφ hw hd y = l (w y, c i) (φ i y) :=
  pinchFinsetFun_of_mem w c φ hd hi hy

/-- Off every `K i`, `i ∈ s`, the pinched map is `w`. -/
theorem pinchFinset_apply_of_forall_notMem {y : Y} (hy : ∀ i ∈ s, y ∉ K i) :
    h.pinchFinset w c φ hK hφ hw hd y = w y :=
  pinchFinsetFun_of_forall_notMem w c φ hy

/-- Where every `φ i`, `i ∈ s`, vanishes, the pinched map is `w`. -/
theorem pinchFinset_apply_of_forall_eq_zero {y : Y} (hy : ∀ i ∈ s, φ i y = 0) :
    h.pinchFinset w c φ hK hφ hw hd y = w y := by
  by_cases hys : ∃ i ∈ s, y ∈ K i
  · obtain ⟨i, hi, hyi⟩ := hys
    rw [h.pinchFinset_apply_of_mem w c φ hK hφ hw hd hi hyi, hy i hi,
      h.apply_zero _ (hw i hi y hyi)]
  · push Not at hys
    exact h.pinchFinset_apply_of_forall_notMem w c φ hK hφ hw hd hys

/-- Where `φ i` is `1`, for `i ∈ s`, the pinched map is `c i`. -/
theorem pinchFinset_apply_of_eq_one {i : ι} (hi : i ∈ s) {y : Y} (hy : φ i y = 1) :
    h.pinchFinset w c φ hK hφ hw hd y = c i := by
  have hyi : y ∈ K i := hφ i hi y (by simp [hy])
  rw [h.pinchFinset_apply_of_mem w c φ hK hφ hw hd hi hyi, hy, h.apply_one _ (hw i hi y hyi)]

/-- Pinched on the empty family, the map is `w`. -/
@[simp]
theorem pinchFinset_empty (hK : ∀ i ∈ (∅ : Finset ι), IsClosed (K i))
    (hφ : ∀ i ∈ (∅ : Finset ι), ∀ y, φ i y ≠ 0 → y ∈ K i)
    (hw : ∀ i ∈ (∅ : Finset ι), ∀ y ∈ K i, (w y, c i) ∈ W)
    (hd : ((∅ : Finset ι) : Set ι).PairwiseDisjoint K) :
    h.pinchFinset w c φ hK hφ hw hd = w :=
  ContinuousMap.ext fun _ => h.pinchFinset_apply_of_forall_notMem w c φ hK hφ hw hd (by simp)

/-- On `K j`, `j ∉ s`, the map pinched on the sets `K i`, `i ∈ s`, is `W`-close to `c j`, as `w`
is, when the sets of `insert j s` are pairwise disjoint. -/
theorem pinchFinset_mem_of_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hK' : ∀ i ∈ insert j s, IsClosed (K i)) (hφ' : ∀ i ∈ insert j s, ∀ y, φ i y ≠ 0 → y ∈ K i)
    (hw' : ∀ i ∈ insert j s, ∀ y ∈ K i, (w y, c i) ∈ W)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint K) (y : Y) (hy : y ∈ K j) :
    (h.pinchFinset w c φ (fun i hi => hK' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hφ' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hw' i (Finset.mem_insert_of_mem hi))
      (hd'.subset (Finset.coe_subset.2 (Finset.subset_insert j s))) y, c j) ∈ W := by
  rw [pinchFinset_apply_of_forall_notMem _ _ _ _ _ _ _ _ fun i hi =>
    (hd' (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi hj).symm).notMem_of_mem_left hy]
  exact hw' j (Finset.mem_insert_self j s) y hy

/-- Adding the set `K j`, `j ∉ s`, to the family pinches the map once more, on `K j`. -/
theorem pinchFinset_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hK' : ∀ i ∈ insert j s, IsClosed (K i)) (hφ' : ∀ i ∈ insert j s, ∀ y, φ i y ≠ 0 → y ∈ K i)
    (hw' : ∀ i ∈ insert j s, ∀ y ∈ K i, (w y, c i) ∈ W)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint K) :
    h.pinchFinset w c φ hK' hφ' hw' hd' =
      h.pinch (h.pinchFinset w c φ (fun i hi => hK' i (Finset.mem_insert_of_mem hi))
          (fun i hi => hφ' i (Finset.mem_insert_of_mem hi))
          (fun i hi => hw' i (Finset.mem_insert_of_mem hi))
          (hd'.subset (Finset.coe_subset.2 (Finset.subset_insert j s))))
        (c j) (φ j) (hK' j (Finset.mem_insert_self j s)) (hφ' j (Finset.mem_insert_self j s))
        (h.pinchFinset_mem_of_insert w c φ hj hK' hφ' hw' hd') :=
  DFunLike.coe_injective <| pinchFinsetFun_insert h w c φ hj _ _ hd' _ rfl _

/-- The map pinched on the family is homotopic to `w`. -/
theorem pinchFinset_homotopic : (h.pinchFinset w c φ hK hφ hw hd).Homotopic w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pinchFinset_empty]
  | insert j s hj ih =>
    rw [h.pinchFinset_insert w c φ hj]
    exact (h.pinch_homotopic _ _ _ _ _ _).trans (ih _ _ _ _)

end

end PinchFinset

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

/-- For a continuous injective map `e` of a compact locally equiconnected space `X` into a metric
space, there are an equiconnecting map `l` of `X` on some `W` and an `ε > 0` such that `W`
contains every pair `(a, b)` with `dist (e a) (e b) < ε`. -/
theorem exists_isEquiconnecting_of_dist_lt [CompactSpace X] [MetricSpace F] {e : X → F}
    (he : Continuous e) (he' : Injective e) :
    ∃ (W : Set (X × X)) (l : X × X → I → X), IsEquiconnecting W l ∧
      ∃ ε > 0, ∀ a b, dist (e a) (e b) < ε → (a, b) ∈ W := by
  obtain ⟨W, l, h⟩ := exists_isEquiconnecting (X := X)
  exact ⟨W, l, h, exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet
    (h.isOpen.mem_nhdsSet.2 h.diagonal_subset) he he'⟩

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
  obtain ⟨W, l, h, ε, hε, hεW⟩ := exists_isEquiconnecting_of_dist_lt he he'
  exact ⟨ε, hε, fun f g hfg ↦ h.homotopicRel fun y ↦ hεW _ _ (hfg y)⟩

end LocallyEquiconnectedSpace

namespace IsEquiconnecting

variable {W : Set (X × X)} {l : X × X → I → X}

/-- **Connecting paths between close points stay close to their endpoint.** Let `l` be an
equiconnecting map of a compact space `X` on `W`, and `e : X → F` a continuous injective map into
a metric space. For every `ε > 0` there is `δ > 0` such that, whenever
`dist (e a) (e b) < δ`, the pair `(a, b)` lies in `W` and
`dist (e (l (a, b) t)) (e b) < ε` for every time `t`. -/
theorem exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt [CompactSpace X] [MetricSpace F]
    (h : IsEquiconnecting W l) {e : X → F} (he : Continuous e) (he' : Injective e) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b, dist (e a) (e b) < δ → (a, b) ∈ W ∧ ∀ t, dist (e (l (a, b) t)) (e b) < ε := by
  have hc : ContinuousOn (fun q : (X × X) × I ↦ dist (e (uncurry l q)) (e q.1.2)) (W ×ˢ univ) :=
    continuous_dist.comp_continuousOn ((he.comp_continuousOn h.continuousOn).prodMk (by fun_prop))
  have hO := hc.isOpen_inter_preimage (h.isOpen.prod isOpen_univ) (isOpen_Iio (a := ε))
  set U := W ∩ {p : X × X | ∀ t, dist (e (l p t)) (e p.2) < ε}
  have hU : IsOpen U := by
    convert h.isOpen.inter (isOpen_forall_prodMk_mem continuous_id hO) using 1
    ext p
    simp +contextual [U, iff_def]
  have hdiag : diagonal X ⊆ U := by
    rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    exact ⟨h.mk_self_mem x, fun t ↦ by simpa [h.apply_self] using hε⟩
  obtain ⟨δ, hδ, hδU⟩ :=
    exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet (hU.mem_nhdsSet.2 hdiag) he he'
  exact ⟨δ, hδ, fun a b hab ↦ hδU a b hab⟩

end IsEquiconnecting

end TauCeti

end
