/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

/-!
# What a box chart reads on its factors and its box

Let `B` be a box chart at a critical point `c` of `f` (`SymplecticGeometry.NegGradientBoxChart`).
This file names the conditions under which `B` reads, in its closed box of a given radius, the
stable and unstable sets of `c` and the negative gradient flow: the box charts that later files
work with are asked to satisfy them.

## Main declarations

* `SymplecticGeometry.NegGradientBoxChart.addL_zero_left_mem_target` and
  `SymplecticGeometry.NegGradientBoxChart.addL_zero_right_mem_target`: if `B.addL` maps the box of
  radius `r` into the target of the chart, it maps there the points of either factor of norm at
  most `r`.
* `SymplecticGeometry.NegGradientBoxChart.StableSetOnFactor` and
  `SymplecticGeometry.NegGradientBoxChart.UnstableSetOnFactor`: the points of the box of a given
  radius whose reading lies in the stable, resp. unstable, set of `c` lie on the stable, resp.
  unstable, factor; this holds in every smaller box (`NegGradientBoxChart.StableSetOnFactor.mono`,
  `NegGradientBoxChart.UnstableSetOnFactor.mono`), and in a box that the chart sends into a set
  on which it reads the stable set in the range of `P`, resp. the unstable set in its kernel
  (`NegGradientBoxChart.stableSetOnFactor_of_mapsTo`,
  `NegGradientBoxChart.unstableSetOnFactor_of_mapsTo`).
* `SymplecticGeometry.NegGradientBoxChart.StableFactorInStableSet` and
  `SymplecticGeometry.NegGradientBoxChart.UnstableFactorInUnstableSet`: the converse conditions,
  that the chart reads the stable, resp. unstable, factor of the box of a given radius into the
  stable, resp. unstable, set of `c`.
* `SymplecticGeometry.NegGradientBoxChart.ReadsFlowOn`: a map on the product of the two factors
  reads the negative gradient flow forward on the box of a given radius, along the orbits that
  stay in it; it does so in every smaller box (`NegGradientBoxChart.ReadsFlowOn.mono`).
* `SymplecticGeometry.NegGradientBoxChart.ReadsInvariantSets`: box charts `B` at `c` and `B'` at
  `c'` read the unstable set of `c` in the kernel of `B.P` and the stable set of `c'` in the range
  of `B'.P`, on closed balls in the targets of their charts; on a box that the chart sends into
  such a ball, this gives the four conditions above
  (`NegGradientBoxChart.ReadsInvariantSets.unstableSetOnFactor` and its three companions).

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Metric Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

section RiemannianBundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- If `B.addL` maps the box of radius `r` into the target of the chart `B.q`, it maps there each
point `(0, y)` of the unstable factor with `‖y‖ ≤ r`. -/
theorem addL_zero_left_mem_target {r : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      B.q.target)
    {y : B.unstable} (hy : ‖y‖ ≤ r) : B.addL (0, y) ∈ B.q.target :=
  hread (Prod.zero_mk_mem_closedBall_prod_iff.2 hy)

/-- If `B.addL` maps the box of radius `r` into the target of the chart `B.q`, it maps there each
point `(x, 0)` of the stable factor with `‖x‖ ≤ r`. -/
theorem addL_zero_right_mem_target {r : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      B.q.target)
    {x : B.stable} (hx : ‖x‖ ≤ r) : B.addL (x, 0) ∈ B.q.target :=
  hread (Prod.mk_zero_mem_closedBall_prod_iff.2 hx)

/-- The box chart `B` **reads the stable set of `c` on its stable factor** in its box of radius
`r`: every point `y` of the closed box of radius `r` whose reading `B.read y` lies in the stable
set of `c` has unstable coordinate `y.2 = 0`. -/
def StableSetOnFactor (r : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
    B.read y ∈ (negGradientFlow g hf).stableSet c → y.2 = 0

/-- The box chart `B` **reads the unstable set of `c` on its unstable factor** in its box of
radius `r`: every point `y` of the closed box of radius `r` whose reading `B.read y` lies in the
unstable set of `c` has stable coordinate `y.1 = 0`. -/
def UnstableSetOnFactor (r : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
    B.read y ∈ (negGradientFlow g hf).unstableSet c → y.1 = 0

theorem stableSetOnFactor_def (r : ℝ) :
    B.StableSetOnFactor r ↔ ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      B.read y ∈ (negGradientFlow g hf).stableSet c → y.2 = 0 :=
  Iff.rfl

theorem unstableSetOnFactor_def (r : ℝ) :
    B.UnstableSetOnFactor r ↔ ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      B.read y ∈ (negGradientFlow g hf).unstableSet c → y.1 = 0 :=
  Iff.rfl

variable {B} in
/-- If `B` reads the stable set of `c` on its stable factor in its box of radius `r`, it does so in
its box of every radius `r' ≤ r`. -/
theorem StableSetOnFactor.mono {r r' : ℝ} (h : B.StableSetOnFactor r) (hr : r' ≤ r) :
    B.StableSetOnFactor r' := fun y hy ↦
  h y (closedBall_prod_closedBall_subset_of_le hr hy)

variable {B} in
/-- If `B` reads the unstable set of `c` on its unstable factor in its box of radius `r`, it does
so in its box of every radius `r' ≤ r`. -/
theorem UnstableSetOnFactor.mono {r r' : ℝ} (h : B.UnstableSetOnFactor r) (hr : r' ≤ r) :
    B.UnstableSetOnFactor r' := fun y hy ↦
  h y (closedBall_prod_closedBall_subset_of_le hr hy)

/-- The box chart `B` **reads its stable factor into the stable set of `c`** up to radius `r`:
for every `x` in the stable factor with `‖x‖ ≤ r`, the reading `B.read (x, 0)` lies in the stable
set of `c`. This is the converse of `NegGradientBoxChart.StableSetOnFactor` on the box of
radius `r`. -/
def StableFactorInStableSet (r : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : B.stable) r, B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c

/-- The box chart `B` **reads its unstable factor into the unstable set of `c`** up to radius `r`:
for every `y` in the unstable factor with `‖y‖ ≤ r`, the reading `B.read (0, y)` lies in the
unstable set of `c`. This is the converse of `NegGradientBoxChart.UnstableSetOnFactor` on the box
of radius `r`. -/
def UnstableFactorInUnstableSet (r : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : B.unstable) r, B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c

theorem stableFactorInStableSet_def (r : ℝ) :
    B.StableFactorInStableSet r ↔
      ∀ x ∈ closedBall (0 : B.stable) r, B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c :=
  Iff.rfl

theorem unstableFactorInUnstableSet_def (r : ℝ) :
    B.UnstableFactorInUnstableSet r ↔
      ∀ y ∈ closedBall (0 : B.unstable) r, B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c :=
  Iff.rfl

variable {B} in
/-- If `B` reads its stable factor into the stable set of `c` up to radius `r`, the reading
`B.read (x, 0)` of every `x` with `‖x‖ ≤ r` lies in the stable set of `c`. -/
theorem StableFactorInStableSet.read_mem {r : ℝ} (h : B.StableFactorInStableSet r)
    {x : B.stable} (hx : x ∈ closedBall (0 : B.stable) r) :
    B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c :=
  (B.stableFactorInStableSet_def r).1 h x hx

variable {B} in
/-- If `B` reads its unstable factor into the unstable set of `c` up to radius `r`, the reading
`B.read (0, y)` of every `y` with `‖y‖ ≤ r` lies in the unstable set of `c`. -/
theorem UnstableFactorInUnstableSet.read_mem {r : ℝ} (h : B.UnstableFactorInUnstableSet r)
    {y : B.unstable} (hy : y ∈ closedBall (0 : B.unstable) r) :
    B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c :=
  (B.unstableFactorInUnstableSet_def r).1 h y hy

variable {B} in
/-- If `B` reads its stable factor into the stable set of `c` up to radius `r`, it does so up to
every radius `r' ≤ r`. -/
theorem StableFactorInStableSet.mono {r r' : ℝ} (h : B.StableFactorInStableSet r) (hr : r' ≤ r) :
    B.StableFactorInStableSet r' := fun _ hx ↦
  h.read_mem (closedBall_subset_closedBall hr hx)

variable {B} in
/-- If `B` reads its unstable factor into the unstable set of `c` up to radius `r`, it does so up
to every radius `r' ≤ r`. -/
theorem UnstableFactorInUnstableSet.mono {r r' : ℝ} (h : B.UnstableFactorInUnstableSet r)
    (hr : r' ≤ r) : B.UnstableFactorInUnstableSet r' := fun _ hy ↦
  h.read_mem (closedBall_subset_closedBall hr hy)

/-- A map `Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` **reads the negative gradient flow `φ` forward on the box of
radius `ρ`** of the box chart `B` if, for every `t ≥ 0` and every `y` whose orbit under `Ψ` stays
in the closed box of radius `ρ` over `[0, t]`, `φ t (B.read y) = B.read (Ψ t y)`. Times `t < 0`
are left out: for them `[0, t]` is empty, and the condition on the orbit would be void. -/
def ReadsFlowOn (ρ : ℝ) (Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable) : Prop :=
  ∀ t y, 0 ≤ t →
    (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) →
      negGradientFlow g hf t (B.read y) = B.read (Ψ t y)

theorem readsFlowOn_def (ρ : ℝ) (Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable) :
    B.ReadsFlowOn ρ Ψ ↔ ∀ t y, 0 ≤ t →
      (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) →
        negGradientFlow g hf t (B.read y) = B.read (Ψ t y) :=
  Iff.rfl

variable {B} in
/-- If `Ψ` reads the flow forward on the box of radius `ρ`, then the flow for a time `t ≥ 0` sends
the reading of a point `y`, whose orbit under `Ψ` stays in that box over `[0, t]`, to the reading
of `Ψ t y`. -/
theorem ReadsFlowOn.negGradientFlow_read_eq {ρ : ℝ}
    {Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable} (h : B.ReadsFlowOn ρ Ψ) {t : ℝ}
    {y : B.stable × B.unstable} (ht : 0 ≤ t)
    (hy : ∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) :
    negGradientFlow g hf t (B.read y) = B.read (Ψ t y) :=
  h t y ht hy

variable {B} in
/-- If `Ψ` reads the flow forward on the box of radius `ρ`, it does so on the box of every radius
`ρ' ≤ ρ`: the reading is asked only along orbits that stay in the smaller box. -/
theorem ReadsFlowOn.mono {ρ ρ' : ℝ} {Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable}
    (h : B.ReadsFlowOn ρ Ψ) (hρ : ρ' ≤ ρ) : B.ReadsFlowOn ρ' Ψ := fun t y ht hy ↦
  h t y ht fun u hu ↦ closedBall_prod_closedBall_subset_of_le hρ (hy u hu)

/-- **The stable set on the stable factor, from the chart.** If every point `w` of a set `s`
with `B.q.symm w` in the stable set of `c` lies in the range of `P`, and `B.addL` maps the box of
radius `r` into `s`, then `B` reads the stable set of `c` on its stable factor in its box of
radius `r`. -/
theorem stableSetOnFactor_of_mapsTo {s : Set E} {r : ℝ}
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r) s)
    (hS : ∀ w ∈ s, B.q.symm w ∈ (negGradientFlow g hf).stableSet c → w ∈ range B.P) :
    B.StableSetOnFactor r := fun y hy hs ↦
  (B.addL_mem_range_iff y).1 (hS _ (hr hy) (by rwa [← read_def]))

/-- **The unstable set on the unstable factor, from the chart.** If `P` vanishes at every point
`w` of a set `s` with `B.q.symm w` in the unstable set of `c`, and `B.addL` maps the box of radius
`r` into `s`, then `B` reads the unstable set of `c` on its unstable factor in its box of radius
`r`. -/
theorem unstableSetOnFactor_of_mapsTo {s : Set E} {r : ℝ}
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r) s)
    (hU : ∀ w ∈ s, B.q.symm w ∈ (negGradientFlow g hf).unstableSet c → B.P w = 0) :
    B.UnstableSetOnFactor r := fun y hy hu ↦
  (B.P_addL_eq_zero_iff y).1 (hU _ (hr hy) (by rwa [← read_def]))

variable {B} in
/-- If `B` reads the stable set of `c` on its stable factor in its box of radius `r`, a point of
that box whose reading lies in the stable set has unstable coordinate `0`. -/
theorem StableSetOnFactor.snd_eq_zero {r : ℝ} (h : B.StableSetOnFactor r)
    {y : B.stable × B.unstable}
    (hy : y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
    (hs : B.read y ∈ (negGradientFlow g hf).stableSet c) : y.2 = 0 :=
  (B.stableSetOnFactor_def r).1 h y hy hs

variable {B} in
/-- If `B` reads the unstable set of `c` on its unstable factor in its box of radius `r`, a point
of that box whose reading lies in the unstable set has stable coordinate `0`. -/
theorem UnstableSetOnFactor.fst_eq_zero {r : ℝ} (h : B.UnstableSetOnFactor r)
    {y : B.stable × B.unstable}
    (hy : y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
    (hu : B.read y ∈ (negGradientFlow g hf).unstableSet c) : y.1 = 0 :=
  (B.unstableSetOnFactor_def r).1 h y hy hu

end RiemannianBundle

end NegGradientBoxChart

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c c' : M}

/-- **Box charts that read the invariant sets on balls.** For box charts `B` at `c` and `B'` at
`c'` and radii `ρ`, `ρ'`: the closed ball of radius `ρ` lies in the target of `B.q`, and a point
`w` of it is read from the unstable set of `c` exactly when `B.P w = 0`; the closed ball of
radius `ρ'` lies in the target of `B'.q`, and a point `w` of it is read from the stable set of
`c'` exactly when `w ∈ range B'.P`.

These are the hypotheses on the charts of the transition from box `c` to box `c'` in
`SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow` and the theorems
built on it. -/
structure ReadsInvariantSets (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c')
    (ρ ρ' : ℝ) : Prop where
  closedBall_ρ_subset : closedBall (0 : E) ρ ⊆ B.q.target
  mem_unstableSet_iff : ∀ w ∈ closedBall (0 : E) ρ,
    (B.q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) c ↔ B.P w = 0)
  closedBall_ρ'_subset : closedBall (0 : E) ρ' ⊆ B'.q.target
  mem_stableSet_iff : ∀ w ∈ closedBall (0 : E) ρ',
    (B'.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c' ↔ w ∈ range B'.P)

namespace ReadsInvariantSets

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {B : NegGradientBoxChart g hf c}
  {B' : NegGradientBoxChart g hf c'} {ρ ρ' r : ℝ}

/-- If `B` reads the unstable set of `c` on the ball of radius `ρ`, and `B.addL` maps the box of
radius `r` into that ball, then `B` reads the unstable set of `c` on its unstable factor in that
box. -/
theorem unstableSetOnFactor (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      (closedBall (0 : E) ρ)) :
    B.UnstableSetOnFactor r :=
  B.unstableSetOnFactor_of_mapsTo hr fun w hw ↦ (hB.mem_unstableSet_iff w hw).1

/-- If `B'` reads the stable set of `c'` on the ball of radius `ρ'`, and `B'.addL` maps the box
of radius `r` into that ball, then `B'` reads the stable set of `c'` on its stable factor in that
box. -/
theorem stableSetOnFactor (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B'.addL (closedBall (0 : B'.stable) r ×ˢ closedBall (0 : B'.unstable) r)
      (closedBall (0 : E) ρ')) :
    B'.StableSetOnFactor r :=
  B'.stableSetOnFactor_of_mapsTo hr fun w hw ↦ (hB.mem_stableSet_iff w hw).1

/-- If `B` reads the unstable set of `c` on the ball of radius `ρ`, and `B.addL` maps the box of
radius `r` into that ball, then `B` reads the unstable factor of that box into the unstable set of
`c`. -/
theorem unstableFactorInUnstableSet (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      (closedBall (0 : E) ρ)) :
    B.UnstableFactorInUnstableSet r := (B.unstableFactorInUnstableSet_def r).2 fun y hy ↦ by
  rw [read_def]
  exact (hB.mem_unstableSet_iff _ (hr (Prod.zero_mk_mem_closedBall_prod_iff.2
    (mem_closedBall_zero_iff.1 hy)))).2 ((B.P_addL_eq_zero_iff _).2 rfl)

/-- If `B'` reads the stable set of `c'` on the ball of radius `ρ'`, and `B'.addL` maps the box
of radius `r` into that ball, then `B'` reads the stable factor of that box into the stable set
of `c'`. -/
theorem stableFactorInStableSet (hB : B.ReadsInvariantSets B' ρ ρ')
    (hr : MapsTo B'.addL (closedBall (0 : B'.stable) r ×ˢ closedBall (0 : B'.unstable) r)
      (closedBall (0 : E) ρ')) :
    B'.StableFactorInStableSet r := (B'.stableFactorInStableSet_def r).2 fun x hx ↦ by
  rw [read_def]
  exact (hB.mem_stableSet_iff _ (hr (Prod.mk_zero_mem_closedBall_prod_iff.2
    (mem_closedBall_zero_iff.1 hx)))).2 ((B'.addL_mem_range_iff _).2 rfl)

end ReadsInvariantSets

end NegGradientBoxChart

end SymplecticGeometry

end
