/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic

/-!
# Exit graphs along a parametrization of chains

The induction over the boxes that builds the gluing through several boxes of
`SymplecticGeometry.BoxChainData` carries, along with a parametrization `P` of chains through
the first `k + 1` boxes (`SymplecticGeometry.BoxChainData.IsParamChart`,
`ParamChainChart/Basic.lean`), exit graphs of the last box along `P`: the last exit point of each
value of `P` is read in box `k` from a point of the graph of an exit map of box `k`
(`SymplecticGeometry.IsBoxExitGraphs`), over a member map with values in a compact set. This
file defines that hypothesis and proves its basic properties.

## Main definitions

* `SymplecticGeometry.BoxChainData.HasChainExitGraphs`: exit graphs of the last box along a
  parametrization of chains, with the member maps they are taken over.

## Main results

* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.updateBox`: the hypothesis survives an
  update of the radii and the transition time of a later box.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono`: exit graphs over a set of slices
  `S` are exit graphs over any `S₀ ⊆ S`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mono_cube`: exit graphs over the cube
  `[0, a] ^ (k + 1)` are exit graphs over any smaller cube.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mapsTo_closedBall`: over a cube of side
  at most `e ^ (-T₀)`, the exit graphs stay in the closed box.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.snd_last_eq_read_zero`: when the last box
  parameter vanishes, the last exit point of `P (τ, y, v)` is the point read from `(0, v)`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.mapsTo_closedBall_of_le_exp`: at a
  parameter whose last box parameter is at most `e ^ (-T₀)`, the exit graph stays in the closed
  box.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.readUnstable_snd_last`: when the chart of
  box `k` reads its closed box and the exit graphs stay in it, the last exit point of
  `P (τ, y, v)` has unstable coordinate `v` in box `k`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.readUnstable_snd_last_of_le_exp`: the
  same with no hypothesis on the exit graphs, when the last box parameter is at most
  `e ^ (-T₀)`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_mapsTo`:
  so, over a set of parameters where the exit graphs stay in the closed box, a value of `P` whose
  last exit point is near the point read from `(0, z)` has `v` near `z`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_mem_nhds_norm_sub_lt`: the same over
  the whole cube, when the exit graphs stay in the closed box there.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp`:
  the same with no hypothesis on the exit graphs, when the last box parameter is at most
  `e ^ (-T₀)`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_norm_le`: for every
  `ρ > 0`, the exit graphs have norm at most `ρ` once the last box parameter is small enough,
  since they become flat as it tends to `0`, uniformly over the compact set of members.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem`: conversely,
  when the last box parameter is small and `v` is near `z`, the last exit point of `P (τ, y, v)`
  is near the point read from `(0, z)`: the exit graphs are small by the previous lemma, and the
  reading of box `k` is continuous on its closed box.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Metric Set
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Exit graphs along a parametrization of chains.** Over the cube
`K = [0, a] ^ (k + 1) × S × closedBall 0 (r k)` of a parametrization `P` of chains through the
first `k + 1` boxes, the last exit of the chain `P (τ, y, v)` is read in box `k` from
`(h (m (τ, y)) (τ k) v, v)`, where the member map `m` is continuous on `[0, a] ^ (k + 1) × S`
with values in a compact set `A` over which the maps `h` are exit graphs of box `k`
(`SymplecticGeometry.IsBoxExitGraphs`) for the discs `γ` and the bound `T₀ ≥ 0`, and where the
member map `μ` on chains gives back `m (τ, y)` on `P (τ, y, v)`. -/
structure HasChainExitGraphs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ)
    (a : ℝ) (S : Set Y)
    (P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)) (A : Set X)
    (m : (Fin (k + 1) → ℝ) × Y → X) (μ : Chains M (k + 1) → X)
    (γ : X → (D.B k).unstable → (D.B k).stable) (h : X → ℝ → (D.B k).unstable → (D.B k).stable)
    (T₀ : ℝ) : Prop where
  isCompact : IsCompact A
  nonneg : 0 ≤ T₀
  isBoxExitGraphs : IsBoxExitGraphs (D.Φ k) (D.r k) (D.ρ₀ k) T₀ γ A h
  continuousOn : ContinuousOn m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S)
  mapsTo : MapsTo m ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S) A
  read_exit : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
      ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (h (m (τ, y)) (τ (Fin.last k)) v, v)
  apply_eq : ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
    ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), μ (P (τ, y, v)) = m (τ, y)

variable {D} in
/-- Exit graphs along a parametrization of chains through the first `k + 1` boxes
(`BoxChainData.HasChainExitGraphs`) are still exit graphs after the entrance radius, the radius
and the transition time of a later box `j > k` are updated. -/
theorem HasChainExitGraphs.updateBox {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {j : ℕ} (hkj : k < j)
    (ρ r T : ℝ) :
    (D.updateBox j ρ r T).HasChainExitGraphs k a S P A m μ γ h T₀ := by
  have hr : (D.updateBox j ρ r T).r k = D.r k := D.r_updateBox_of_ne hkj.ne _ _ _
  have hρ : (D.updateBox j ρ r T).ρ₀ k = D.ρ₀ k := D.ρ₀_updateBox_of_ne hkj.ne _ _ _
  exact
    { isCompact := hE.isCompact
      nonneg := hE.nonneg
      isBoxExitGraphs := hr ▸ hρ ▸ hE.isBoxExitGraphs
      continuousOn := hE.continuousOn
      mapsTo := hE.mapsTo
      read_exit := hr ▸ hE.read_exit
      apply_eq := hr ▸ hE.apply_eq }

variable {D} in
/-- Exit graphs along a parametrization of chains over the set of slices `S`
(`BoxChainData.HasChainExitGraphs`) are exit graphs along it over any `S₀ ⊆ S`, with the same
compact set, member maps, discs, graphs and bound. -/
theorem HasChainExitGraphs.mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {S₀ : Set Y} (hS : S₀ ⊆ S) :
    D.HasChainExitGraphs k a S₀ P A m μ γ h T₀ where
  isCompact := hE.isCompact
  nonneg := hE.nonneg
  isBoxExitGraphs := hE.isBoxExitGraphs
  continuousOn := hE.continuousOn.mono (prod_mono subset_rfl hS)
  mapsTo := hE.mapsTo.mono_left (prod_mono subset_rfl hS)
  read_exit := fun τ hτ y hy ↦ hE.read_exit τ hτ y (hS hy)
  apply_eq := fun τ hτ y hy ↦ hE.apply_eq τ hτ y (hS hy)

variable {D} in
/-- Exit graphs along a parametrization of chains over the cube `[0, a] ^ (k + 1)`
(`BoxChainData.HasChainExitGraphs`) are exit graphs along it over any smaller cube
`[0, a₁] ^ (k + 1)` with `a₁ ≤ a`, with the same compact set, member maps, discs, graphs and
bound. -/
theorem HasChainExitGraphs.mono_cube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {a : ℝ} {S : Set Y} {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)}
    {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {a₁ : ℝ} (ha : a₁ ≤ a) :
    D.HasChainExitGraphs k a₁ S P A m μ γ h T₀ :=
  have hsub : (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a₁) ⊆ univ.pi fun _ ↦ Icc 0 a :=
    pi_mono fun _ _ ↦ Icc_subset_Icc_right ha
  { isCompact := hE.isCompact
    nonneg := hE.nonneg
    isBoxExitGraphs := hE.isBoxExitGraphs
    continuousOn := hE.continuousOn.mono (prod_mono hsub subset_rfl)
    mapsTo := hE.mapsTo.mono_left (prod_mono hsub subset_rfl)
    read_exit := fun τ hτ ↦ hE.read_exit τ (hsub hτ)
    apply_eq := fun τ hτ ↦ hE.apply_eq τ (hsub hτ) }

variable {D} in
/-- Along a parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`) over
a cube `[0, a] ^ (k + 1)` with `a ≤ e ^ (-T₀)`, the exit graphs of box `k` over `A` at the
parameters of `[0, a]` map the closed ball of radius `r k` of the unstable subspace into that of
the stable subspace (`SymplecticGeometry.IsBoxExitGraphs.mapsTo_closedBall`). -/
theorem HasChainExitGraphs.mapsTo_closedBall {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) (ha : a ≤ Real.exp (-T₀)) :
    ∀ p ∈ A, ∀ t ∈ Icc 0 a, MapsTo (h p t) (closedBall 0 (D.r k)) (closedBall 0 (D.r k)) :=
  fun _ hp _ ht ↦ hE.isBoxExitGraphs.mapsTo_closedBall hE.nonneg ⟨ht.1, ht.2.trans ha⟩ hp

variable {D} in
/-- **The last exit at a broken last box.** Along a parametrization of chains with exit graphs
(`BoxChainData.HasChainExitGraphs`), if `τ ∈ [0, a] ^ (k + 1)` has last box parameter
`τ k = 0`, then the chain `P (τ, y, v)` leaves box `k` at the point read from `(0, v)`: the exit
graphs vanish at the parameter `0`. -/
theorem HasChainExitGraphs.snd_last_eq_read_zero {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {τ : Fin (k + 1) → ℝ}
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hb : τ (Fin.last k) = 0) {y : Y} (hy : y ∈ S)
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) :
    ((P (τ, y, v)).2.2 (Fin.last k)).2 = (D.B k).read (0, v) := by
  rw [hE.read_exit τ hτ y hy v hv, hb, hE.isBoxExitGraphs.apply_zero (hE.mapsTo ⟨hτ, hy⟩) hv]

variable {D} in
/-- Along a parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), if
`τ ∈ [0, a] ^ (k + 1)` has last box parameter `τ k ≤ e ^ (-T₀)` and `y ∈ S`, then the exit graph
`h (m (τ, y)) (τ k)` of box `k` maps the closed ball of radius `r k` of the unstable subspace into
that of the stable subspace (`SymplecticGeometry.IsBoxExitGraphs.mapsTo_closedBall`). -/
theorem HasChainExitGraphs.mapsTo_closedBall_of_le_exp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {τ : Fin (k + 1) → ℝ}
    (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y}
    (hy : y ∈ S) :
    MapsTo (h (m (τ, y)) (τ (Fin.last k))) (closedBall 0 (D.r k)) (closedBall 0 (D.r k)) :=
  hE.isBoxExitGraphs.mapsTo_closedBall hE.nonneg ⟨(hτ _ (mem_univ _)).1, hτT⟩
    (hE.mapsTo ⟨hτ, hy⟩)

variable {D} in
/-- **The unstable coordinate of the last exit.** Along a parametrization of chains with exit
graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of
radius `r k`, let `τ ∈ [0, a] ^ (k + 1)` and `y ∈ S`, and let the exit graph `h (m (τ, y)) (τ k)`
of box `k` map the closed ball of radius `r k` of the unstable subspace into that of the stable
subspace. Then for `‖v‖ ≤ r k`, the last exit point of `P (τ, y, v)` has unstable coordinate `v`
in box `k`. -/
theorem HasChainExitGraphs.readUnstable_snd_last {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a) {y : Y} (hy : y ∈ S)
    (hhr : MapsTo (h (m (τ, y)) (τ (Fin.last k))) (closedBall 0 (D.r k)) (closedBall 0 (D.r k)))
    {v : (D.B k).unstable} (hv : v ∈ closedBall 0 (D.r k)) :
    (D.B k).readUnstable ((P (τ, y, v)).2.2 (Fin.last k)).2 = v := by
  rw [hE.read_exit τ hτ y hy v hv, (D.B k).readUnstable_read (hread ⟨hhr hv, hv⟩)]

variable {D} in
/-- **The unstable coordinate of the last exit**, at a small last box parameter. Along a
parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of
box `k` read its closed box of radius `r k`, and let `τ ∈ [0, a] ^ (k + 1)` have last box
parameter `τ k ≤ e ^ (-T₀)` and `y ∈ S`. Then for `‖v‖ ≤ r k`, the last exit point of
`P (τ, y, v)` has unstable coordinate `v` in box `k`. -/
theorem HasChainExitGraphs.readUnstable_snd_last_of_le_exp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {τ : Fin (k + 1) → ℝ} (hτ : τ ∈ univ.pi fun _ ↦ Icc 0 a)
    (hτT : τ (Fin.last k) ≤ Real.exp (-T₀)) {y : Y} (hy : y ∈ S) {v : (D.B k).unstable}
    (hv : v ∈ closedBall 0 (D.r k)) :
    (D.B k).readUnstable ((P (τ, y, v)).2.2 (Fin.last k)).2 = v :=
  hE.readUnstable_snd_last hread hτ hy (hE.mapsTo_closedBall_of_le_exp hτ hτT hy) hv

variable {D} in
/-- **The unstable coordinate of the last exit is read near the broken chain.** Along a
parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of
box `k` read its closed box of radius `r k`, let `T ⊆ [0, a] ^ (k + 1)` be a set of parameters
such that the exit graph `h (m (τ, y)) (τ k)` maps the closed ball of radius `r k` of the
unstable subspace into that of the stable subspace for `τ ∈ T` and `y ∈ S`, and let
`‖z‖ ≤ r k` and `ε > 0`. Then some neighbourhood of the point that box `k` reads from `(0, z)`
contains the last exit point of `P (τ, y, v)`, for `τ ∈ T`, `y ∈ S` and `‖v‖ ≤ r k`, only when
`‖v - z‖ < ε`. -/
theorem HasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_mapsTo {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {T : Set (Fin (k + 1) → ℝ)} (hT : T ⊆ univ.pi fun _ ↦ Icc 0 a)
    (hhr : ∀ τ ∈ T, ∀ y ∈ S,
      MapsTo (h (m (τ, y)) (τ (Fin.last k))) (closedBall 0 (D.r k)) (closedBall 0 (D.r k)))
    {z : (D.B k).unstable} (hz : z ∈ closedBall 0 (D.r k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds ((D.B k).read (0, z)), ∀ τ ∈ T, ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ U →
        ‖v - z‖ < ε := by
  have hz0 : (D.B k).addL (0, z) ∈ (D.B k).q.target :=
    hread ⟨mem_closedBall_self ((norm_nonneg z).trans (mem_closedBall_zero_iff.1 hz)), hz⟩
  have hc : ContinuousAt (D.B k).readUnstable ((D.B k).read (0, z)) :=
    (D.B k).continuousOn_readUnstable.continuousAt
      ((D.B k).q.open_source.mem_nhds ((D.B k).read_mem_source hz0))
  refine ⟨_, hc.preimage_mem_nhds (ball_mem_nhds _ hε), fun τ hτ y hy v hv hU ↦ ?_⟩
  rw [mem_preimage, hE.readUnstable_snd_last hread (hT hτ) hy (hhr τ hτ y hy) hv,
    (D.B k).readUnstable_read hz0, mem_ball, dist_eq_norm] at hU
  exact hU

variable {D} in
/-- **The unstable coordinate of the last exit is read near the broken chain**, over the whole
cube. Along a parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), let
the chart of box `k` read its closed box of radius `r k`, let the exit graphs of box `k` over `A`
at the parameters of `[0, a]` map the closed ball of radius `r k` of the unstable subspace into
that of the stable subspace, and let `‖z‖ ≤ r k` and `ε > 0`. Then some neighbourhood of the
point that box `k` reads from `(0, z)` contains the last exit point of `P (τ, y, v)`, for
`τ ∈ [0, a] ^ (k + 1)`, `y ∈ S` and `‖v‖ ≤ r k`, only when `‖v - z‖ < ε`. -/
theorem HasChainExitGraphs.exists_mem_nhds_norm_sub_lt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hhr : ∀ p ∈ A, ∀ t ∈ Icc 0 a, MapsTo (h p t) (closedBall 0 (D.r k)) (closedBall 0 (D.r k)))
    {z : (D.B k).unstable} (hz : z ∈ closedBall 0 (D.r k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds ((D.B k).read (0, z)), ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), ∀ y ∈ S,
      ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ U →
        ‖v - z‖ < ε :=
  hE.exists_mem_nhds_norm_sub_lt_of_mapsTo hread subset_rfl
    (fun _ hτ _ hy ↦ hhr _ (hE.mapsTo ⟨hτ, hy⟩) _ (hτ _ (mem_univ _))) hz hε

variable {D} in
/-- **The unstable coordinate of the last exit is read near the broken chain**, with no
hypothesis on the exit graphs. Along a parametrization of chains with exit graphs
(`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of radius
`r k`, and let `‖z‖ ≤ r k` and `ε > 0`. Then some neighbourhood of the point that box `k` reads
from `(0, z)` contains the last exit point of `P (τ, y, v)`, for `τ ∈ [0, a] ^ (k + 1)` with last
box parameter `τ k ≤ e ^ (-T₀)`, `y ∈ S` and `‖v‖ ≤ r k`, only when `‖v - z‖ < ε`. -/
theorem HasChainExitGraphs.exists_mem_nhds_norm_sub_lt_of_le_exp {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {z : (D.B k).unstable} (hz : z ∈ closedBall 0 (D.r k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds ((D.B k).read (0, z)), ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a),
      τ (Fin.last k) ≤ Real.exp (-T₀) → ∀ y ∈ S,
        ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k), ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ U →
          ‖v - z‖ < ε := by
  obtain ⟨U, hU, hUv⟩ := hE.exists_mem_nhds_norm_sub_lt_of_mapsTo hread
    (T := (univ.pi fun _ ↦ Icc 0 a) ∩ {τ | τ (Fin.last k) ≤ Real.exp (-T₀)}) inter_subset_left
    (fun τ hτ y hy ↦ hE.mapsTo_closedBall_of_le_exp hτ.1 hτ.2 hy) hz hε
  exact ⟨U, hU, fun τ hτ hτT ↦ hUv τ ⟨hτ, hτT⟩⟩

variable {D} in
/-- **The exit graphs are uniformly small for a small last box parameter.** Along a
parametrization of chains with exit graphs (`BoxChainData.HasChainExitGraphs`), for every
`ρ > 0` there is `δ > 0` such that for every `τ ∈ [0, a] ^ (k + 1)` with last box parameter
`τ k < δ`, every `y ∈ S` and every `‖v‖ ≤ r k`, the stable part `h (m (τ, y)) (τ k) v` of the exit
point has norm at most `ρ`: the exit graphs become flat as the last box parameter tends to `0`,
uniformly over the compact set of members. -/
theorem HasChainExitGraphs.exists_forall_norm_le {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
      ∀ y ∈ S, ∀ v ∈ closedBall (0 : (D.B k).unstable) (D.r k),
        ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ ρ := by
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hE.isBoxExitGraphs.eventuallyFlatOn.eventually_norm_le hρ)
  exact ⟨δ, hδ, fun τ hτ hτδ y hy v hv ↦
    hδs ⟨(hτ _ (mem_univ _)).1, hτδ⟩ _ (hE.mapsTo ⟨hτ, hy⟩) v hv⟩

variable {D} in
/-- **The last exit stays near the broken chain.** Along a parametrization of chains with exit
graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of
radius `r k`, let `‖z₀‖ < r k`, and let `U` be a neighbourhood of the point that box `k` reads
from `(0, z₀)`. Then there are `ε > 0` and `δ > 0` such that for `τ ∈ [0, a] ^ (k + 1)` with last
box parameter `τ k < δ`, `y ∈ S` and `‖v - z₀‖ ≤ ε`, the last exit point of `P (τ, y, v)` lies
in `U`. -/
theorem HasChainExitGraphs.exists_forall_snd_last_mem {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k) {U : Set M}
    (hU : U ∈ nhds ((D.B k).read (0, z₀))) :
    ∃ ε > 0, ∃ δ > 0, ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
      ∀ y ∈ S, ∀ v : (D.B k).unstable, ‖v - z₀‖ ≤ ε →
        ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ U := by
  have hr : 0 < D.r k := (norm_nonneg _).trans_lt hz₀
  -- The reading of box `k` is continuous at `(0, z₀)`, an interior point of its closed box.
  have hc : ContinuousAt (D.B k).read (0, z₀) :=
    ((D.B k).continuousOn_read hread).continuousAt (prod_mem_nhds (closedBall_mem_nhds _ hr)
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz₀)))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hU)
  -- The exit graphs have norm at most `η / 2` once the last box parameter is below `δ`.
  obtain ⟨δ, hδ, hδh⟩ := hE.exists_forall_norm_le (half_pos hη)
  refine ⟨min (η / 2) ((D.r k - ‖z₀‖) / 2), lt_min (half_pos hη) (half_pos (sub_pos.2 hz₀)), δ,
    hδ, fun τ hτ hτδ y hy v hv ↦ ?_⟩
  have hv₁ : ‖v - z₀‖ ≤ η / 2 := hv.trans (min_le_left _ _)
  have hv₂ : ‖v - z₀‖ ≤ (D.r k - ‖z₀‖) / 2 := hv.trans (min_le_right _ _)
  have hvr : v ∈ closedBall 0 (D.r k) := by
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ D.r k := by linarith [norm_nonneg z₀]
  have hhv : ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ η / 2 :=
    hδh τ hτ hτδ y hy v hvr
  rw [hE.read_exit τ hτ y hy v hvr]
  refine hball ?_
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
  exact ⟨hhv.trans_lt (half_lt_self hη), hv₁.trans_lt (half_lt_self hη)⟩

end BoxChainData

end SymplecticGeometry

end
