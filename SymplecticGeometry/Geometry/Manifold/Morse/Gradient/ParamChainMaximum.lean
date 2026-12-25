/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension

/-!
# The base set of the gluing at a start that is a maximum

When the start `x` of a broken trajectory is a maximum of `f`, no box is put at `x`: box `0` sits
at the first break, and the chart at box `0`
(`SymplecticGeometry.BoxChainData.exists_isParamChart_zero`) is taken over a compact set `S` of
stable vectors of box `0` around the stable coordinate `y₀` of
the point where the given orbit from `x` enters box `0`. The unstable set of a maximum is open
(`SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`), so `S`
can be chosen such that the chains of this chart all start on orbits from `x`, and so do the
chains of every chart that the induction over the boxes builds on it. This file chooses such a
set `S` and proves these steps.

## Main results

* `SymplecticGeometry.BoxChainData.exists_isCompact_forall_read_mem_unstableSet`: for a maximum
  `x` and a point read from `(y₀, 0)` in its unstable set, a compact neighbourhood `S` of `y₀` in
  any affine slice `y₀ + H₀` and a radius `ρ > 0` such that every point read from `(y, w)`, with
  `y ∈ S` and `‖w‖ ≤ ρ`, lies in the unstable set of `x` and in a given neighbourhood of the point
  read from `(y₀, 0)`.
* `SymplecticGeometry.BoxChainData.snd_snd_zero_fst_mem_of_mem_paramChains` and
  `SymplecticGeometry.BoxChainData.IsGluingTower.snd_snd_zero_fst_mem`: a chain with box
  parameters, along the entrance disc `BoxChainData.baseDisc` at box `0`, whose entrance point
  into box `0` has stable coordinate in `S`, enters box `0` at a point read from `(y, w)` with
  `y ∈ S` and `‖w‖` at most the entrance radius; so do all the chains of a chart of the
  induction over the boxes.
* `SymplecticGeometry.BoxChainData.fst_mem_unstableSet_of_mem_paramChains`: a chain with box
  parameters, along the entrance disc `BoxChainData.baseDisc` at box `0` with entrance radius at
  most `ρ`, whose entrance point into box `0` has stable coordinate in `S`, starts in the unstable
  set of `x`.
* `SymplecticGeometry.BoxChainData.IsParamChart.fst_mem_unstableSet`: so do all the chains of a
  chart at box `0` whose member map is the stable coordinate of the entrance point, such as the
  chart of `BoxChainData.exists_isParamChart_zero`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.fst_mem_unstableSet`: so do all the chains of a
  chart of the induction over the boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`), such
  as the one that `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain` returns,
  since their entrance points into box `0` are read in the base set
  (`SymplecticGeometry.BoxChainData.IsGluingTower.readStable_mem_of_mem`).

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Module Set TauCeti Topology
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The base set at a start that is a maximum.** Let `x` be a nondegenerate critical point of
`f` of index `finrank ℝ E`, a maximum, and let `y₀ ≠ 0` be a stable vector with `‖y₀‖ < r 0`
such that `(D.B 0).addL (y₀, 0)` lies in the chart's target and the point read from `(y₀, 0)`
lies in the unstable set of `x`. Then for every subspace `H₀` of the stable space of box `0`
and every neighbourhood `Z` of that point there are a compact set `S` of the affine slice
`{y | y - y₀ ∈ H₀}` that is a neighbourhood of `y₀` in it, with `0 ∉ S` and
`S ⊆ closedBall 0 (r 0)`, and a radius `ρ > 0` such that the point read from `(y, w)` lies in
the unstable set of `x` and in `Z` for every `y ∈ S` and `‖w‖ ≤ ρ`. -/
theorem exists_isCompact_forall_read_mem_unstableSet {x : M}
    (hx : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E)
    {y₀ : (D.B 0).stable} (hy₀ : y₀ ≠ 0) (hy₀r : ‖y₀‖ < D.r 0)
    (hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target)
    (he : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet x)
    (H₀ : Submodule ℝ (D.B 0).stable) {Z : Set M} (hZ : Z ∈ 𝓝 ((D.B 0).read (y₀, 0))) :
    ∃ S : Set (D.B 0).stable, IsCompact S ∧ S ⊆ {y | y - y₀ ∈ H₀} ∧
      S ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀ ∧ (0 : (D.B 0).stable) ∉ S ∧ S ⊆ closedBall 0 (D.r 0) ∧
      ∃ ρ > 0, ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
        (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x ∩ Z := by
  -- The points `(y, w)` read into the unstable set and `Z` form a neighbourhood of `(y₀, 0)`.
  have hV : (D.B 0).addL ⁻¹' (D.B 0).q.target ∈ 𝓝 ((y₀, 0) : (D.B 0).stable × (D.B 0).unstable) :=
    ((D.B 0).q.open_target.preimage (D.B 0).addL.continuous).mem_nhds
      hy₀t
  have hU : (D.B 0).read ⁻¹' ((negGradientFlow g hf).unstableSet x ∩ Z) ∈
      𝓝 ((y₀, 0) : (D.B 0).stable × (D.B 0).unstable) :=
    (((D.B 0).continuousOn_read (mapsTo_preimage _ _)).continuousAt hV).preimage_mem_nhds
      (inter_mem ((isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank g hf hx
        hind).mem_nhds he) hZ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- A radius `δ` below `ε`, `‖y₀‖` and `r 0 - ‖y₀‖`.
  obtain ⟨δ, hδ, hδε, hδy, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < ‖y₀‖ ∧ δ < D.r 0 - ‖y₀‖ := by
    have hm : 0 < min ε (min ‖y₀‖ (D.r 0 - ‖y₀‖)) :=
      lt_min hε (lt_min (norm_pos_iff.2 hy₀) (sub_pos.2 hy₀r))
    have h1 := min_le_left ε (min ‖y₀‖ (D.r 0 - ‖y₀‖))
    have h2 := (min_le_right ε _).trans (min_le_left ‖y₀‖ (D.r 0 - ‖y₀‖))
    have h3 := (min_le_right ε _).trans (min_le_right ‖y₀‖ (D.r 0 - ‖y₀‖))
    exact ⟨min ε (min ‖y₀‖ (D.r 0 - ‖y₀‖)) / 2, by positivity, by linarith, by linarith,
      by linarith⟩
  refine ⟨closedBall y₀ δ ∩ {y | y - y₀ ∈ H₀},
    (isCompact_closedBall y₀ δ).inter_right (H₀.isClosed_setOf_sub_mem y₀), inter_subset_right,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, closedBall_mem_nhds y₀ hδ, subset_rfl⟩,
    fun h0 ↦ ?_, fun y hy ↦ ?_, δ, hδ, fun y hy w hw ↦ hball ?_⟩
  · have := mem_closedBall'.1 h0.1
    rw [dist_zero_right] at this
    linarith
  · rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' y y₀, mem_closedBall_iff_norm.1 hy.1]
  · refine (closedBall_subset_ball hδε) ?_
    rw [← closedBall_prod_same]
    exact ⟨hy.1, mem_closedBall_zero_iff.2 hw⟩

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **The entrance point into box `0` of a chain over a base set.** Let the entrance disc of box
`0` be `BoxChainData.baseDisc`, and let every point read in box `0` from `(y, w)`, with `y ∈ S`
and `‖w‖ ≤ ρ`, lie in a set `Z`, where `0 ≤ ρ` and the entrance radius `ρ₀ 0` is at most `ρ`.
Then every chain through the first `k + 1` boxes with box parameters in any set `I` whose
entrance point into box `0` has stable coordinate in `S` enters box `0` at a point of `Z`. -/
theorem snd_snd_zero_fst_mem_of_mem_paramChains {Z : Set M} {S : Set (D.B 0).stable} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSZ : ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ → (D.B 0).read (y, w) ∈ Z)
    (hΓ : Γ 0 = D.baseDisc) {I : Set ℝ} {k : ℕ} {c : Chains M (k + 1)}
    (hc : c ∈ D.paramChains Γ I (k + 1)) (hcS : (D.B 0).readStable (c.2.2 0).1 ∈ S) :
    (c.2.2 0).1 ∈ Z := by
  obtain ⟨-, hpiece, -⟩ := D.mem_pieceChains_iff.1 hc 0
  simp only [Fin.val_zero, hΓ] at hpiece
  have hentr := (D.followsFlow_of_mem_pieceChains hc).entrance_zero
  -- The entrance disc is constant, equal to the stable coordinate `y` of the entrance point.
  have hdisc : ∀ τ p t, D.baseDisc c.1 τ p t = fun _ ↦ (D.B 0).readStable (c.2.2 0).1 :=
    fun τ p t ↦ funext fun u ↦ by rw [baseDisc_apply, ← hentr]
  rw [hdisc] at hpiece
  -- The entrance point is read from `(y, w)` with `‖w‖ ≤ ρ`.
  rcases lt_or_ge 0 (c.2.1 0) with hτ | hτ
  · rw [D.boxPieces_of_pos hτ] at hpiece
    obtain ⟨w, hw, -, -, hq⟩ := D.mem_segmentPieces.1 hpiece
    rw [hq]
    exact hSZ _ hcS w ((mem_closedBall_zero_iff.1 hw).trans hρ₀)
  · rw [D.boxPieces_of_nonpos hτ] at hpiece
    obtain ⟨v, -, -, hq⟩ := hpiece
    rw [hq]
    exact hSZ _ hcS 0 (by rwa [norm_zero])

/-- **The first point of a chain from a maximum.** Let the entrance disc of box `0` be
`BoxChainData.baseDisc`, and let every point read in box `0` from `(y, w)`, with `y ∈ S` and
`‖w‖ ≤ ρ`, lie in the unstable set of `x`, where `0 ≤ ρ` and the entrance radius `ρ₀ 0` is at
most `ρ`. Then every chain through the first `k + 1` boxes with box parameters in any set `I`
whose entrance point into box `0` has stable coordinate in `S` starts in the unstable set of
`x`. -/
theorem fst_mem_unstableSet_of_mem_paramChains {x : M} {S : Set (D.B 0).stable} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSU : ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
      (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x)
    (hΓ : Γ 0 = D.baseDisc) {I : Set ℝ} {k : ℕ} {c : Chains M (k + 1)}
    (hc : c ∈ D.paramChains Γ I (k + 1)) (hcS : (D.B 0).readStable (c.2.2 0).1 ∈ S) :
    c.1 ∈ (negGradientFlow g hf).unstableSet x :=
  -- The entrance point into box `0` lies in the unstable set, and the first point on its orbit.
  ((D.followsFlow_of_mem_pieceChains hc).entrance_zero_mem_iff
    (Flow.isInvariant_unstableSet _ _)).1
    (D.snd_snd_zero_fst_mem_of_mem_paramChains hρ hρ₀ hSU hΓ hc hcS)

variable {D} in
/-- **The chains of a chart at box `0` start from the maximum.** Let `P` be a chart at box `0`
over `S` (`BoxChainData.IsParamChart`), along the entrance disc `BoxChainData.baseDisc`, with
exit graphs whose member map is `(τ, y) ↦ y` on the cube and the stable coordinate of the entrance
point on chains (`BoxChainData.HasChainExitGraphs`), as for the chart of
`BoxChainData.exists_isParamChart_zero`. If every point read in box `0` from `(y, w)`, with
`y ∈ S` and `‖w‖ ≤ ρ`, lies in the unstable set of `x`, where `0 ≤ ρ` and `ρ₀ 0 ≤ ρ`, then the
first point of `P q` lies in the unstable set of `x` for every point `q` of the cube. -/
theorem IsParamChart.fst_mem_unstableSet {x : M} {S : Set (D.B 0).stable} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSU : ∀ y ∈ S, ∀ w : (D.B 0).unstable, ‖w‖ ≤ ρ →
      (D.B 0).read (y, w) ∈ (negGradientFlow g hf).unstableSet x)
    (hΓ : Γ 0 = D.baseDisc) {a : ℝ} {G : Set (Chains M 1)}
    {P : (Fin 1 → ℝ) × (D.B 0).stable × (D.B 0).unstable → Chains M 1}
    (hP : D.IsParamChart Γ 0 a S G P) {γ : (D.B 0).stable → (D.B 0).unstable → (D.B 0).stable}
    {h : (D.B 0).stable → ℝ → (D.B 0).unstable → (D.B 0).stable} {T₀ : ℝ}
    (hE : D.HasChainExitGraphs 0 a S P S (fun q ↦ q.2) (fun c ↦ (D.B 0).readStable (c.2.2 0).1)
      γ h T₀) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (D.r 0)),
      (P q).1 ∈ (negGradientFlow g hf).unstableSet x := by
  rintro ⟨τ, y, v⟩ hq
  refine D.fst_mem_unstableSet_of_mem_paramChains hρ hρ₀ hSU hΓ (hP.mem_paramChains _ hq) ?_
  rw [hE.apply_eq τ hq.1 y hq.2.1 v hq.2.2]
  exact hq.2.1

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

variable {D} in
/-- **The chains of the induction enter box `0` over the base set.** Let `P` be a chart of the
induction through the first `k + 1` boxes over a set `S₀` of stable vectors of box `0`
(`BoxChainData.IsGluingTower`), with the entrance disc `Γ 0 = D.baseDisc` at box `0`. If every
point read in box `0` from `(y, v)`, with `y ∈ S₀` and `‖v‖ ≤ ρ`, lies in a set `Z`, where
`0 ≤ ρ` and the entrance radius `D.ρ₀ 0` of box `0` is at most `ρ`, then the piece `0` of
`P q` enters box `0` at a point of `Z` for every point `q` of the cube
`[0, a] ^ (k + 1) × S × closedBall 0 (r k)`. -/
theorem snd_snd_zero_fst_mem (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {Z : Set M} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSZ : ∀ y ∈ S₀, ∀ v : (D.B 0).unstable, ‖v‖ ≤ ρ → (D.B 0).read (y, v) ∈ Z)
    (hΓ : Γ 0 = D.baseDisc) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      ((P q).2.2 0).1 ∈ Z := by
  intro q hq
  have hΓ' : Γ 0 = ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).baseDisc :=
    hΓ.trans (D.baseDisc_eq_of_T_eq ht.T_zero).symm
  exact BoxChainData.snd_snd_zero_fst_mem_of_mem_paramChains { D with ρ₀ := ρ₀, r := r, T := T }
    hρ (ht.ρ₀_zero.trans_le hρ₀) hSZ hΓ' (ht.isGluingChart.isParamChart.mem_paramChains q hq)
    (ht.readStable_mem_of_mem q hq)

variable {D} in
/-- **The chains of the induction start from the maximum.** Let `P` be a chart of the induction
through the first `k + 1` boxes over a set `S₀` of stable vectors of box `0`
(`BoxChainData.IsGluingTower`), with the entrance disc `Γ 0 = D.baseDisc` at box `0`, such as the
chart that `BoxChainData.exists_isParamChart_of_brokenChain` returns for `Γ 0 = D.baseDisc`. If
every point read in box `0` from `(y, v)`, with `y ∈ S₀` and `‖v‖ ≤ ρ`, lies in the unstable set
of `c`, where `0 ≤ ρ` and the entrance radius `D.ρ₀ 0` of box `0` is at most `ρ`, as the base
set and the radius of `BoxChainData.exists_isCompact_forall_read_mem_unstableSet` give for a
maximum `c`, then the first point of `P q` lies in the unstable set of `c` for every point `q` of
the cube `[0, a] ^ (k + 1) × S × closedBall 0 (r k)`. -/
theorem fst_mem_unstableSet (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {c : M} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₀ : D.ρ₀ 0 ≤ ρ)
    (hSU : ∀ y ∈ S₀, ∀ v : (D.B 0).unstable, ‖v‖ ≤ ρ →
      (D.B 0).read (y, v) ∈ (negGradientFlow g hf).unstableSet c)
    (hΓ : Γ 0 = D.baseDisc) :
    ∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall (0 : (D.B k).unstable) (r k)),
      (P q).1 ∈ (negGradientFlow g hf).unstableSet c := by
  intro q hq
  -- The entrance point into box `0` lies in the unstable set, and the first point on its orbit.
  exact ((BoxChainData.followsFlow_of_mem_pieceChains _
    (ht.isGluingChart.isParamChart.mem_paramChains q hq)).entrance_zero_mem_iff
      (Flow.isInvariant_unstableSet _ _)).1 (ht.snd_snd_zero_fst_mem hρ hρ₀ hSU hΓ q hq)

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
