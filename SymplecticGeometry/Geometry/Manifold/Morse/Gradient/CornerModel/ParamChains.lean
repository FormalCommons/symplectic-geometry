/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.BoxPieces
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic

/-!
# Glued chains with box parameters

The chains of `CornerModel/Basic.lean` with the pieces of `CornerModel/BoxPieces.lean`: box `j`
is crossed with a parameter `τ j ≥ 0`, in box time `-Real.log (τ j)` when `τ j > 0`, and carries
a broken pair when `τ j = 0`. The entrance disc of box `j` is given by a family
`Γ j x₀ τ' p s`, which may depend on the chain `(x₀, τ', p)` through the first `j` boxes and on
the parameter `s` of box `j`, as the discs of
`SymplecticGeometry.exists_lipschitzOnWith_image_exits_comp_negGradientFlow` do; the constant
family `fun j _ _ _ _ ↦ γ j` gives back the chains of `BoxChainData.linkedChains`
(`BoxChainData.mem_paramChains_const_iff`).

As there, the exit point of every box but the last is free: the glued orbits leave an
intermediate box in a family of exit points, which the transition carries into the next box, as
in Tau Ceti's two-box model
(`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`). Only a chain closed off
at its last box (`BoxChainData.closedParamChains`) ends on the exit disc `η` of that box, and
there, when its parameter is `0`, its broken pair is `(γ' 0, 0)`, `(0, η 0)` for the entrance
disc `γ'` that the family `Γ` gives for that box
(`BoxChainData.apply_last_eq_of_mem_closedParamChains`), the value at `τ = 0` of the gluing
parametrization `SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`.

## Main definitions

* `SymplecticGeometry.BoxChainData.paramChains`: the chains through `k` boxes with box
  parameters in `I`, along a family of entrance discs, and
  `SymplecticGeometry.BoxChainData.closedParamChains`: those whose last piece ends on the exit
  disc.

## Main results

* `SymplecticGeometry.BoxChainData.mem_paramChains_const_iff`: with positive parameters and fixed
  discs, the chains with box parameters are those of `linkedChains`.
* `SymplecticGeometry.BoxChainData.mem_stableSet_and_mem_unstableSet_of_mem_paramChains`,
  `SymplecticGeometry.BoxChainData.apply_last_eq_of_mem_closedParamChains`,
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_closedParamChains`:
  a box with parameter `0` is broken at its critical point, and the last box of a closed chain
  with a positive parameter is not;
  `SymplecticGeometry.BoxChainData.notMem_unstableSet_of_mem_stableSet_of_mem_paramChains`: nor
  is any box with a positive parameter, when the flow is read in the boxes, each box is read
  injectively and its entrance disc misses the critical point;
  `SymplecticGeometry.BoxChainData.fst_eq_c_of_snd_eq_c_of_mem_paramChains`: a box
  with parameter in `(0, 1]`, when the flow is read in the boxes, is left at its critical point
  only if it is entered there;
  `BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains`,
  `BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last`:
  so a parameter in `[0, 1]` vanishes exactly when its box is broken.
* `SymplecticGeometry.BoxChainData.snd_eq_c_of_mem_paramChains`: a box with parameter `≤ 0`
  whose exit point has unstable reading `0` is left at its critical point.
* `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains`: a chain with box parameters is
  determined by its first point, its parameters and its exit points at the boxes with
  parameter `0`, and
  `SymplecticGeometry.BoxChainData.eq_of_mem_paramChains_of_chainEnd_eq`: backwards, by its
  parameters, its last point and its entrance points at the boxes with parameter `0`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

variable
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

variable (Γ) in
/-- The chains through the first `k` boxes with box parameters in `I`, along the entrance discs
`Γ`: the chains of `BoxChainData.pieceChains` whose piece of box `j` is a piece of box `j` with
parameter `τ j` (`BoxChainData.boxPieces`) along the entrance disc `Γ j x₀ τ' p' (τ j)`, where
`(x₀, τ', p')` is the chain through the first `j` boxes, with its exit point free in the box. -/
noncomputable abbrev paramChains (I : Set ℝ) (k : ℕ) : Set (Chains M k) :=
  D.pieceChains (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) univ s) I k

/-- The chains through the first `k` boxes read the entrance radii, the radii, the transition
times and the entrance discs only at the boxes `j < k`: two choices of the fields `ρ₀`, `r`, `T`
of `D` and of the discs that agree at these boxes give the same `BoxChainData.paramChains`. -/
theorem paramChains_congr {I : Set ℝ} {ρ₀ r T ρ₀' r' T' : ℕ → ℝ}
    {Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable} :
    ∀ {k : ℕ}, (∀ j < k, ρ₀ j = ρ₀' j ∧ r j = r' j ∧ T j = T' j ∧ Γ j = Γ' j) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ I k =
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).paramChains Γ' I k
  | 0, _ => Set.ext fun x ↦ iff_of_true (mem_pieceChains_zero _ x) (mem_pieceChains_zero _ x)
  | k + 1, hk => by
    obtain ⟨hρ₀, hr, hT, hΓ⟩ := hk k k.lt_succ_self
    ext x
    rw [mem_pieceChains_succ, mem_pieceChains_succ]
    refine and_congr (Set.ext_iff.1 (paramChains_congr (k := k) fun j hj ↦ hk j (by omega)) _)
      (and_congr Iff.rfl (and_congr ?_ (by dsimp only; rw [hT])))
    dsimp only
    rw [hΓ, boxPieces_congr D hρ₀ hr]

/-- The chains through the first `k` boxes do not depend on the entrance radius, the radius and
the transition time of a box `j ≥ k`: updating them leaves `BoxChainData.paramChains`
unchanged. This is the case of `BoxChainData.paramChains_congr` for `BoxChainData.updateBox`. -/
theorem paramChains_updateBox {I : Set ℝ} {j : ℕ} (ρ r T : ℝ) {k : ℕ} (hk : k ≤ j) :
    (D.updateBox j ρ r T).paramChains Γ I k = D.paramChains Γ I k :=
  -- `D` is `{ D with ρ₀ := D.ρ₀, r := D.r, T := D.T }` by structure eta.
  paramChains_congr (ρ₀' := D.ρ₀) (r' := D.r) (T' := D.T) D fun i hi ↦
    ⟨ρ₀_updateBox_of_ne D (by omega) ρ r T, r_updateBox_of_ne D (by omega) ρ r T,
      T_updateBox_of_ne D (by omega) ρ r T, rfl⟩

/-- The chains through the first `k` boxes do not depend on the entrance discs `Γ i` of a box
`i ≥ k`: replacing them leaves `BoxChainData.paramChains` unchanged. This is the case of
`BoxChainData.paramChains_congr` with the same fields of `D`. -/
theorem paramChains_update_of_le {I : Set ℝ} {i : ℕ}
    (Γᵢ : M → (Fin i → ℝ) → (Fin i → M × M) → ℝ → (D.B i).unstable → (D.B i).stable) {k : ℕ}
    (hk : k ≤ i) : D.paramChains (Function.update Γ i Γᵢ) I k = D.paramChains Γ I k :=
  -- `D` is `{ D with ρ₀ := D.ρ₀, r := D.r, T := D.T }` by structure eta.
  paramChains_congr (ρ₀ := D.ρ₀) (r := D.r) (T := D.T) (ρ₀' := D.ρ₀) (r' := D.r) (T' := D.T) D
    fun j hj ↦ ⟨rfl, rfl, rfl, Function.update_of_ne (by omega) _ _⟩

variable (Γ) in
/-- The chains with box parameters in `I` along the entrance discs `Γ`, closed off at their last
box: the chains of `BoxChainData.paramChains` whose piece of the last box `k - 1`, for `k ≥ 1`,
ends on the exit disc `η (k - 1)` (`BoxChainData.closedChains`). -/
noncomputable abbrev closedParamChains (I : Set ℝ) (k : ℕ) : Set (Chains M k) :=
  D.closedChains (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) univ s)
    (fun j x₀ τ p s ↦ D.boxPieces j (Γ j x₀ τ p s) (D.exitGraph j) s) I k

/-- **Positive parameters and fixed discs give the chains of `linkedChains`.** For the constant
family of entrance discs `γ j` and parameters in `I ⊆ (0, ∞)`, `(x₀, τ, p)` is a chain with box
parameters in `I` exactly when every `τ j` lies in `I` and `(x₀, -log ∘ τ, p)` is a chain of
`BoxChainData.linkedChains`, with box times `-Real.log (τ j)`. -/
theorem mem_paramChains_const_iff {I : Set ℝ} (hI : I ⊆ Ioi 0) {k : ℕ}
    {x : Chains M k} :
    x ∈ D.paramChains (fun j _ _ _ _ ↦ D.γ j) I k ↔
      (∀ j, x.2.1 j ∈ I) ∧ (x.1, fun j ↦ -Real.log (x.2.1 j), x.2.2) ∈ D.linkedChains univ k := by
  refine D.mem_pieceChains_iff.trans (Iff.trans ?_ (and_congr_right' D.mem_pieceChains_iff.symm))
  simp only [mem_univ, true_and]
  refine ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ ?_⟩, fun h j ↦ ⟨h.1 j, ?_⟩⟩
  · rw [← D.boxPieces_of_pos (hI (h j).1)]
    exact (h j).2
  · rw [D.boxPieces_of_pos (hI (h.1 j))]
    exact h.2 j

/-- **The face of a vanishing parameter.** In a chain with box parameters whose parameter `τ j`
is `≤ 0`, the piece of box `j` is a broken pair: the points that box `j` reads as `(γ' 0, 0)` and
as `(0, y)` for some `y` with `‖y‖ ≤ r j`, for the entrance disc `γ'` that `Γ j` gives for the
chain through the first `j` boxes. -/
theorem exists_apply_eq_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0) : ∃ y ∈ closedBall (0 : (D.B j).unstable) (D.r j),
    x.2.2 j = ((D.B j).read (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
        (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0, 0),
      (D.B j).read (0, y)) := by
  have hq := (D.mem_pieceChains_iff.1 hx j).2.1
  rw [D.boxPieces_of_nonpos hj] at hq
  obtain ⟨y, hy, -, hq⟩ := hq
  exact ⟨y, hy, hq⟩

/-- **A broken piece with exit on the stable factor leaves at the critical point.** Let box `j`
read its box of radius `r j` inside its chart. In a chain with box parameters whose parameter
`τ j` is `≤ 0`, if the exit point of box `j` has unstable reading `0`, then it is the critical
point `c (j + 1)` of box `j`. -/
theorem snd_eq_c_of_mem_paramChains {I : Set ℝ} {k : ℕ} {x : Chains M k}
    (hx : x ∈ D.paramChains Γ I k) {j : Fin k} (hj : x.2.1 j ≤ 0)
    (hread : MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (h0 : (D.B j).readUnstable (x.2.2 j).2 = 0) : (x.2.2 j).2 = D.c (j + 1) := by
  obtain ⟨y, hy, hq⟩ := D.exists_apply_eq_of_mem_paramChains hx hj
  rw [hq] at h0 ⊢
  rw [(D.B j).readUnstable_read (hread ⟨mem_closedBall_self (nonneg_of_mem_closedBall hy), hy⟩)]
    at h0
  obtain rfl : y = 0 := h0
  simp only [Prod.mk_zero_zero, NegGradientBoxChart.read_zero]

/-- **The entrance of a broken last piece is the centre of its disc.** In a chain through the
first `k + 1` boxes with last box parameter `≤ 0`, let the entrance disc `γ'` that `Γ k` gives
for the chain through the first `k` boxes map `closedBall 0 (ρ₀ k)` into `closedBall 0 (r k)`,
with `ρ₀ k ≤ r k`, and let box `k` read its box of radius `r k` inside its chart. If the
last piece enters box `k` at the point read as `(γ' u, u)` with `‖u‖ ≤ ρ₀ k`, then `u = 0`. -/
theorem eq_zero_of_mem_paramChains_of_nonpos {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.paramChains Γ I (k + 1)) (hτ : x.2.1 (Fin.last k) ≤ 0)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    (hρr : D.ρ₀ k ≤ D.r k)
    (hΓr : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    {u : (D.B k).unstable} (hu : u ∈ closedBall 0 (D.ρ₀ k))
    (he : (x.2.2 (Fin.last k)).1 = (D.B k).read
      (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) u, u)) : u = 0 := by
  have hρ₀ : 0 ≤ D.ρ₀ k := nonneg_of_mem_closedBall hu
  obtain ⟨-, -, hlast, -⟩ := D.mem_pieceChains_succ.1 hx
  rw [D.boxPieces_of_nonpos hτ] at hlast
  obtain ⟨_, -, -, hpiece⟩ := hlast
  exact (D.B k).eq_zero_of_read_eq_read_mk_zero hread (hΓr hu)
    (closedBall_subset_closedBall hρr hu) (hΓr (mem_closedBall_self hρ₀))
    (he.symm.trans (congrArg Prod.fst hpiece))

/-- **The face of a vanishing parameter, in the stable and unstable sets.** Suppose that the
points that box `j` reads in its box of radius `r j` on the stable factor lie in the stable
set of `c (j + 1)`, and those on the unstable factor in its unstable set, and that the entrance
disc that `Γ j` gives for the chain through the first `j` boxes sends `0` into the ball of
radius `r j`. Then in a chain with box parameters whose parameter `τ j` is `≤ 0`, the entrance
point of box `j` lies in the stable set of `c (j + 1)` and the exit point in its unstable set. -/
theorem mem_stableSet_and_mem_unstableSet_of_mem_paramChains {I : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ≤ 0)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hΓ : ‖Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0‖ ≤ D.r j) :
    (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (x.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.mem_stableSet_and_mem_unstableSet_of_mem_boxPieces (D.mem_pieceChains_iff.1 hx j).2.1 hj hS hU
    hΓ

/-- **The last box of a closed chain at a vanishing parameter.** In a chain with box parameters
through `k + 1` boxes closed off at its last box `k`, whose last parameter is `≤ 0`, the piece of
box `k` is the broken pair read from `(γ' 0, 0)` and `(0, η k 0)`, for the entrance disc `γ'`
that `Γ k` gives for the chain through the first `k` boxes. -/
theorem apply_last_eq_of_mem_closedParamChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.closedParamChains Γ I (k + 1))
    (hk : x.2.1 (Fin.last k) ≤ 0) :
    x.2.2 (Fin.last k) = ((D.B k).read (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2)
      (x.2.1 (Fin.last k)) 0, 0), (D.B k).read (0, D.η k 0)) := by
  have hq := (D.mem_closedChains_succ.1 hx).2
  rw [D.boxPieces_of_nonpos hk] at hq
  obtain ⟨y, -, hy, hq⟩ := hq
  have hy : y = D.η k 0 := (D.mem_exitGraph.1 hy).2
  rw [hq, hy]

/-- **Off the face, the last piece of a closed chain is not broken.** Let `Φ k` be a semiflow on
the box of radius `r k` whose time-`v` maps, `0 < v ≤ 1`, satisfy
`SymplecticGeometry.FlowConeEstimates`, let the points that box `k` reads in that box lie in the
stable set of `c (k + 1)` only on the stable factor and in its unstable set only on the unstable
factor, let the entrance disc that `Γ k` gives for the chain through the first `k` boxes map the
ball of radius `ρ₀ k ≤ r k` into the box and let the exit disc miss the fixed point:
`η k 0 ≠ 0`. Then in a chain with box parameters through `k + 1` boxes closed off at its last box
`k`, whose last parameter lies in `(0, 1]`, if the entrance point of box `k` lies in the stable
set of `c (k + 1)`, its exit point does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_closedParamChains {I : Set ℝ} {k : ℕ}
    {x : Chains M (k + 1)} (hx : x ∈ D.closedParamChains Γ I (k + 1))
    (hk : x.2.1 (Fin.last k) ∈ Ioc 0 1) (hΦ : IsBoxSemiflow (D.Φ k) (D.r k)) {S : ℝ≥0}
    (hΦs : FlowConeEstimates (D.Φ k) (D.r k) S) (hρ₀r : D.ρ₀ k ≤ D.r k)
    (hS : (D.B k).StableSetOnFactor (D.r k))
    (hU : (D.B k).UnstableSetOnFactor (D.r k))
    (hΓ : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    (hη : D.η k 0 ≠ 0)
    (hs : (x.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1))) :
    (x.2.2 (Fin.last k)).2 ∉ (negGradientFlow g hf).unstableSet (D.c (k + 1)) := by
  intro hu
  have hq := (D.mem_closedChains_succ.1 hx).2
  rw [D.boxPieces_of_pos hk.1] at hq
  obtain ⟨y, hy, hxy⟩ := D.mem_segmentPieces_exitGraph.1 hq
  obtain ⟨t, rfl, w, hw, hseg, z, -, heq, rfl⟩ := mem_boxGluingPairs.1 hy
  have hlog : 0 ≤ -Real.log (x.2.1 (Fin.last k)) :=
    neg_nonneg.2 (Real.log_nonpos hk.1.le hk.2)
  rw [hxy] at hs hu
  have hw0 := hS.snd_eq_zero ⟨hΓ hw, closedBall_subset_closedBall hρ₀r hw⟩ hs
  have hz0 := hU.fst_eq_zero (heq ▸ hseg _ ⟨hlog, le_rfl⟩) hu
  exact ne_of_mem_boxGluingPairs hΦ hΦs hρ₀r (singleton_subset_iff.2 hlog) hΓ hη hy
    _ _ (by simp only at hw0 hz0; rw [hw0, hz0])

/-- **Off the face, a piece of any box is not broken.** Suppose that each `Φ j` reads the
negative gradient flow forward in box `j` (`BoxChainData.ReadsFlow`), that box `j` reads its box
of radius `r j` injectively, and that the entrance disc `γ'` that `Γ j` gives for the chain
through the first `j` boxes maps the ball of radius `ρ₀ j ≤ r j` into the box and misses the
critical point: `γ' 0 ≠ 0`. Then in a chain with box parameters whose parameter `τ j` lies in
`(0, 1]`, if the entrance point of box `j` lies in the stable set of `c (j + 1)`, its exit point,
which is free in the box, does not lie in the unstable set. -/
theorem notMem_unstableSet_of_mem_stableSet_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ}
    {k : ℕ} {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k}
    (hj : x.2.1 j ∈ Ioc 0 1)
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hΓ : MapsTo (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j))
      (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hΓ0 : Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0 ≠ 0)
    (hs : (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1))) :
    (x.2.2 j).2 ∉ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.notMem_unstableSet_of_mem_stableSet_of_mem_boxPieces hΦ (D.mem_pieceChains_iff.1 hx j).2.1 hj
    hread hρ₀r hΓ hΓ0 hs

/-- **A piece of a box with positive parameter that leaves at the critical point entered there.**
Suppose that each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and that `c (j + 1)` is a critical point of `f`. Then in a chain with
box parameters whose parameter `τ j` lies in `(0, 1]`, if the exit point of box `j` is
`c (j + 1)`, so is its entrance point: the piece runs along an orbit of the flow, and the orbit
of a critical point is that point. -/
theorem fst_eq_c_of_snd_eq_c_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} {k : ℕ}
    {x : Chains M k} (hx : x ∈ D.paramChains Γ I k) {j : Fin k} (hj : x.2.1 j ∈ Ioc 0 1)
    (hc : D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) (he : (x.2.2 j).2 = D.c (j + 1)) :
    (x.2.2 j).1 = D.c (j + 1) := by
  have hq := (D.mem_pieceChains_iff.1 hx j).2.1
  rw [D.boxPieces_of_pos hj.1] at hq
  have hflow := D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ
    (neg_nonneg.2 (Real.log_nonpos hj.1.le hj.2)) hq
  rw [he] at hflow
  exact Flow.eq_of_fixed_of_mem_orbit (negGradientFlow_eq_self g hf hc) ⟨_, hflow.symm⟩

/-- **The face of a box in a chain, exactly.** Under the hypotheses of
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces` at box `j`, for
the entrance disc that `Γ j` gives for the chain through the first `j` boxes: in a chain with box
parameters whose parameter `τ j` lies in `[0, 1]`, `τ j = 0` exactly when the piece of box `j` is
broken at `c (j + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    {j : Fin k} (hj : x.2.1 j ∈ Icc 0 1)
    (hS : ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hU : ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hread : InjOn (D.B j).read
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j)))
    (hρ₀ : 0 ≤ D.ρ₀ j) (hρ₀r : D.ρ₀ j ≤ D.r j)
    (hΓ : MapsTo (Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j))
      (closedBall 0 (D.ρ₀ j)) (closedBall 0 (D.r j)))
    (hΓ0 : Γ j x.1 (fun i : Fin j ↦ x.2.1 (Fin.castLE j.isLt.le i))
      (fun i : Fin j ↦ x.2.2 (Fin.castLE j.isLt.le i)) (x.2.1 j) 0 ≠ 0) :
    x.2.1 j = 0 ↔ (x.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (x.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) :=
  D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hΦ
    (D.mem_pieceChains_iff.1 hx j).2.1 hj hS hU hread hρ₀ hρ₀r hΓ hΓ0

/-- **The face of the last box of a chain, exactly.** Under the hypotheses of
`BoxChainData.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces` at box `k`, for
the entrance disc that `Γ k` gives for the chain through the first `k` boxes: in a chain with box
parameters through `k + 1` boxes whose last parameter lies in `[0, 1]`, this parameter vanishes
exactly when the piece of the last box `k` is broken at `c (k + 1)`. -/
theorem eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_paramChains_last (hΦ : D.ReadsFlow)
    {I : Set ℝ} {k : ℕ} {x : Chains M (k + 1)}
    (hx : x ∈ D.paramChains Γ I (k + 1)) (hk : x.2.1 (Fin.last k) ∈ Icc 0 1)
    (hS : ∀ y : (D.B k).stable, ‖y‖ ≤ D.r k →
      (D.B k).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)))
    (hU : ∀ y : (D.B k).unstable, ‖y‖ ≤ D.r k →
      (D.B k).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)))
    (hread : InjOn (D.B k).read
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k)))
    (hρ₀ : 0 ≤ D.ρ₀ k) (hρ₀r : D.ρ₀ k ≤ D.r k)
    (hΓ : MapsTo (Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)))
      (closedBall 0 (D.ρ₀ k)) (closedBall 0 (D.r k)))
    (hΓ0 : Γ k x.1 (Fin.init x.2.1) (Fin.init x.2.2) (x.2.1 (Fin.last k)) 0 ≠ 0) :
    x.2.1 (Fin.last k) = 0 ↔
      (x.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) ∧
        (x.2.2 (Fin.last k)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)) :=
  D.eq_zero_iff_mem_stableSet_and_mem_unstableSet_of_mem_boxPieces hΦ
    (D.mem_pieceChains_succ.1 hx).2.2.1 hk hS hU hread hρ₀ hρ₀r hΓ hΓ0

/-- **A chain with box parameters is determined by its first point, its parameters and its
broken exits.** If each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and the parameters lie in `[0, 1]`, two chains with box parameters
through `k` boxes with the same first point and the same parameters, which have the same exit
point at each box `j` with `τ j = 0`, are equal: a piece with parameter `τ j > 0` is determined
by its entrance point, and one with `τ j = 0` by the discs and its exit point. -/
theorem eq_of_mem_paramChains (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Icc 0 1) {k : ℕ}
    {x x' : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    (hx' : x' ∈ D.paramChains Γ I k) (h₁ : x.1 = x'.1) (h₂ : x.2.1 = x'.2.1)
    (h₃ : ∀ j, x.2.1 j = 0 → (x.2.2 j).2 = (x'.2.2 j).2) : x = x' := by
  refine D.eq_of_mem_pieceChains (R := fun _ s y y' ↦ s = 0 → y = y')
    (fun j x₀ τ p s hs q hq q' hq' hfst hR ↦ ?_) hx hx' h₁ h₂ h₃
  refine Prod.ext hfst ?_
  rcases (hI hs).1.eq_or_lt with hs0 | hs0
  · exact hR hs0.symm
  · -- Both pieces are orbit segments with the same entrance point and the same box time.
    have hlog : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs0.le (hI hs).2)
    rw [D.boxPieces_of_pos hs0] at hq hq'
    rw [D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq,
      D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ hlog hq', hfst]

/-- **A chain with box parameters is determined by its parameters, its last point and its broken
entrances.** If each `Φ j` reads the negative gradient flow forward in box `j`
(`BoxChainData.ReadsFlow`) and the parameters lie in `[0, 1]`, two chains with box parameters
through `k` boxes with the same parameters and the same last point (`chainEnd`), which have the
same entrance point at each box `j` with `τ j = 0`, are equal: a piece with parameter `τ j > 0`
is determined by its exit point, whatever the entrance discs. For parameters in `(0, 1]` the
last hypothesis is void, and two chains with the same parameters and the same last point are
equal. For `k = 0` the last point is the first point. -/
theorem eq_of_mem_paramChains_of_chainEnd_eq (hΦ : D.ReadsFlow) {I : Set ℝ} (hI : I ⊆ Icc 0 1)
    {k : ℕ} {x x' : Chains M k} (hx : x ∈ D.paramChains Γ I k)
    (hx' : x' ∈ D.paramChains Γ I k) (h₂ : x.2.1 = x'.2.1)
    (hend : chainEnd x.1 x.2.2 = chainEnd x'.1 x'.2.2)
    (h₃ : ∀ j, x.2.1 j = 0 → (x.2.2 j).1 = (x'.2.2 j).1) : x = x' := by
  refine D.eq_of_mem_pieceChains_of_chainEnd_eq (R := fun _ s y y' ↦ s = 0 → y = y')
    (fun j _ _ _ _ _ _ s hs q hq q' hq' h hR ↦ ?_) hx hx' h₂ hend h₃
  rcases (hI hs).1.eq_or_lt with hs0 | hs0
  · exact hR hs0.symm
  · exact D.fst_eq_of_mem_boxPieces_of_snd_eq hΦ hs0 (hI hs).2 hq hq' h

end BoxChainData

end SymplecticGeometry

end
