/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints

/-!
# The gluing through several boxes: the broken trajectory recorded by any chain of a chart

Let `e` be a chart of the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`) over the chart of the induction
(`SymplecticGeometry.BoxChainData.IsGluingTower`), and put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. On levels `lv` that are dense in `Ioo (f ye') (f xs')` and none
of which is a critical value of `f`, the points of each chain `e q` record a broken trajectory
from `xs'` to `ye'` (`BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`).
This file shows that this broken trajectory passes through the points of `e q`: its point on the
level of a point `z` of the orbits of `e q` that the flow moves, with `f z` strictly between
`f ye'` and `f xs'`, is `z`, and its point on the level of the critical point `D.c (j + 1)` of a
box `j` of box parameter `0`, with that level in `[f ye', f xs']`, is `D.c (j + 1)`.

Each chain `e q` follows the flow and runs along a broken trajectory between its ends, so these
are the statements `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq`
and `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq` of
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints` for it, which also
explains the two hypotheses on `z`.

The file also sets up the levels on which the level coordinates
(`BoxChainData.IsBrokenEndChainsChart.exists_injOn_levelCoords`) are read near a broken trajectory
through the critical points `c 0, …, c (k + 1)`. Besides the levels `lv`, these are chart levels
`b : Fin (k + 1) → ℝ`, with `b s` a regular value strictly between `f (c (s + 1))` and `f (c s)`,
which need not be levels of `lv`; the chains are read on the levels `Sum.elim lv b` on
`ι ⊕ Fin (k + 1)`. The point of a chain at `inl i` is its point at `i` on the levels `lv`, and at
`inr s` its point on the level `b s` (`BoxChainData.chainLevelPoints_sumElim_inl`,
`BoxChainData.chainLevelPoints_sumElim_inr`). The break `j < n` between boxes `j` and `j + 1` lies
on the segment `s = j + 1 - bs.toNat`, so its level is `inr s`; the level before box `0` (when
`bs = false`) is `inr 0` and the level after box `n` (when `be = false`) is `inr (Fin.last k)`.
The times at which the level coordinates read the chains are the crossing times
(`Flow.levelCrossingTime`) of these levels on the orbits of the exit points `w j`, of the entrance
point of box `0` and of the exit point of box `n`; the points reached at those times are the points
of the recorded broken trajectory on the levels `b s`.

## Main results

* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`: the two statements for every chain `e q` of
  the chart, under the hypotheses of
  `BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace` and the density of `lv`.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_sumElim_inl`,
  `SymplecticGeometry.BoxChainData.chainLevelPoints_sumElim_inr`: the points of a chain on the
  levels `Sum.elim lv lv'`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime`: on a regular level `β`
  between the ends, not necessarily one of `lv`, the recorded broken trajectory passes through the
  point where an orbit of the chain crosses `β`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq`,
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_zero_eq_and_brokenTrajectoryLevelPoint_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_last_eq_and_brokenTrajectoryLevelPoint_eq`: the levels of the level coordinates at
  the breaks, before box `0` and after box `n`, and the points at which they read the chains.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  {ι : Type*} {lv : ι → ℝ}

section SumElim

variable {κ : Type*} {lv' : κ → ℝ} {c : Chains M n} {a b : ℝ}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On the levels `Sum.elim lv lv'`, the point of a chain at a level `inl i` is its point at `i`
on the levels `lv`. -/
theorem chainLevelPoints_sumElim_inl {i : ι} (hi : lv i ∈ Ioo a b) :
    D.chainLevelPoints c (Sum.elim lv lv') a b ⟨.inl i, hi⟩ =
      D.chainLevelPoints c lv a b ⟨i, hi⟩ := by
  simp only [chainLevelPoints_def, Sum.elim_inl]

/-- On the levels `Sum.elim lv lv'`, the point of a chain at a level `inr i` is its point at `i`
on the levels `lv'`. -/
theorem chainLevelPoints_sumElim_inr {i : κ} (hi : lv' i ∈ Ioo a b) :
    D.chainLevelPoints c (Sum.elim lv lv') a b ⟨.inr i, hi⟩ =
      D.chainLevelPoints c lv' a b ⟨i, hi⟩ := by
  simp only [chainLevelPoints_def, Sum.elim_inr]

end SumElim

section GluingTower

open Topology

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **The broken trajectory recorded by a chain of a chart passes through its moved points.** Let
`P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), where the
maps `Φ j` of `D` read the flow in their boxes and the points `D.c (j + 1)`, `j ≤ n`, are
critical, and let `e` be a chart of the chains of the ends of the data `D'` of `D` with the fields
`ρ₀`, `r` and `T` of the tower (`BoxChainData.IsBrokenEndChainsChart`). Put `xs' = D.c 1` if
`bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise, with
`xs' ≠ ye'`, and let the levels `lv` be dense in `Ioo (f ye') (f xs')`, and none of them in
between a critical value of `f`. Then for every point `q` of the cube and every point `z` of the
orbits of the chain `e q` that the flow moves, with `f z` strictly between `f ye'` and `f xs'`,
the point on the level `f z` of the broken trajectory that the points of `e q` on the levels `lv`
record is `z`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {z : M}
    (hz : z ∈ D.chainOrbits (e q : Chains M (n + 1)))
    (hmove : ∃ s, negGradientFlow g hf s z ≠ z)
    (hfz : f z ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f z) = z := by
  -- The orbits and the points of a chain depend on the data only through `D.c`.
  have hc : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).c = D.c := rfl
  rw [← D.chainOrbits_eq_of_c_eq hc] at hz
  rw [← D.chainLevelPoints_eq_of_c_eq hc]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hz hmove hfz

/-- **The broken trajectory recorded by a chain of a chart passes through its broken critical
points.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `j` be
a box of box parameter `0` of the chain `e q`, with `f (D.c (j + 1))` in `[f ye', f xs']`. Then
the point on the level `f (D.c (j + 1))` of the broken trajectory that the points of `e q` on the
levels `lv` record is `D.c (j + 1)`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {j : Fin (n + 1)}
    (hj : (e q : Chains M (n + 1)).2.1 j = 0)
    (hfj : f (D.c (j + 1)) ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1) := by
  -- The points of a chain depend on the data only through `D.c`.
  rw [← D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hj hfj

/-- **The crossing point of a level is the point of the recorded broken trajectory on it.**
Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
let `p` be a point of the orbits of a chain `e q` with `p ∈ W^u(c₁) ∩ W^s(c₂)`, and let `β` be a
level strictly between `f c₂` and `f c₁`, strictly between `f ye'` and `f xs'`, that is not a
critical value of `f`. Then the orbit of `p` lies on the level `β` at its crossing time
`τ = Flow.levelCrossingTime φ f β p`, and the point on the level `β` of the broken trajectory that
the points of `e q` on the levels `lv` record is `φ τ p`. The level `β` need not be one of `lv`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {p c₁ c₂ : M}
    (hp : p ∈ D.chainOrbits (e q : Chains M (n + 1)))
    (hpc : p ∈ (negGradientFlow g hf).unstableSet c₁ ∩ (negGradientFlow g hf).stableSet c₂)
    {β : ℝ} (hβ : β ∈ Ioo (f c₂) (f c₁))
    (hβ' : β ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hβc : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ β) :
    f (negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f β p) p) = β ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye)
          ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)))
          β = negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f β p) p := by
  set φ := negGradientFlow g hf
  set τ := φ.levelCrossingTime f β p
  have hτ : f (φ τ p) = β :=
    Flow.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
      (hf.continuous.comp (φ.continuous_eval_const p)) hf.continuous.continuousAt
      hf.continuous.continuousAt hpc hβ
  refine ⟨hτ, ?_⟩
  have hz : φ τ p ∈ D.chainOrbits (e q : Chains M (n + 1)) :=
    D.isInvariant_chainOrbits (fun j ↦ hcrit j (by omega)) τ hp
  -- The point `φ τ p` is not a rest point, since `β` is not a critical value.
  have hmove : ∃ s, φ s (φ τ p) ≠ φ τ p := by
    by_contra! hfix
    exact hβc _ ((forall_negGradientFlow_eq_self_iff g hf).1 hfix) hτ
  have := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hcrit hne hdense hlv q hz hmove
    (hτ ▸ hβ')
  rwa [hτ] at this

/-- **The levels of the level coordinates at the breaks.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let
`b : Fin (k + 1) → ℝ` be levels strictly between `f ye'` and `f xs'`, none of them a critical
value of `f`, and for each break `j < n` let `w j` be the exit point of box `j` of the chain `e q`,
in `W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2))`, with the level `b s` of its segment
`s = j + 1 - bs.toNat` strictly between `f (D.c (j + 2))` and `f (D.c (j + 1))`. Let
`t j = Flow.levelCrossingTime φ f (b s) (w j)`. Then the level `inr s` of the levels
`Sum.elim lv b` is `f (φ (t j) (w j))`, and `φ (t j) (w j)` is the point on the level `b s` of the
broken trajectory that the points of `e q` on the levels `lv` record. -/
theorem IsBrokenEndChainsChart.sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, b s ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ s, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b s)
    (hw : ∀ j (hj : j < n), ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    (hwc : ∀ j < n, w j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    (hbw : ∀ j (hj : j < n), b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩ ∈
      Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1)))) :
    ∀ j (hj : j < n),
      Sum.elim lv b (.inr ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) =
          f (negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) (w j)) (w j)) ∧
        negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) (w j)) (w j) =
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
            (cond be (D.c (n + 1)) ye)
            ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)))
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) := by
  intro j hj
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (hw j hj ▸ D.exit_mem_chainOrbits _ _) (hwc j hj) (hbw j hj) (hb _)
    (hbc _)
  exact ⟨by rw [Sum.elim_inr, h₁], h₂.symm⟩

/-- **The level of the level coordinates before box `0`.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq` on
the levels `b`, if `bs = false` (the start `xs` a maximum), let the entrance point `pₛ` of box `0`
of the chain `e q` lie in `W^u(xs) ∩ W^s(D.c 1)`, with `b 0` strictly between `f (D.c 1)` and
`f xs`, and let `tₛ = -Flow.levelCrossingTime φ f (b 0) pₛ`. Then the level `inr 0` of the levels
`Sum.elim lv b` is `f (φ (-tₛ) pₛ)`, and `φ (-tₛ) pₛ` is the point on the level `b 0` of the
broken trajectory that the points of `e q` on the levels `lv` record. -/
theorem IsBrokenEndChainsChart.sumElim_inr_zero_eq_and_brokenTrajectoryLevelPoint_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {be : Bool} {k : ℕ}
    {hk : n + 1 = false.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G false be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f xs) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f xs),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {b : Fin (k + 1) → ℝ}
    (hb : b 0 ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f xs))
    (hbc : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b 0)
    (hpₛ : ((e q : Chains M (n + 1)).2.2 0).1 ∈ (negGradientFlow g hf).unstableSet xs ∩
      (negGradientFlow g hf).stableSet (D.c 1))
    (hb₀ : b 0 ∈ Ioo (f (D.c 1)) (f xs)) {tₛ : ℝ}
    (htₛ : tₛ = -(negGradientFlow g hf).levelCrossingTime f (b 0)
      ((e q : Chains M (n + 1)).2.2 0).1) :
    Sum.elim lv b (.inr 0) =
        f (negGradientFlow g hf (-tₛ) ((e q : Chains M (n + 1)).2.2 0).1) ∧
      negGradientFlow g hf (-tₛ) ((e q : Chains M (n + 1)).2.2 0).1 =
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f xs (cond be (D.c (n + 1)) ye)
          ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f xs)).domRestrict lv)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye)) (f xs))
          (b 0) := by
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (D.entrance_mem_chainOrbits _ _) hpₛ hb₀ hb hbc
  rw [htₛ, neg_neg]
  exact ⟨by rw [Sum.elim_inr, h₁], h₂.symm⟩

/-- **The level of the level coordinates after box `n`.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq` on
the levels `b`, if `be = false` (the end `ye` a minimum), let the exit point `pₑ` of box `n` of
the chain `e q` lie in `W^u(D.c (n + 1)) ∩ W^s(ye)`, with `b (Fin.last k)` strictly between `f ye`
and `f (D.c (n + 1))`, and let `tₑ = Flow.levelCrossingTime φ f (b (Fin.last k)) pₑ`. Then the
level `inr (Fin.last k)` of the levels `Sum.elim lv b` is `f (φ tₑ pₑ)`, and `φ tₑ pₑ` is the point
on the level `b (Fin.last k)` of the broken trajectory that the points of `e q` on the levels `lv`
record. -/
theorem IsBrokenEndChainsChart.sumElim_inr_last_eq_and_brokenTrajectoryLevelPoint_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + false.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs false a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ ye)
    (hdense : Ioo (f ye) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f ye) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {b : Fin (k + 1) → ℝ}
    (hb : b (Fin.last k) ∈ Ioo (f ye) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b (Fin.last k))
    (hpₑ : ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 ∈
      (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩ (negGradientFlow g hf).stableSet ye)
    (hbₙ : b (Fin.last k) ∈ Ioo (f ye) (f (D.c (n + 1)))) :
    Sum.elim lv b (.inr (Fin.last k)) =
        f (negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f (b (Fin.last k))
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2)
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2) ∧
      negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f (b (Fin.last k))
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2)
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 =
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs) ye
          ((lv ⁻¹' Ioo (f ye) (f (cond bs (D.c 1) xs))).domRestrict lv)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f ye) (f (cond bs (D.c 1) xs)))
          (b (Fin.last k)) := by
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (D.exit_mem_chainOrbits _ _) hpₑ hbₙ hb hbc
  exact ⟨by rw [Sum.elim_inr, h₁], h₂.symm⟩

end GluingTower

end BoxChainData

end SymplecticGeometry

end
