/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Chart
import SymplecticGeometry.Dynamics.Flow.Stable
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

Finally the file gives the corner coordinates on the broken trajectories near the one that the
broken chain records. The coordinate `j : Fin k` of the cube is the box parameter of box
`bs.toNat + j` of `e q` (`BoxChainData.IsPadEndsChart`). Read on records, it is zero exactly when
the record passes through the critical point of that box: one direction is the second statement
above, and the other holds because otherwise the entrance point into the box runs across the level
of its critical point at a point that the flow moves
(`BoxChainData.RunsAlongBroken.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`).

## Main results

* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`: the two statements for every chain `e q` of
  the chart, under the hypotheses of
  `BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace` and the density of `lv`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`: on a level `b i` between the
  ends that is not a critical value, not necessarily one of `lv`, the point of the recorded broken
  trajectory is the point of `e q` on that level.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_sumElim_inl`,
  `SymplecticGeometry.BoxChainData.chainLevelPoints_sumElim_inr`: the points of a chain on the
  levels `Sum.elim lv lv'`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime`: on a level `β`
  between the ends, not necessarily one of `lv`, the recorded broken trajectory passes through the
  point where an orbit of the chain crosses `β`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq`,
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_zero_eq_and_brokenTrajectoryLevelPoint_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `sumElim_inr_last_eq_and_brokenTrajectoryLevelPoint_eq`: the levels of the level coordinates at
  the breaks, before box `0` and after box `n`, and the points at which they read the chains.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`: a chain of the chart whose
  record passes through the critical point of a box, strictly between the levels of the ends, has
  box parameter `0` there.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `param_eq_zero_iff_brokenTrajectoryLevelPoint_chainLevelPoints_eq`: the faces of the chart on
  records; the coordinate `j` of `q` is `0` if and only if the record of `e q` passes through the
  critical point `D.c (bs.toNat + j + 1)` of box `bs.toNat + j`.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`: the corner
  coordinates near the recorded broken trajectory `u₀`. The map `L` sending `q` to the record of
  `e q` is a homeomorphism of the cube onto a neighbourhood of `u₀`
  (`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`), and
  reading the corner factor of its inverse gives functions `τ j`, `j : Fin k`, continuous on that
  neighbourhood, with values in `[0, a]`, zero at `u₀`, and zero exactly at the broken
  trajectories that pass through the critical point `D.c (bs.toNat + j + 1)` of box
  `bs.toNat + j`.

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
@[simp]
theorem chainLevelPoints_sumElim_inl {i : ι} (hi : lv i ∈ Ioo a b) :
    D.chainLevelPoints c (Sum.elim lv lv') a b ⟨.inl i, hi⟩ =
      D.chainLevelPoints c lv a b ⟨i, hi⟩ :=
  D.chainLevelPoints_congr rfl

/-- On the levels `Sum.elim lv lv'`, the point of a chain at a level `inr i` is its point at `i`
on the levels `lv'`. -/
@[simp]
theorem chainLevelPoints_sumElim_inr {i : κ} (hi : lv' i ∈ Ioo a b) :
    D.chainLevelPoints c (Sum.elim lv lv') a b ⟨.inr i, hi⟩ =
      D.chainLevelPoints c lv' a b ⟨i, hi⟩ :=
  D.chainLevelPoints_congr rfl

end SumElim

section GluingTower

open Metric Topology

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

/-- **The chain point on a level is the point of the recorded broken trajectory there.** Under
the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let
`b : κ → ℝ` be further levels, and `b i` one of them strictly between `f ye'` and `f xs'` that is
not a critical value of `f`. Then for every point `q` of the cube, the point on the level `b i` of
the broken trajectory that the points of `e q` on the levels `lv` record is the point of `e q` at
`i` on the levels `b`. Only the level `b i` has to be regular; it need not be one of `lv`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints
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
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _))
    {κ : Type*} {b : κ → ℝ} {i : κ}
    (hbI : b i ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hbc : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ b i) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (b i) =
      D.chainLevelPoints (e q : Chains M (n + 1)) b (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) ⟨i, hbI⟩ := by
  -- The orbits of `e q` meet the level `b i`, so the point of `e q` there lies on them.
  obtain ⟨z, hz, hfz⟩ :=
    exists_mem_chainOrbits_apply_eq_of_runsAlongBroken
      (D := ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)) (hΦ.of_le ht.r_le)
      (BoxChainData.followsFlow_of_mem_pieceChains _
        (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
      (fun j ↦ hcrit j (by omega)) (he.runsAlongBroken ht.isGluingChart.le_one q)
      (Ioo_subset_Icc_self hbI) hbc
  rw [D.chainOrbits_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl] at hz
  obtain ⟨hmem, hfp⟩ := D.chainLevelPoints_spec (lv := b) (i := ⟨i, hbI⟩) ⟨z, hz, hfz⟩
  -- That point is not critical, so the flow moves it.
  have hmove : ∃ t, negGradientFlow g hf t
      (D.chainLevelPoints (e q : Chains M (n + 1)) b _ _ ⟨i, hbI⟩) ≠
        D.chainLevelPoints (e q : Chains M (n + 1)) b _ _ ⟨i, hbI⟩ := by
    by_contra! hfix
    exact hbc _ ((forall_negGradientFlow_eq_self_iff g hf).1 hfix) hfp
  have := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hcrit hne hdense hlv q hmem
    hmove (hfp ▸ hbI)
  rwa [hfp] at this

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
level strictly between `f c₂` and `f c₁` and strictly between `f ye'` and `f xs'`. Then the orbit
of `p` lies on the level `β` at its crossing time `τ = Flow.levelCrossingTime φ f β p`, and the
point on the level `β` of the broken trajectory that the points of `e q` on the levels `lv` record
is `φ τ p`. The level `β` need not be one of `lv`. -/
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
    (hβ' : β ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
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
  -- The point `φ τ p` lies in `W^u(c₁) ∩ W^s(c₂)` with `c₁ ≠ c₂`, so the flow moves it.
  have hmove : ∃ s, φ s (φ τ p) ≠ φ τ p :=
    Flow.exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne
      ⟨(Flow.apply_mem_unstableSet_iff φ τ).2 hpc.1, (Flow.apply_mem_stableSet_iff φ τ).2 hpc.2⟩
      (by rintro rfl; exact lt_irrefl _ (hβ.1.trans hβ.2))
  have := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hcrit hne hdense hlv q hz hmove
    (hτ ▸ hβ')
  rwa [hτ] at this

/-- **The levels of the level coordinates at the breaks.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let
`b : Fin (k + 1) → ℝ` be levels strictly between `f ye'` and `f xs'`, and for each break `j < n`
let `w j` be the exit point of box `j` of the chain `e q`, in `W^u(D.c (j + 1)) ∩ W^s(D.c (j + 2))`,
with the level `b s` of its segment
`s = j + 1 - bs.toNat` strictly between `f (D.c (j + 2))` and `f (D.c (j + 1))`. Let
`t j = Flow.levelCrossingTime φ f (b s) (w j)`. Then the level `inr s` of the levels
`Sum.elim lv b` is `f (φ (t j) (w j))`, and the point on the level `b s` of the broken trajectory
that the points of `e q` on the levels `lv` record is `φ (t j) (w j)`. -/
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
    (hw : ∀ j (hj : j < n), ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    (hwc : ∀ j < n, w j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    (hbw : ∀ j (hj : j < n), b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩ ∈
      Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1)))) :
    ∀ j (hj : j < n),
      Sum.elim lv b (.inr ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) =
          f (negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) (w j)) (w j)) ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
            (cond be (D.c (n + 1)) ye)
            ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
            (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)))
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) =
          negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f
            (b ⟨j + 1 - bs.toNat, by have := be.toNat_le; omega⟩) (w j)) (w j) := by
  intro j hj
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (hw j hj ▸ D.exit_mem_chainOrbits _ _) (hwc j hj) (hbw j hj) (hb _)
  exact ⟨by rw [Sum.elim_inr, h₁], h₂⟩

/-- **The level of the level coordinates before box `0`.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq` on
the levels `b`, if `bs = false` (the start `xs` a maximum), let the entrance point `pₛ` of box `0`
of the chain `e q` lie in `W^u(xs) ∩ W^s(D.c 1)`, with `b 0` strictly between `f (D.c 1)` and
`f xs`, and let `tₛ = -Flow.levelCrossingTime φ f (b 0) pₛ`. Then the level `inr 0` of the levels
`Sum.elim lv b` is `f (φ (-tₛ) pₛ)`, and the point on the level `b 0` of the broken trajectory
that the points of `e q` on the levels `lv` record is `φ (-tₛ) pₛ`. -/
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
    (hpₛ : ((e q : Chains M (n + 1)).2.2 0).1 ∈ (negGradientFlow g hf).unstableSet xs ∩
      (negGradientFlow g hf).stableSet (D.c 1))
    (hb₀ : b 0 ∈ Ioo (f (D.c 1)) (f xs)) {tₛ : ℝ}
    (htₛ : tₛ = -(negGradientFlow g hf).levelCrossingTime f (b 0)
      ((e q : Chains M (n + 1)).2.2 0).1) :
    Sum.elim lv b (.inr 0) =
        f (negGradientFlow g hf (-tₛ) ((e q : Chains M (n + 1)).2.2 0).1) ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f xs (cond be (D.c (n + 1)) ye)
          ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f xs)).domRestrict lv)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye)) (f xs))
          (b 0) =
        negGradientFlow g hf (-tₛ) ((e q : Chains M (n + 1)).2.2 0).1 := by
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (D.entrance_mem_chainOrbits _ _) hpₛ hb₀ hb
  rw [htₛ, neg_neg]
  exact ⟨by rw [Sum.elim_inr, h₁], h₂⟩

/-- **The level of the level coordinates after box `n`.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.sumElim_inr_eq_and_brokenTrajectoryLevelPoint_eq` on
the levels `b`, if `be = false` (the end `ye` a minimum), let the exit point `pₑ` of box `n` of
the chain `e q` lie in `W^u(D.c (n + 1)) ∩ W^s(ye)`, with `b (Fin.last k)` strictly between `f ye`
and `f (D.c (n + 1))`, and let `tₑ = Flow.levelCrossingTime φ f (b (Fin.last k)) pₑ`. Then the
level `inr (Fin.last k)` of the levels `Sum.elim lv b` is `f (φ tₑ pₑ)`, and the point on the
level `b (Fin.last k)` of the broken trajectory that the points of `e q` on the levels `lv` record
is `φ tₑ pₑ`. -/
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
    (hpₑ : ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 ∈
      (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∩ (negGradientFlow g hf).stableSet ye)
    (hbₙ : b (Fin.last k) ∈ Ioo (f ye) (f (D.c (n + 1)))) :
    Sum.elim lv b (.inr (Fin.last k)) =
        f (negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f (b (Fin.last k))
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2)
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2) ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs) ye
          ((lv ⁻¹' Ioo (f ye) (f (cond bs (D.c 1) xs))).domRestrict lv)
          (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f ye) (f (cond bs (D.c 1) xs)))
          (b (Fin.last k)) =
        negGradientFlow g hf ((negGradientFlow g hf).levelCrossingTime f (b (Fin.last k))
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2)
          ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 := by
  obtain ⟨h₁, h₂⟩ := he.brokenTrajectoryLevelPoint_chainLevelPoints_eq_levelCrossingTime ht hΦ
    hcrit hne hdense hlv q (D.exit_mem_chainOrbits _ _) hpₑ hbₙ hb
  exact ⟨by rw [Sum.elim_inr, h₁], h₂⟩

/-- **A chain of a chart whose record passes through the critical point of a box breaks there.**
Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let the
values `f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false, and let `j` be a box with `f (D.c (j + 1))` strictly
between `f ye'` and `f xs'`. If the point on the level `f (D.c (j + 1))` of the broken trajectory
that the points of `e q` on the levels `lv` record is `D.c (j + 1)`, then the box parameter of
`e q` at `j` is `0`. This is the converse of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`. -/
theorem IsBrokenEndChainsChart.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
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
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {j : Fin (n + 1)}
    (hfj : f (D.c (j + 1)) ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hc : (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1)) :
    (e q : Chains M (n + 1)).2.1 j = 0 := by
  -- The points of a chain depend on the data only through `D.c`.
  rw [← D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl] at hc
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hanti hxs hye hfj hc

/-- **The faces of a chart of the chains of the ends, read on records.** Let `e` be a chart of the
chains of the ends over the tower `ht`, with `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`, under the hypotheses `hxs`, `hye` on the ends and `hb` on the
broken chain `P (0, s, v₀)` of
`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`. Then the
coordinate `j : Fin k` of a point `q` of the cube is `0` if and only if the broken trajectory
recorded by the points of `e q` on the levels `lv` has the critical point `D.c (bs.toNat + j + 1)`
as its point on the level of that critical point. The coordinate `j` is the box parameter of box
`bs.toNat + j`, and the two directions are
`IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq` and
`IsBrokenEndChainsChart.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`.
-/
theorem IsBrokenEndChainsChart.param_eq_zero_iff_brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
    {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hΦ : D.ReadsFlow)
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) (j : Fin k) :
    (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 j = 0 ↔
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f (D.c (bs.toNat + j + 1))) = D.c (bs.toNat + j + 1) := by
  have hcrit := hb.c_mem_criticalPoints
  have hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye :=
    (Flow.mem_brokenTrajectorySpace.1 hb.mem_brokenTrajectorySpace).1
  have hpar : (e q : Chains M (n + 1)).2.1 (Fin.castLE (Nat.le.intro hk.symm)
      (Fin.natAdd bs.toNat j)) = (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 j := by
    rw [(isPadEndsChart_def.1 he.isPadEndsChart q).2.1, Fin.padEnds_natAdd]
  -- The critical point of box `bs + j` lies strictly between the levels of the ends.
  have hfj : f (D.c ((Fin.castLE (Nat.le.intro hk.symm) (Fin.natAdd bs.toNat j) : ℕ) + 1)) ∈
      Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) := by
    set i : Fin (n + 1) := Fin.castLE (Nat.le.intro hk.symm) (Fin.natAdd bs.toNat j) with hi
    have hbi : bs.toNat ≤ i := by simp [hi]
    have hie : (i : ℕ) + be.toNat ≤ n := by simp [hi]; omega
    constructor
    · cases be with
      | false => simpa using (hye rfl).trans_le (hb.strictAnti_c.antitone (Fin.le_last i))
      | true =>
        simpa using hb.strictAnti_c
          (by rw [Fin.lt_def, Fin.val_last]; simp at hie; omega : i < Fin.last n)
    · cases bs with
      | false => simpa using (hb.strictAnti_c.antitone (Fin.zero_le i)).trans_lt (hxs rfl)
      | true =>
        simpa using hb.strictAnti_c (by rw [Fin.lt_def, Fin.val_zero]; simp at hbi; omega : 0 < i)
  rw [← hpar]
  constructor
  · intro h0
    simpa using he.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq ht hΦ hcrit hne hb.dense
      hb.lv_ne q h0 (Ioo_subset_Icc_self hfj)
  · intro hc
    exact he.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hcrit hne
      hb.dense hb.lv_ne hb.strictAnti_c hxs hye q hfj (by simpa using hc)

/-- **The corner coordinates on the broken trajectories near a broken one.** Under the hypotheses
of `BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`, with
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, let
`L q = D.chainLevelPoints (e q) lv (f ye') (f xs')` be the broken trajectory recorded by the chain
`e q`, for `q` in the cube `[0, a] ^ k × (S × K)`, and `u₀ = L` of the broken chain `P (0, s, v₀)`.
Then there are a neighbourhood `N₀` of `u₀` in the space of broken trajectories from `xs'` to
`ye'`, contained in that space, and functions `τ j`, `j : Fin k`, on records such that:
* `τ j (L q)` is the coordinate `j` of the corner factor of `q`;
* each `τ j` is continuous on `N₀`, with values in `[0, a]` there;
* each `τ j` vanishes at `u₀`;
* on `N₀`, `τ j` vanishes exactly at the broken trajectories whose point on the level of the
  critical point `D.c (bs.toNat + j + 1)` is that critical point, that is, which break there.

The coordinate `j` of the cube is the box parameter of box `bs.toNat + j`, whose critical point is
`D.c (bs.toNat + j + 1)`. The functions `τ j` are read through the inverse of `L` on its image,
which is a homeomorphism (`Topology.IsEmbedding.toHomeomorph`). -/
theorem IsBrokenEndChainsChart.exists_cornerCoords
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
    {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hes : Function.Surjective e) (ha : 0 < a) (hSc : IsCompact S)
    (hKc : IsCompact K)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {y₀ : (D.B 0).stable} {s : Y} {v₀ : (D.B n).unstable}
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀y₀ : bs = true → S₀ = {y₀}) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0))
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : bs = false → S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀)
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)))
    (hSt : ∀ j ≤ n, (D.B j).StableSetOnFactor (r j))
    (hUn : ∀ j ≤ n, (D.B j).UnstableSetOnFactor (r j))
    (hv₀ : be = true → v₀ = 0) (hK0 : be = true → K = {0})
    (hK : be = false → ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
      (∀ v ∈ closedBall (0 : E) ρ, (D.B n).q.symm v ∈
        Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
      ‖v₀‖ < r n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
        ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
      ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε) :
    ∃ N₀ ∈ 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)]
        D.chainLevelPoints (P (0, s, v₀)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)),
      N₀ ⊆ (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye) ∧
      ∃ τ : Fin k → (lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) → M) →
          ℝ,
        (∀ q j, τ j (D.chainLevelPoints (e q : Chains M (n + 1)) lv
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) =
            (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 j) ∧
        (∀ j, ContinuousOn (τ j) N₀) ∧ (∀ j, ∀ u ∈ N₀, τ j u ∈ Icc 0 a) ∧
        (∀ j, τ j (D.chainLevelPoints (P (0, s, v₀)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs))) = 0) ∧
        ∀ j : Fin k, ∀ u ∈ N₀, (τ j u = 0 ↔
          (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
            (cond be (D.c (n + 1)) ye)
            ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
            u (f (D.c (bs.toNat + j + 1))) = D.c (bs.toNat + j + 1)) := by
  obtain ⟨hemb, hsub, hnhds⟩ :=
    IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin he hec hes ha hSc
      hKc huniq hxs hye hb hisol he₀ hΓ hy₀ hS₀y₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn hv₀ hK0 hK
  set L := fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
    (f (cond bs (D.c 1) xs))
  -- The coordinates read the corner factor of the inverse of `L` on its image.
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin k →
      (lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) → M) → ℝ,
      ∀ j u (hu : u ∈ range L), τ j u =
        (hemb.isEmbedding.toHomeomorph.symm ⟨u, hu⟩ : (Fin k → ℝ) × Y × (D.B n).unstable).1 j := by
    classical
    exact ⟨fun j u ↦ if hu : u ∈ range L then
      (hemb.isEmbedding.toHomeomorph.symm ⟨u, hu⟩ : (Fin k → ℝ) × Y × (D.B n).unstable).1 j
      else 0, fun j u hu ↦ by simp [hu]⟩
  have hτL : ∀ q j, τ j (L q) = (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 j := fun q j ↦ by
    rw [hτ j _ ⟨q, rfl⟩, hemb.isEmbedding.toHomeomorph_symm_apply]
  refine ⟨range L, hnhds, hsub, τ, hτL, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range L).domRestrict (τ j) = fun u ↦
        (hemb.isEmbedding.toHomeomorph.symm u : (Fin k → ℝ) × Y × (D.B n).unstable).1 j :=
      funext fun u ↦ hτ j u u.property
    rw [this]
    fun_prop
  · rintro j _ ⟨q, rfl⟩
    rw [hτL]
    exact q.property.1 j (mem_univ j)
  · -- The broken trajectory `u₀` is `L q₀` for some `q₀`, and it breaks at every box.
    obtain ⟨q₀, hq₀⟩ := mem_of_mem_nhdsWithin hb.mem_brokenTrajectorySpace hnhds
    rw [← hq₀, hτL,
      he.param_eq_zero_iff_brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hxs hye hb]
    -- `hq₀` with the local definition `L` unfolded.
    rw [show D.chainLevelPoints (e q₀ : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) = _ from hq₀]
    exact IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
      (Or.inr (Or.inr (Or.inr ⟨bs.toNat + j, by omega, rfl⟩)))
      ⟨hb.le_c ⟨bs.toNat + j, by omega⟩, hb.c_le ⟨bs.toNat + j, by omega⟩⟩
  · rintro j _ ⟨q, rfl⟩
    rw [hτL]
    exact he.param_eq_zero_iff_brokenTrajectoryLevelPoint_chainLevelPoints_eq ht hΦ hxs hye hb q j

end GluingTower

end BoxChainData

end SymplecticGeometry

end
