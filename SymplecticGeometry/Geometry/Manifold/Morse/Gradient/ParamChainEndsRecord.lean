/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The gluing through several boxes: the broken chain of the chains of the ends is a record

`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` returns a gluing tower
(`SymplecticGeometry.BoxChainData.IsGluingTower`) with its chart `P`, a chart `e` of the chains
of the ends (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), and the chain
`P (0, ι y₀, v₀)` broken along the trajectory. This file shows that this chain, with its points
on levels `lv` that are dense between the levels of the ends and avoid the critical values of
`f`, is a record in the sense of
`SymplecticGeometry.BoxChainData.IsGluingTower.IsBrokenChainRecord`.
The lemmas that build chains near the broken one, and the neighbourhood theorem of
`ParamChainNear/Ends.lean`, take that record as a hypothesis.

`BoxChainData.IsGluingTower.IsBrokenChainRecord` is defined in a file that imports
`ParamChainEnds.lean`, so the record is not a conclusion of
`BoxChainData.exists_homeomorph_brokenEndChains` itself: the theorem here takes as hypotheses the
facts that it assumes and returns.

The ends of the recorded broken trajectory differ, since `f` drops strictly along it: through the
boxes by `BoxChainData.IsGluingTower.IsBrokenChain.strictAnti_c`, from a maximum `xs` down to the
point read from `(y₀, 0)`, which is not critical, and from the last critical point down to a
minimum `ye` along the orbit of `x n`. Then the points of the broken chain on the levels `lv` lie
in the space of broken trajectories by
`BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`, since the broken chain is
the value of `e` at the corner `0` of the cube.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.isBrokenChainRecord_of_isBrokenEndChainsChart`:
  the chain broken along the trajectory, for the data of
  `BoxChainData.exists_homeomorph_brokenEndChains`, records a broken trajectory between the ends.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}

/-- **The level of the start of the broken chain lies strictly above that of the end.** Put
`xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye`
otherwise, with `n + 1 = bs.toNat + k + be.toNat`. If `P (0, s, v₀)` is the chain of the tower
broken along its trajectory, `(D.B 0).read (y₀, 0)` comes from `xs` and is not a critical
point of `f` when `bs` is false, and `(D.B n).read (0, v₀)` lies on the orbit of a point `x n`
that runs from `D.c (n + 1)` to `ye ≠ D.c (n + 1)` when `be` is false, then `f ye' < f xs'`. -/
theorem IsGluingTower.IsBrokenChain.apply_cond_lt_apply_cond
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hb : ht.IsBrokenChain y₀ s v₀) {bs be : Bool} {k : ℕ}
    (hk : n + 1 = bs.toNat + k + be.toNat) {xs ye : M}
    (hxs : bs = false → (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs ∧
      (D.B 0).read (y₀, 0) ∉ criticalPoints 𝓘(ℝ, E) f)
    (hye : be = false → x n ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ D.c (n + 1) ≠ ye ∧
      ∃ t, (D.B n).read (0, v₀) = negGradientFlow g hf t (x n)) :
    f (cond be (D.c (n + 1)) ye) < f (cond bs (D.c 1) xs) := by
  set φ := negGradientFlow g hf
  -- The levels of the critical points of the first and the last box.
  have hcn : f (D.c (n + 1)) ≤ f (D.c 1) := by
    simpa using hb.strictAnti_c.antitone (a := 0) (b := Fin.last n) (Fin.zero_le _)
  -- At a maximum, `f` drops strictly from `xs` to `D.c 1`, through `(D.B 0).read (y₀, 0)`.
  have hstart : bs = false → f (D.c 1) < f xs := fun hbs ↦ by
    obtain ⟨hu, hnc⟩ := hxs hbs
    have hanti := strictAnti_negGradientFlow_of_notMem_criticalPoints g hf hnc
    have h1 : f (D.c 1) ≤ f (φ 1 ((D.B 0).read (y₀, 0))) :=
      Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff φ 1).2
        hb.read_mem_stableSet) hf.continuous.continuousAt (antitone_negGradientFlow g hf _)
    have h2 : f (φ (-1) ((D.B 0).read (y₀, 0))) ≤ f xs :=
      Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff φ (-1)).2 hu)
        hf.continuous.continuousAt (antitone_negGradientFlow g hf _)
    have h3 := hanti (show (-1 : ℝ) < 1 by norm_num)
    exact h1.trans_lt (h3.trans_le h2)
  -- At a minimum, `f` drops strictly from `D.c (n + 1)` to `ye`, along the orbit of `x n`.
  have hend : be = false → f ye < f (D.c (n + 1)) := fun hbe ↦ by
    obtain ⟨hu, hs, hne, -⟩ := hye hbe
    have h := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hne
      ⟨hu, Flow.mem_stableSet.2 hs⟩
    exact h.1.trans h.2
  cases bs <;> cases be
  · exact (hend rfl).trans_le (hcn.trans_lt (hstart rfl)).le
  · exact hcn.trans_lt (hstart rfl)
  · exact (hend rfl).trans_le hcn
  · -- With a box at each end, there are at least two boxes.
    have hn : 0 < n := by simp at hk; omega
    simpa using hb.strictAnti_c (a := 0) (b := Fin.last n) (Fin.mk_lt_mk.2 hn)

/-- **The broken chain of the chains of the ends records a broken trajectory.** Let `P` be the
chart through `n + 1` boxes of a gluing tower `ht` along the points `x j`
(`BoxChainData.IsGluingTower`), for the data `D'` of `D` with the fields `ρ₀`, `r`, `T` of the
tower, where the maps `Φ j` of `D` read the flow in their boxes, and let `e` be a chart of the
chains of the ends `D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`) with
`0 ≤ a`. Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and
`ye' = ye` otherwise. Assume:
* the points `D.c (j + 1)`, `j ≤ n`, are critical; `(D.B 0).read (y₀, 0)` tends to `D.c 1`, and
  the points `(D.B n).read (0, v)` with `‖v‖ ≤ D.r n` come from `D.c (n + 1)`;
* for `j < n`, `x j` runs from `D.c (j + 1)` to `D.c (j + 2) ≠ D.c (j + 1)`;
* if `bs` is false, `(D.B 0).read (y₀, 0)` comes from `xs` and the derivative at `0` of the stable
  reading of its orbit is not `0`;
* if `be` is false, `x n` runs from `D.c (n + 1)` to `ye ≠ D.c (n + 1)`, and
  `(D.B n).read (0, v₀)` lies on its orbit;
* `s ∈ S`, `v₀ ∈ K`, and `P (0, s, v₀)` starts at `(D.B 0).read (y₀, 0)` moved back by `D.T 0`,
  leaves box `j < n` at `w j` and the last box at `(D.B n).read (0, v₀)`;
* the levels `lv` are dense between `f ye'` and `f xs'`, and none of them in between is a
  critical value of `f`.

Then `P (0, s, v₀)` is the chain broken along the trajectory, and its points on the levels `lv`
record a broken trajectory from `xs'` to `ye'` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`).
Besides those on the levels, each of these facts is a hypothesis or a conclusion of
`BoxChainData.exists_homeomorph_brokenEndChains`, or follows at once from one, for its tower,
`s = ι y₀`, and `v₀ = 0` if `be`, `v₀ = z₀` otherwise. -/
theorem IsGluingTower.isBrokenChainRecord_of_isBrokenEndChainsChart
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable}
    (hy₀ : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hUu : ∀ v : (D.B n).unstable, ‖v‖ ≤ D.r n →
      (D.B n).read (0, v) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1)) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e) (ha : 0 ≤ a)
    (hxs : bs = false → (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs)
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0)
    (hye : be = false → x n ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ D.c (n + 1) ≠ ye ∧
      ∃ t, (D.B n).read (0, v₀) = negGradientFlow g hf t (x n))
    (hs : s ∈ S) (hv₀ : v₀ ∈ K)
    (hfst : (P (0, s, v₀)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y₀, 0)))
    (hexit : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j)
    (hlast : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀))
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) :
    ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye) := by
  have hv₀r : v₀ ∈ closedBall 0 (r n) := he.subset_closedBall hv₀
  have hb : ht.IsBrokenChain y₀ s v₀ :=
    { s_mem := hs
      v₀_mem_closedBall := hv₀r
      exists_fst_eq := ⟨_, hfst⟩
      exit_eq := hexit
      exit_last_eq := hlast
      read_mem_stableSet := hy₀
      x_mem_unstableSet := hx
      tendsto_x := hx'
      c_ne := hcc
      read_mem_unstableSet := hUu v₀ ((mem_closedBall_zero_iff.1 hv₀r).trans (ht.r_le n)) }
  -- At a maximum, the point read from `(y₀, 0)` is not a rest point: its orbit moves.
  have hnc : bs = false → (D.B 0).read (y₀, 0) ∉ criticalPoints 𝓘(ℝ, E) f := fun hbs hc ↦ by
    have hfix := (forall_negGradientFlow_eq_self_iff g hf).2 hc
    refine hH₀ hbs ?_
    simp only [hfix, deriv_const]
  have hne := hb.apply_cond_lt_apply_cond hk (fun hbs ↦ ⟨hxs hbs, hnc hbs⟩) hye
  -- The broken chain is the value of `e` at the corner `0` of the cube.
  have hq : ((0 : Fin k → ℝ), s, v₀) ∈ (univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ha⟩, hs, hv₀⟩
  have he₀ : (e ⟨_, hq⟩ : Chains M (n + 1)) = P (0, s, v₀) := by
    rw [(isPadEndsChart_def.1 he.isPadEndsChart _).1, Fin.padEnds_zero]
  have hmem := IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace D ht hΦ hcrit he
    (fun h ↦ hne.ne (congrArg f h).symm) hlv ⟨_, hq⟩
  rw [he₀] at hmem
  refine
    { hb with
      c_mem_criticalPoints := hcrit
      p_eq_or := ?_
      q_eq_or := ?_
      dense := hdense
      lv_ne := hlv
      mem_brokenTrajectorySpace := hmem }
  · cases bs
    · exact Or.inr (hxs rfl)
    · exact Or.inl rfl
  · cases be
    · obtain ⟨-, hs, -, t, ht⟩ := hye rfl
      refine Or.inr ?_
      rw [ht, Flow.apply_mem_stableSet_iff]
      exact Flow.mem_stableSet.2 hs
    · exact Or.inl rfl

end BoxChainData

end SymplecticGeometry

end
