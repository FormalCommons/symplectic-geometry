/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Slice
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbits
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords

/-!
# The gluing through several boxes: the chains of the ends fill a neighbourhood

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `xs'` to `ye'` that it records, and `e` a chart of the
chains of the ends (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), as
`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` gives them. This file proves
that every broken trajectory from `xs'` to `ye'` near `u₀` is the record of a chain `e q`: the
records of the chains of the ends form a neighbourhood of `u₀`.

The proof puts together three steps. Near `u₀`, a broken trajectory `u` gives a chain through all
boxes with small box parameters that runs along the orbits of `u`
(`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`), with box parameter
`0` at an end with a box, and, at a minimum, with its last exit on the slice of the chains of the
ends
(`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_and_readUnstable_mem`).
That chain is moved along its orbits to a value of `P`
(`IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains`), which keeps a box parameter `0`
and the last exit point, and so lies in `BoxChainData.brokenEndChains`. The moved chain still runs
along `u`, so its points lie on the orbits of `u`, and its record is `u`
(`BoxChainData.chainLevelPoints_eq_of_mem_brokenTrajectorySpace`).

## Main results

* `IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart`: every broken
  trajectory near the record of the broken chain is the record of a chain of the ends.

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
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable}

/-- **The records of the chains of the ends form a neighbourhood of the broken one.** Let
`P (0, s, v₀)` be the chain broken along the trajectory of a gluing tower `ht` through `n + 1`
boxes, for the data `D'` of `D` with the fields `ρ₀`, `r`, `T` of the tower, and let `e` be a
surjective chart of the chains of the ends `D'.brokenEndChains G bs be a K`
(`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of the cube of the tower and `a > 0`.
Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and `ye' = ye`
otherwise, and let the points of `P (0, s, v₀)` on the levels `lv` record a broken trajectory
`u₀` from `xs'` to `ye'` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Let the critical
points of `f` be isolated, and assume the hypotheses of
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory`, those on `H₀` and
`S₀` for `bs` false. If `be` is true, let `v₀ = 0` and `K = {0}`; if `be` is false, let `v₀` and
`K` be as in
`IsGluingTower.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_and_readUnstable_mem`:
`v₀ ≠ 0`, `‖v₀‖ < r n`, `‖ι v₀‖ < ρ` for a radius `ρ` on which box `n` reads the unstable set
of `D.c (n + 1)` in `ker P`, and `K` the slice `{v | ι (v - v₀) ∈ H}` cut to a closed ball of
positive radius about `v₀`, `ι` the identification `unstableEquivKer`. For `v₀ = z₀`,
`BoxChainData.exists_homeomorph_brokenEndChains` returns the facts on `v₀` and `K` with
`ρ = ρ n`, and its hypothesis on `ye` is the reading of the unstable set on that radius.

Then every broken trajectory `u` from `xs'` to `ye'` near `u₀` is the record of a chain of the
ends: the points of `e q` on the levels `lv` are those of `u`, for some `q`. -/
theorem IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart
    {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
    {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hes : Function.Surjective e) (ha : 0 < a)
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye))
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0)) (hΓ : Γ 0 = D.baseDisc)
    (hy₀ : y₀ ∈ S₀) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0)) {H₀ : Submodule ℝ (D.B 0).stable}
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
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye)]
        D.chainLevelPoints (P (0, s, v₀)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)),
      ∃ q, D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) = u := by
  set φ := negGradientFlow g hf
  -- The move of `exists_eq_negGradientFlow_of_mem_paramChains`, by times `|t j| < 1`.
  obtain ⟨δ₁, hδ₁, N, hN, V, hV, hpart⟩ :=
    IsGluingTower.exists_eq_negGradientFlow_of_mem_paramChains hΦ ht one_pos
  -- Box parameters `< a / exp 2` stay `< a` after the move.
  set δ := min δ₁ (a / Real.exp (2 * 1))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos ha (Real.exp_pos _))
  have hN' : ∀ j : Fin (n + 1), 0 < (j : ℕ) → N j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).1 := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j'.succ = j :=
      ⟨⟨j - 1, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega)⟩
    rw [hb.entrance_succ_eq j']
    simpa only [Fin.val_succ] using hN j' j'.isLt
  set V' : ℕ → Set M := fun j ↦ if j < n then V j else univ
  have hV' : ∀ j : Fin (n + 1), V' j ∈ 𝓝 ((P (0, s, v₀)).2.2 j).2 := by
    intro j
    by_cases hj : (j : ℕ) < n
    · have hx := hb.exit_eq ⟨j, hj⟩
      simp only [Fin.castSucc_mk, Fin.eta] at hx
      simp only [V', hj, ↓reduceIte, hx]
      exact hV j hj
    · simp only [V', hj, ↓reduceIte, univ_mem]
  have hp : cond bs (D.c 1) xs ≠ D.c 1 → bs = false := by cases bs <;> simp
  have hH₀' := fun hne ↦ hH₀ (hp hne)
  have hS₀' := fun hne ↦ hS₀ (hp hne)
  -- Near `u₀`, a chain along the orbits of `u` with the conditions of the chains of the ends.
  have hex : ∀ᶠ u in 𝓝[φ.brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)]
      D.chainLevelPoints (P (0, s, v₀)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)),
      ∃ c : Chains M (n + 1),
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (n + 1) ∧
        (∀ j, c.2.1 j < δ) ∧ (∀ j : Fin (n + 1), 0 < (j : ℕ) → (c.2.2 j).1 ∈ N j) ∧
        (∀ j : Fin (n + 1), (c.2.2 j).2 ∈ V' j) ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∧
        D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye) u c ∧
        (bs = true → c.2.1 0 = 0) ∧ (be = true → c.2.1 (Fin.last n) = 0) ∧
        (D.B n).readUnstable (c.2.2 (Fin.last n)).2 ∈ K := by
    cases be with
    | true =>
      filter_upwards [ht.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory hb hisol he₀
        hΓ hy₀ hS₀r hH₀' hS₀' hΦ hρ₀ hρ₀r hnd hSt hUn hδ hN' hV' (N₀ := univ) univ_mem]
        with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hcs, hce⟩
      obtain ⟨hlast, hexit⟩ :=
        hce rfl (by rw [hv₀ rfl, Prod.mk_zero_zero, (D.B n).read_zero])
      refine ⟨c, hc, hcδ, hcN, hcV, hc0.1, hcu, fun hbs ↦ (hcs (by subst hbs; rfl)).1,
        fun _ ↦ hlast, ?_⟩
      rw [hK0 rfl, hexit, (D.B n).readUnstable_self]
      exact mem_singleton _
    | false =>
      obtain ⟨ρ, H, hU, hv₀r, hv₀ρ, hv₀0, hH, ε, hε, rfl⟩ := hK rfl
      filter_upwards [
        ht.eventually_exists_mem_paramChains_runsAlongBrokenTrajectory_and_readUnstable_mem
          hb hisol he₀ hΓ hy₀ hS₀r hH₀' hS₀' hΦ hρ₀ hρ₀r hnd hSt hUn hU hv₀r hv₀ρ hv₀0 hH hε hδ hN'
          hV' (N₀ := univ) univ_mem]
        with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hcs, _, hcK⟩
      exact ⟨c, hc, hcδ, hcN, hcV, hc0.1, hcu, fun hbs ↦ (hcs (by subst hbs; rfl)).1,
        fun h ↦ absurd h Bool.false_ne_true, hcK⟩
  filter_upwards [hex,
    IsGluingTower.eventually_exists_eq_c_of_brokenTrajectoryLevelPoint_eq hisol hb,
    self_mem_nhdsWithin] with u ⟨c, hc, hcδ, hcN, hcV, hc0, hcu, hbs0, hbe0, hcK⟩ hrest hu
  -- Move the chain along its orbits to a value of `P`.
  obtain ⟨t, -, htn, htε, hτ', y, hy, v, hv, hPv⟩ := hpart c hc
    (fun j ↦ (hcδ j).trans_le (min_le_left _ _)) hcN
    (fun j hj ↦ by simpa only [V', hj, ↓reduceIte] using hcV j) hc0
  have hc0' : ∀ j, 0 ≤ c.2.1 j := fun j ↦ (param_mem_of_mem_pieceChains _ hc j).1
  -- The move keeps the last exit point, and a box parameter `0`.
  have hlast : ((c.flowMove φ t).2.2 (Fin.last n)).2 = (c.2.2 (Fin.last n)).2 := by
    simp only [Chains.flowMove_snd_snd, Fin.val_last, htn (n + 1) (Nat.lt_succ_self n),
      Flow.map_zero_apply]
  have hmem : c.flowMove φ t ∈
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K := by
    refine (mem_brokenEndChains_iff _).2 ⟨?_,
      fun j _ ↦ ⟨Chains.flowMove_snd_fst_nonneg φ t (hc0' j),
        (Chains.flowMove_snd_fst_lt φ htε (hc0' j) ((hcδ j).trans_le (min_le_right _ _))).le⟩,
      fun hb' ↦ ?_, fun hb' ↦ ?_, hlast ▸ hcK⟩
    · -- A value of `P` on its cube lies in the closure of `G`.
      obtain ⟨e₀, he₀⟩ := ht.isGluingChart.isParamChart.exists_homeomorph
      have hq : ((c.flowMove φ t).2.1, y, v) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
          (S ×ˢ closedBall (0 : (D.B n).unstable)
            (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
        ⟨hτ', hy, hv⟩
      rw [← hPv, ← he₀ ⟨_, hq⟩]
      exact (e₀ ⟨_, hq⟩).property
    · simp only [Chains.flowMove_snd_fst, hbs0 hb', zero_mul]
    · simp only [Chains.flowMove_snd_fst, hbe0 hb', zero_mul]
  -- Its preimage under `e` records `u`.
  obtain ⟨q₀, hq₀⟩ := hes ⟨c.flowMove φ t, hmem⟩
  have hq₀c : (e q₀ : Chains M (n + 1)) = c.flowMove φ t := congrArg Subtype.val hq₀
  refine ⟨q₀, ?_⟩
  rw [← D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl]
  refine BoxChainData.chainLevelPoints_eq_of_mem_brokenTrajectorySpace
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q₀))
    (fun j ↦ hb.c_mem_criticalPoints j (by omega)) (he.runsAlongBroken ht.isGluingChart.le_one q₀)
    hb.lv_ne hu fun i ↦ ?_
  -- The orbits of a chain depend on the data only through the critical points `D.c`.
  have hi := IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory hb hu (hcu.flowMove t)
    hrest i
  rw [chainOrbits_def] at hi ⊢
  rwa [hq₀c]

end BoxChainData

end SymplecticGeometry

end
