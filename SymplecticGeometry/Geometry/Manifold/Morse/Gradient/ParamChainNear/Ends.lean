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

The last theorem of the file applies this to the tower, the chart and the record that
`BoxChainData.exists_homeomorph_brokenEndChains_isBrokenChainRecord` returns, for the data `D`
with the entrance radius of box `0` lowered to `ρ₁`; the only hypotheses it adds to those of
`BoxChainData.exists_homeomorph_brokenEndChains` and the conditions on the levels are the
isolation of the critical points of `f` and the nondegeneracy of `D.c 1`.

## Main results

* `IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart`: every broken
  trajectory near the record of the broken chain is the record of a chain of the ends.
* `BoxChainData.exists_homeomorph_brokenEndChains_eventually_exists_chainLevelPoints_eq`: the
  same for the data that `BoxChainData.exists_homeomorph_brokenEndChains` builds, when the
  critical points of `f` are isolated and the first critical point `D.c 1` is nondegenerate.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
      have hq : ((c.flowMove φ t).2.1, y, v) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
          (S ×ˢ closedBall (0 : (D.B n).unstable)
            (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
        ⟨hτ', hy, hv⟩
      rw [← hPv]
      exact ht.isGluingChart.isParamChart.apply_mem_closure hq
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
  rwa [D.chainOrbits_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl, hq₀c]


variable (D) in
/-- **The records of the chains of the ends fill a neighbourhood of the broken trajectory.**
Under the hypotheses of `BoxChainData.exists_homeomorph_brokenEndChains`, for levels `lv` that
are dense between `f ye'` and `f xs'` and of which none in between is a critical value of `f`, where
`xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and `ye' = ye`
otherwise, and if moreover the critical points of `f` are isolated and the critical point
`D.c 1` is nondegenerate (both hold for a Morse function, by
`TauCeti.IsMorse.eventually_eq_of_mem_criticalPoints` and
`TauCeti.IsMorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero`), the conclusions of
`BoxChainData.exists_homeomorph_brokenEndChains_isBrokenChainRecord` hold (with the facts on `K`
and on the record after the homeomorphism `e`), and the records of the chains of the ends fill a
neighbourhood of the broken trajectory: every broken trajectory `u` from `xs'` to `ye'` near the
points of `P (0, ι y₀, v₀)` on the levels `lv`, for `v₀ = 0` if `be` and for the exit vector
`v₀ = z₀` on the last orbit otherwise, is the record on these levels of a chain `e q`. -/
theorem exists_homeomorph_brokenEndChains_eventually_exists_chainLevelPoints_eq
    (hMS : IsMorseSmaleGradient g f)
    (bs be : Bool) {n k : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat)
    (hc : ∀ j ≤ n, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (D.c (j + 1)) = 0)
    (hnd : ∀ j < n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind : ∀ j < n, 0 < manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)))
    (hind' : ∀ j < n, manifoldMorseIndex 𝓘(ℝ, E) f (D.c (j + 1 + 1)) < Module.finrank ℝ E)
    {ρ ρ' : ℕ → ℝ} (hρ : ∀ j < n, 0 < ρ j) (hρ' : ∀ j < n, 0 < ρ' j)
    (hρq : ∀ j < n, closedBall (0 : E) (ρ j) ⊆ (D.B j).q.target)
    (hU : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ j),
      ((D.B j).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)) ↔
        (D.B j).P w = 0))
    (hρq' : ∀ j < n, closedBall (0 : E) (ρ' j) ⊆ (D.B (j + 1)).q.target)
    (hS' : ∀ j < n, ∀ w ∈ closedBall (0 : E) (ρ' j),
      ((D.B (j + 1)).q.symm w ∈ Flow.stableSet (negGradientFlow g hf) (D.c (j + 1 + 1)) ↔
        w ∈ range (D.B (j + 1)).P))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hΦ : D.ReadsFlow) (hr : ∀ j < n, 0 < D.r (j + 1))
    (hread : ∀ j ≤ n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (D.B j).q.target)
    (hSs : ∀ j ≤ n, ∀ y : (D.B j).stable, ‖y‖ ≤ D.r j →
      (D.B j).read (y, 0) ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hUu : ∀ j ≤ n, ∀ y : (D.B j).unstable, ‖y‖ ≤ D.r j →
      (D.B j).read (0, y) ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hrρ : ∀ j < n, MapsTo (D.B j).addL
      (closedBall (0 : (D.B j).stable) (D.r j) ×ˢ closedBall (0 : (D.B j).unstable) (D.r j))
      (closedBall 0 (ρ j)))
    (hrρ' : ∀ j < n, MapsTo (D.B (j + 1)).addL
      (closedBall (0 : (D.B (j + 1)).stable) (D.r (j + 1)) ×ˢ
        closedBall (0 : (D.B (j + 1)).unstable) (D.r (j + 1)))
      (closedBall 0 (ρ' j)))
    (hrρn : be = false → MapsTo (D.B n).addL
      (closedBall (0 : (D.B n).stable) (D.r n) ×ˢ closedBall (0 : (D.B n).unstable) (D.r n))
      (closedBall 0 (ρ n)))
    (hSt₀ : (D.B 0).StableSetOnFactor (D.r 0))
    (hUnn : be = true → (D.B n).UnstableSetOnFactor (D.r n))
    (hΦ₀ : IsBoxFlow (D.Φ 0) (D.r 0))
    {σ : ℝ≥0} (hΦs : FlowBoxEstimates (D.Φ 0) (D.r 0) σ)
    {κ ε : ℝ≥0} {L : (D.B 0).unstable ≃L[ℝ] (D.B 0).unstable}
    (hΦ₁ : SlabBoxEstimates (D.Φ 0 1) (D.r 0) κ ε L)
    {θ : ℝ≥0} (hκ : κ < 1) (hθ : 1 < θ)
    (hθσ : θ + ε * (1 + σ) ≤ ‖(L.symm : (D.B 0).unstable →L[ℝ] (D.B 0).unstable)‖₊⁻¹)
    (hσ : κ * σ + ε ≤ θ * σ) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hflow : ∀ j < n, ∀ᶠ δ in 𝓝[>] 0, IsBoxFlow (D.Φ (j + 1)) δ)
    (hest : ∀ j < n, ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0)
      (L : (D.B (j + 1)).unstable ≃L[ℝ] (D.B (j + 1)).unstable),
      κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
      θ + ε * (1 + S₁) ≤
        ‖(L.symm : (D.B (j + 1)).unstable →L[ℝ] (D.B (j + 1)).unstable)‖₊⁻¹ ∧
      κ * S₁ + ε ≤ θ * S₁ ∧
      ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates (D.Φ (j + 1)) δ S₁ ∧
        SlabBoxEstimates (D.Φ (j + 1) 1) δ κ ε L)
    {x : ℕ → M} (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hΓ : Γ 0 = D.baseDisc)
    {y₀ : (D.B 0).stable} (hy₀ : y₀ ≠ 0) (hy₀r : ‖y₀‖ < D.r 0) {xs : M}
    (hxs : bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f xs ∧
      manifoldMorseIndex 𝓘(ℝ, E) f xs = Module.finrank ℝ E ∧
      (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target ∧
      (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).unstableSet xs)
    (H₀ : Submodule ℝ (D.B 0).stable)
    (hH₀ : bs = false →
      deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠ 0 ∧
      IsCompl (ℝ ∙ deriv (fun t ↦
        (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    {ye : M}
    (hye : be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f ye ∧
      manifoldMorseIndex 𝓘(ℝ, E) f ye = 0 ∧
      x n ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) ∧
      Tendsto (fun t ↦ negGradientFlow g hf t (x n)) atTop (𝓝 ye) ∧ 0 < ρ n ∧
      (∀ w ∈ closedBall (0 : E) (ρ n),
        (D.B n).q.symm w ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) →
          (D.B n).P w = 0) ∧ D.c (n + 1) ≠ ye)
    {I : Type*} {lv : I → ℝ}
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hnd₁ : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c 1)) :
    ∃ (ρ₁ : ℝ) (ρ₀' r' T' : ℕ → ℝ)
      (Γ' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable →
        (D.B j).stable)
      (w : ℕ → M) (S₀ : Set (D.B 0).stable) (Y : Type u) (_ : TopologicalSpace Y) (S : Set Y)
      (ι : (D.B 0).stable → Y) (b : ℝ) (G : Set (Chains M (n + 1)))
      (P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1))
      (X : Type u) (_ : TopologicalSpace X) (A : Set X) (m : (Fin (n + 1) → ℝ) × Y → X)
      (μ : Chains M (n + 1) → X) (γ : X → (D.B n).unstable → (D.B n).stable)
      (h : X → ℝ → (D.B n).unstable → (D.B n).stable) (T₀ a : ℝ) (K : Set (D.B n).unstable),
      0 < ρ₁ ∧ ρ₁ ≤ D.ρ₀ 0 ∧
      ∃ ht : ({ D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ } : BoxChainData g hf).IsGluingTower x S₀
        w ρ₀' r' T' Γ' n b S G P A m μ γ h T₀,
      Γ' 0 = ({ D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ } : BoxChainData g hf).baseDisc ∧
      IsCompact S₀ ∧ y₀ ∈ S₀ ∧ S₀ ⊆ closedBall 0 (D.r 0) ∧ (bs = true → S₀ = {y₀}) ∧
      (bs = false → S₀ ⊆ {y | y - y₀ ∈ H₀} ∧ S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) ∧
      (∀ y ∈ S₀, ι y ∈ S ∧ ∀ v ∈ closedBall (0 : (D.B n).unstable) (r' n),
        (P (0, ι y, v)).1 = negGradientFlow g hf (-D.T 0) ((D.B 0).read (y, 0)) ∧
        ((P (0, ι y, v)).2.2 0).1 = (D.B 0).read (y, 0) ∧
        (∀ j : Fin n, ((P (0, ι y, v)).2.2 j.castSucc).2 = w j) ∧
        ((P (0, ι y, v)).2.2 (Fin.last n)).2 = (D.B n).read (0, v)) ∧
      (∀ j ≤ n, (D.B j).StableSetOnFactor (r' j) ∧ (D.B j).UnstableSetOnFactor (r' j)) ∧
      0 < a ∧ IsCompact S ∧ IsCompact K ∧
      ∃ e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) ≃ₜ
          ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).brokenEndChains G bs
            be a K,
        ({ D with ρ₀ := ρ₀', r := r', T := T' } : BoxChainData g hf).IsBrokenEndChainsChart Γ' P
          hk b xs ye e ∧
        (∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
            (e q' : Chains M (n + 1)) =
              (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
                ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q) ∧
        (be = true → K = {0} ∧
          ht.IsBrokenChainRecord y₀ (ι y₀) 0 lv (cond bs (D.c 1) xs) (cond be (D.c (n + 1)) ye) ∧
          ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
              (cond be (D.c (n + 1)) ye)]
            D.chainLevelPoints (P (0, ι y₀, 0)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)),
            ∃ q, D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) = u) ∧
        (be = false → ∃ (z₀ : (D.B n).unstable) (t ε : ℝ)
          (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
          (D.B n).read (0, z₀) = negGradientFlow g hf t (x n) ∧ ‖z₀‖ < r' n ∧
          ‖((D.B n).unstableEquivKer z₀ : E)‖ < ρ n ∧ z₀ ≠ 0 ∧ 0 < ε ∧
          IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
            ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, z₀))) - z₀)) 0) H ∧
          K = {v | (D.B n).unstableEquivKer (v - z₀) ∈ H} ∩ closedBall z₀ ε ∧
          ht.IsBrokenChainRecord y₀ (ι y₀) z₀ lv (cond bs (D.c 1) xs)
            (cond be (D.c (n + 1)) ye) ∧
          ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
              (cond be (D.c (n + 1)) ye)]
            D.chainLevelPoints (P (0, ι y₀, z₀)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)),
            ∃ q, D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) = u) := by
  obtain ⟨ρ₁, ρ₀', r', T', Γ', w, S₀, Y, _, S, ι, b, G, P, X, _, A, m, μ, γ, h, T₀, a, K, hρ₁,
      hρ₁le, ht, hΓ', hS₀c, hy₀S₀, hS₀r, hS₀t, hS₀f, hbr, hfac, ha, hSc, hKc, hK0, hKz, e, he,
      heq⟩ :=
    D.exists_homeomorph_brokenEndChains_isBrokenChainRecord hMS bs be hk hc hnd hind hind' hρ hρ'
      hρq hU hρq' hS' hcc hΦ hr hread hSs hUu hrρ hrρ' hrρn hSt₀ hUnn hΦ₀ hΦs hΦ₁ hκ hθ hθσ hσ
      hρ₀ hρ₀r hflow hest hx hx' hΓ hy₀ hy₀r hxs H₀ hH₀ hye hdense hlv
  have hρ₁' : ({ D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ } : BoxChainData g hf).ρ₀ 0 = ρ₁ :=
    Function.update_self 0 ρ₁ D.ρ₀
  have hnd' : ∀ j ≤ n, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c (j + 1)) := by
    rintro (_ | j) hj
    · exact hnd₁
    · exact hnd j (by omega)
  -- The neighbourhood theorem of the chains of the ends, at the exit vector `v₀` of the record.
  have hnbhd (v₀ : (D.B n).unstable) (hv₀r : v₀ ∈ closedBall 0 (r' n))
      (hb : ht.IsBrokenChainRecord y₀ (ι y₀) v₀ lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye))
      (hv₀ : be = true → v₀ = 0)
      (hK : be = false → ∃ (ρ : ℝ) (H : Submodule ℝ (LinearMap.ker ((D.B n).P : E →ₗ[ℝ] E))),
        (∀ v ∈ closedBall (0 : E) ρ, (D.B n).q.symm v ∈
          Flow.unstableSet (negGradientFlow g hf) (D.c (n + 1)) → (D.B n).P v = 0) ∧
        ‖v₀‖ < r' n ∧ ‖((D.B n).unstableEquivKer v₀ : E)‖ < ρ ∧ v₀ ≠ 0 ∧
        IsCompl (ℝ ∙ deriv (fun t ↦ (D.B n).unstableEquivKer
          ((D.B n).readUnstable (negGradientFlow g hf t ((D.B n).read (0, v₀))) - v₀)) 0) H ∧
        ∃ ε > 0, K = {v | (D.B n).unstableEquivKer (v - v₀) ∈ H} ∩ closedBall v₀ ε) :
      ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye)]
        D.chainLevelPoints (P (0, ι y₀, v₀)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)),
        ∃ q, D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)) = u := by
    have hnb := ht.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart he
      e.surjective ha hb hisol ((hbr y₀ hy₀S₀).2 v₀ hv₀r).2.1 hΓ' hy₀S₀ hS₀r hH₀
      (fun hbs ↦ (hS₀f hbs).2) (hΦ.of_le fun _ ↦ le_rfl) (by rw [hρ₁']; exact hρ₁)
      (by rw [hρ₁']; exact hρ₁le.trans hρ₀r) hnd' (fun j hj ↦ (hfac j hj).1)
      (fun j hj ↦ (hfac j hj).2) hv₀ (fun hbe ↦ (hK0 hbe).1) hK
    simpa only [chainLevelPoints_eq_of_c_eq (D := D)
      (D' := { D with ρ₀ := Function.update D.ρ₀ 0 ρ₁ }) rfl] using hnb
  refine ⟨ρ₁, ρ₀', r', T', Γ', w, S₀, Y, inferInstance, S, ι, b, G, P, X, inferInstance, A, m, μ,
    γ, h, T₀, a, K, hρ₁, hρ₁le, ht, hΓ', hS₀c, hy₀S₀, hS₀r, hS₀t, hS₀f, hbr, hfac, ha, hSc, hKc,
    e, he, heq, fun hbe ↦ ⟨(hK0 hbe).1, (hK0 hbe).2,
      hnbhd 0 (he.subset_closedBall (by rw [(hK0 hbe).1]; exact mem_singleton _)) (hK0 hbe).2
        (fun _ ↦ rfl) fun h ↦ by simp [hbe] at h⟩, fun hbe ↦ ?_⟩
  obtain ⟨z₀, t, ε, H, hz₀, hz₀r, hz₀ρ, hz₀0, hε, hH, hK, hb⟩ := hKz hbe
  refine ⟨z₀, t, ε, H, hz₀, hz₀r, hz₀ρ, hz₀0, hε, hH, hK, hb,
    hnbhd z₀ (mem_closedBall_zero_iff.2 hz₀r.le) hb (fun h ↦ by simp [hbe] at h) fun _ ↦
      ⟨ρ n, H, (hye hbe).2.2.2.2.2.1, hz₀r, hz₀ρ, hz₀0, hH, ε, hε, hK⟩⟩

end BoxChainData

end SymplecticGeometry

end
