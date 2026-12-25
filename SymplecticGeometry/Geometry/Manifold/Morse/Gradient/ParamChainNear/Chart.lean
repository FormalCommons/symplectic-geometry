/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Ends
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecordEq
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: a chart of the broken trajectories near a broken one

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `xs'` to `ye'` that it records, and `e` a
homeomorphism from the cube `[0, a] ^ k × (S × K)` onto the chains of the ends
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), as
`SymplecticGeometry.BoxChainData.exists_homeomorph_brokenEndChains` gives them. This file shows
that sending `q` to the broken trajectory whose orbits `e q` runs along, read through its points
on the levels (`SymplecticGeometry.BoxChainData.chainLevelPoints`), is a homeomorphism of the cube
onto a neighbourhood of `u₀` in the space of broken trajectories from `xs'` to `ye'`.

It puts together three results: the map is continuous
(`IsGluingTower.continuous_chainLevelPoints_brokenTrajectorySpace`), it is injective
(`IsGluingTower.eq_of_chainLevelPoints_eq`), and its image contains every broken trajectory near
`u₀` (`IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart`). Since the
cube is compact and the space of broken trajectories is Hausdorff, a continuous injection is a
closed embedding.

## Main results

* `IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`: the map from the
  cube to the broken trajectories is a closed embedding whose image is a neighbourhood of `u₀`
  among them.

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

/-- **The chains of the ends chart the broken trajectories near the broken one.** Let `P` be
the chart through `n + 1` boxes of a gluing tower `ht` over the base set `S₀`, for the data `D'`
of `D` with the fields `ρ₀`, `r`, `T` of the tower, with the entrance disc `Γ 0 = D.baseDisc`,
where the maps `Φ j` of `D` read the flow in their boxes, the critical points of `f` are
isolated, and the boxes satisfy the hypotheses of
`IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart`. Put
`xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and `ye' = ye`
otherwise, let the values `f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if
`bs` is false and `f ye < f (D.c (n + 1))` if `be` is false, and let the broken chain
`P (0, s, v₀)` record a broken trajectory `u₀` from `xs'` to `ye'` on the levels `lv`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Let `e` be a continuous surjective chart of
the chains of the ends `D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`)
on a cube `[0, a] ^ k × (S × K)` with `S` and `K` compact, whose partners are unique (as in
`IsGluingTower.eq_of_chainLevelPoints_eq`), with `S₀ = {y₀}` if `bs` is true, and with `v₀` and
`K` as in `IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart`.
`BoxChainData.exists_homeomorph_brokenEndChains` returns such a chart.

Then the map sending `q` to the points of `e q` on the levels `lv` is a closed embedding of the
cube, its image lies in the space of broken trajectories from `xs'` to `ye'`, and it is a
neighbourhood of `u₀` there: the map is a homeomorphism of the cube onto a neighbourhood of `u₀`
among the broken trajectories from `xs'` to `ye'`. -/
theorem IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin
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
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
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
    IsClosedEmbedding (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) ∧
      range (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) ⊆
        (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye) ∧
      range (fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
          (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) ∈
        𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
          (cond be (D.c (n + 1)) ye)]
          D.chainLevelPoints (P (0, s, v₀)) lv (f (cond be (D.c (n + 1)) ye))
            (f (cond bs (D.c 1) xs)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- A continuous injection of the compact cube into a Hausdorff space.
    have : CompactSpace ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) :=
      isCompact_iff_compactSpace.1
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (hSc.prod hKc))
    refine (IsGluingTower.continuous_chainLevelPoints D ht hΦ hb.c_mem_criticalPoints he hec
      hb.lv_ne).isClosedEmbedding fun q q' hqq' ↦ ?_
    exact IsGluingTower.eq_of_chainLevelPoints_eq D ht hΓ hΦ hb.c_mem_criticalPoints hS₀y₀ hK0
      he huniq hanti hxs hye hb.lv_ne
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hb.dense) hqq'
  · -- The two ends are distinct, since `f` is strictly larger at the first.
    have hlt : f (cond be (D.c (n + 1)) ye) < f (cond bs (D.c 1) xs) := by
      have hle : f (D.c (n + 1)) ≤ f (D.c 1) := by
        simpa using hanti.antitone (Fin.zero_le (Fin.last n))
      cases bs <;> cases be
      · exact (hye rfl).trans (hle.trans_lt (hxs rfl))
      · exact hle.trans_lt (hxs rfl)
      · exact (hye rfl).trans_le hle
      · have hn : 0 < n := by simp only [Bool.toNat_true] at hk; omega
        simpa using hanti (Fin.mk_lt_mk.2 hn : (0 : Fin (n + 1)) < Fin.last n)
    rintro _ ⟨q, rfl⟩
    exact IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace D ht hΦ
      hb.c_mem_criticalPoints he (fun h ↦ hlt.ne' (by rw [h])) hb.lv_ne q
  · -- Every broken trajectory near `u₀` is the record of a chain of the ends.
    filter_upwards [IsGluingTower.eventually_exists_chainLevelPoints_eq_of_isBrokenEndChainsChart
      he hes ha hb hisol he₀ hΓ hy₀ hS₀r hH₀ hS₀ hΦ hρ₀ hρ₀r hnd hSt hUn hv₀ hK0 hK]
      with u ⟨q, hq⟩
    exact ⟨q, hq⟩

end BoxChainData

end SymplecticGeometry

end
