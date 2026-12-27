/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelPoint
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transition

/-!
# The gluing through several boxes: equal points on finitely many levels give the same chain

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, let `ht`
be a tower of charts through `n + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`) with
exit points `w` and transition times `T`, and let `e` be a continuous chart of the chains of the
ends over it (`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), with a point
`q₀ = (0, w₀)` of its cube whose chain leaves box `j` at `w j` for every break `j < n`.

`SymplecticGeometry.BoxChainData.IsGluingTower.eq_of_chainLevelPoints_eq` recovers the point `q`
of the cube from the points of the chain `e q` on a dense set of levels. This file recovers it,
near `q₀` and among the points with the same box parameters, from the points on finitely many
levels: the regular levels `lv (i j)` at the breaks `j < n`, a level `lv iₛ` before box `0` when
the start is not a box (`bs = false`), and a level `lv iₑ` after box `n` when the end is not a box
(`be = false`).

The argument reads every entrance and exit point of `e q` off these points. Near `q₀`, the exit
point from box `j` and the entrance point into box `j + 1` are fixed transitions of the point on
the level of the break `j`
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`). At an
end that is not a box, the entrance point into box `0`, or the exit point from box `n`, lies on a
transverse section `σ`, and the reverse transition to that section carries the point on the end
level back to it
(`eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source`).
At an end that is a box, all chains of the chart share that point
(`BoxChainData.IsGluingTower.fst_eq_and_snd_snd_zero_fst_eq_of_isBrokenEndChainsChart`,
`BoxChainData.IsGluingTower.snd_last_snd_eq_c_of_isBrokenEndChainsChart`). The
first point of a chain is carried to its entrance point into box `0` by the flow, so it agrees too,
and the box parameters of `e q` are those of `q`. So `e q = e q'`, and the uniqueness of the
partners of the chart, for the times `0`, gives `q = q'`.

This is the injectivity of the level charts near a broken trajectory, in the gluing of broken
gradient trajectories ([Wehrheim2012], §2), once the slope bound of
`SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_infDist_sub_tangentConeAt_le` has made
the points on these levels agree.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_eq_of_chainLevelPoints_eq`: near
  `q₀`, two points of the cube with the same box parameters whose chains have the same points on
  the finitely many levels are equal.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

namespace IsGluingTower

/-- **Equal points on finitely many levels give the same point of the cube.** Let `ht` be a chart
of the induction through `n + 1` boxes (`BoxChainData.IsGluingTower`) over the base set `S₀`,
with exit points `w`, radii `r`, transition times `T` and chart `P`, for the data `D'` of `D`
with the fields `ρ₀`, `r` and `T`, with the entrance disc `Γ 0 = D.baseDisc` at box `0`, where the
maps `Φ j` of `D` read the flow in their boxes and the boxes sit at critical points. Let `e` be a
continuous chart of the chains of the ends `D'.brokenEndChains G bs be a K`
(`BoxChainData.IsBrokenEndChainsChart`), with `S₀ = {y₀}` if `bs` and `K = {0}` if `be`, whose
partners are unique as in `BoxChainData.IsGluingTower.eq_of_chainLevelPoints_eq`, and let
`q₀ = (0, w₀)` be a point of its cube whose chain leaves box `j` at `w j` for every `j < n`.

At each break `j < n`, let `pr j`, `H j`, `ℓ j` be section data with the properties assumed by
`BoxChainData.IsGluingTower.exists_chainLevelPoints_eq_flowTransition`, and let `lv (i j)` be a
regular level equal to `f (φ (t j) (w j))`. When `bs = false`, let `lv iₛ` be a regular level
equal to `f (φ (-tₛ) oₛ)`, where `oₛ = (D.B 0).read (yₛ, 0)` is the entrance point of `e q₀`
into box `0`, and let `σₛ` be `C¹` at `oₛ`, moved with nonzero speed by the orbit of `oₛ` and
constant on the entrance points of `e q` into box `0` for `q` near `q₀`. When `be = false`, let
`lv iₑ`, `oₑ = (D.B n).read (0, zₑ)`, `tₑ` and `σₑ` be the same data for the exit point from
box `n`, with `lv iₑ = f (φ tₑ oₑ)`.

Then there are `a₁ > 0` and a neighbourhood `N` of `w₀` such that two points `q = (τ, w')` and
`q' = (τ, w'')` of the cube with the same box parameters `τ ∈ [0, a₁] ^ k` and `w', w'' ∈ N` are
equal as soon as the chains `e q` and `e q'` have the same point on each level `lv (i j)`,
`j < n`, on `lv iₛ` when `bs = false`, and on `lv iₑ` when `be = false`. -/
theorem exists_forall_eq_of_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hΦ : D.ReadsFlow) (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {y₀ : (D.B 0).stable} (hS₀ : bs = true → S₀ = {y₀}) (hK : be = true → K = {0}) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    {ι : Type*} {lv : ι → ℝ}
    {i : ℕ → lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ j < n, ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv (i j))
    {W : ℕ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    {pr : ∀ j, (D.B (j + 1)).stable → W j} {H : ∀ j, Submodule ℝ (W j)}
    {ℓ : ∀ j, W j →L[ℝ] ℝ}
    (hℓH : ∀ j < n, ∀ y,
      ℓ j (pr j ((D.B (j + 1)).readStable y)) = 0 ↔ pr j ((D.B (j + 1)).readStable y) ∈ H j)
    (hℓ0 : ∀ j < n,
      ℓ j (pr j ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ∀ j < n, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ j (pr j ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : ∀ j < n, deriv (fun s ↦ ℓ j (pr j ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ j (hj : j < n), ∀ q ∈ paramCube (Icc 0 a₀) S (r n),
      pr j ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H j)
    {t : ℕ → ℝ} (hi : ∀ j < n, lv (i j) = f (negGradientFlow g hf (t j) (w j)))
    {q₀ : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (hq₀τ : (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).1 = 0)
    (hq₀ : ∀ j (hj : j < n), ((e q₀ : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = w j)
    {iₛ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {yₛ : (D.B 0).stable} {σₛ : M → ℝ} {tₛ : ℝ}
    (hfirst : bs = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₛ) ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((D.B 0).read (yₛ, 0)) ∧
      deriv (fun s ↦ σₛ (negGradientFlow g hf s ((D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
      lv iₛ = f (negGradientFlow g hf (-tₛ) ((D.B 0).read (yₛ, 0))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 0).1 = (D.B 0).read (yₛ, 0) ∧
      ∀ᶠ q in 𝓝 q₀, σₛ ((e q : Chains M (n + 1)).2.2 0).1 = σₛ ((D.B 0).read (yₛ, 0)))
    {iₑ : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    {zₑ : (D.B n).unstable} {σₑ : M → ℝ} {tₑ : ℝ}
    (hlast : be = false → (∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv iₑ) ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((D.B n).read (0, zₑ)) ∧
      deriv (fun s ↦ σₑ (negGradientFlow g hf s ((D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
      lv iₑ = f (negGradientFlow g hf tₑ ((D.B n).read (0, zₑ))) ∧
      ((e q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (D.B n).read (0, zₑ) ∧
      ∀ᶠ q in 𝓝 q₀,
        σₑ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((D.B n).read (0, zₑ))) :
    ∃ a₁ > 0, ∃ N ∈ 𝓝 (q₀ : (Fin k → ℝ) × Y × (D.B n).unstable).2,
      ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _),
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × Y × (D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × Y × (D.B n).unstable).1 l ≤ a₁) →
        (q : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (q' : (Fin k → ℝ) × Y × (D.B n).unstable).2 ∈ N →
        (∀ j < n,
          D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j) =
            D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) (i j)) →
        (bs = false →
          D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) iₛ =
            D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) iₛ) →
        (be = false →
          D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) iₑ =
            D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
              (f (cond bs (D.c 1) xs)) iₑ) →
        q = q' := by
  set L := fun (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) ↦
    D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs))
  -- The entrance and exit points of `e q` depend continuously on `q`.
  have hcont : Continuous fun q ↦ (e q : Chains M (n + 1)) := continuous_subtypeVal.comp hec
  have hentc (j : Fin (n + 1)) : Continuous fun q ↦ ((e q : Chains M (n + 1)).2.2 j).1 :=
    continuous_fst.comp ((continuous_apply j).comp (continuous_snd.comp
      (continuous_snd.comp hcont)))
  have hexc (j : Fin (n + 1)) : Continuous fun q ↦ ((e q : Chains M (n + 1)).2.2 j).2 :=
    continuous_snd.comp ((continuous_apply j).comp (continuous_snd.comp
      (continuous_snd.comp hcont)))
  -- At a break `j < n`, near `q₀`, the exit point from box `j` and the entrance point into box
  -- `j + 1` are fixed functions (transitions) of the point on the level of the break.
  have hbreak : ∀ j : Fin n, ∃ F F' : M → M, ∀ᶠ q in 𝓝 q₀,
      ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 = F (L q (i j)) ∧
        ((e q : Chains M (n + 1)).2.2 ⟨j + 1, by omega⟩).1 = F' (L q (i j)) := fun ⟨j, hj⟩ ↦ by
    obtain ⟨U, hU, hUq⟩ := ht.exists_chainLevelPoints_eq_flowTransition hΦ hcrit he (hlv j hj) hj
      (hℓH j hj) (hℓ0 j hj) (hℓ j hj) (hv j hj) (hPk j hj) (hi j hj)
    have hq : ∀ᶠ q in 𝓝 q₀, ((e q : Chains M (n + 1)).2.2 ⟨j, by omega⟩).2 ∈ U :=
      ((hexc ⟨j, by omega⟩).tendsto q₀).eventually (by rwa [hq₀ j hj])
    exact ⟨_, _, hq.mono fun q hq ↦ (hUq q hq).2.2⟩
  -- Before box `0`, when the start is not a box, near `q₀`, the entrance point into box `0` is
  -- the reverse transition to the section `σₛ` of the point on the level `lv iₛ`.
  have hstart : ∃ F : M → M, ∀ᶠ q in 𝓝 q₀, bs = false →
      ((e q : Chains M (n + 1)).2.2 0).1 = F (L q iₛ) := by
    by_cases hbs : bs = false
    · obtain ⟨hlvₛ, hσ, hσv, hiₛ, hq₀ₛ, hpσ⟩ := hfirst hbs
      obtain ⟨U, hU, hUq⟩ := ht.exists_chainLevelPoints_eq_flowTransition_of_entrance hΦ hcrit he
        hlvₛ 0 _ hiₛ
      have hp : Tendsto (fun q ↦ ((e q : Chains M (n + 1)).2.2 0).1) (𝓝 q₀)
          (𝓝 ((D.B 0).read (yₛ, 0))) := by
        rw [← hq₀ₛ]
        exact (hentc 0).tendsto q₀
      obtain hR := (hp.eventually hU).mono fun q hq ↦ (hUq q hq).2
      exact ⟨_, (eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source g hf hp
        hσ hσv (fun hz ↦ hlvₛ _ hz hiₛ.symm) hR hpσ).mono fun q hq _ ↦ hq.1⟩
    · exact ⟨id, Eventually.of_forall fun _ h ↦ absurd h hbs⟩
  -- After box `n`, when the end is not a box, near `q₀`, the exit point from box `n` is the
  -- reverse transition to the section `σₑ` of the point on the level `lv iₑ`.
  have hend : ∃ F : M → M, ∀ᶠ q in 𝓝 q₀, be = false →
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = F (L q iₑ) := by
    by_cases hbe : be = false
    · obtain ⟨hlvₑ, hσ, hσv, hiₑ, hq₀ₑ, hpσ⟩ := hlast hbe
      obtain ⟨U, hU, hUq⟩ := ht.exists_chainLevelPoints_eq_flowTransition_of_exit hΦ hcrit he
        hlvₑ (Fin.last n) _ hiₑ
      have hp : Tendsto (fun q ↦ ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2) (𝓝 q₀)
          (𝓝 ((D.B n).read (0, zₑ))) := by
        rw [← hq₀ₑ]
        exact (hexc (Fin.last n)).tendsto q₀
      obtain hR := (hp.eventually hU).mono fun q hq ↦ (hUq q hq).2
      exact ⟨_, (eventually_eq_flowTransition_neg_mgradient_and_mem_extChartAt_source g hf hp
        hσ hσv (fun hz ↦ hlvₑ _ hz hiₑ.symm) hR hpσ).mono fun q hq _ ↦ hq.1⟩
    · exact ⟨id, Eventually.of_forall fun _ h ↦ absurd h hbe⟩
  -- All of this holds for the box parameters at most some `a₁` and the other parameters in a
  -- neighbourhood `N` of `w₀`.
  choose F F' hF using hbreak
  obtain ⟨Fₛ, hFₛ⟩ := hstart
  obtain ⟨Fₑ, hFₑ⟩ := hend
  obtain ⟨a₁, ha₁, N, hN, hqN⟩ :=
    ((eventually_all.2 hF).and (hFₛ.and hFₑ)).exists_forall_le_of_nhds_subtype
    (fun _ hq l ↦ (hq.1 l (mem_univ l)).1) hq₀τ
  refine ⟨a₁, ha₁, N, hN, fun q q' hqq' hqτ hqN' hq'N' hLb hLs hLe ↦ ?_⟩
  obtain ⟨hbq, hsq, heq⟩ := hqN q hqτ hqN'
  obtain ⟨hbq', hsq', heq'⟩ := hqN q' (hqq' ▸ hqτ) hq'N'
  -- So the two chains have the same entrance and exit points: at the ends that are boxes, all
  -- chains of the chart share them.
  have hent (j : Fin (n + 1)) :
      ((e q' : Chains M (n + 1)).2.2 j).1 = ((e q : Chains M (n + 1)).2.2 j).1 := by
    obtain ⟨_ | j, hj⟩ := j
    · by_cases hbs : bs = true
      · obtain rfl := hS₀ hbs
        have h := ht.fst_eq_and_snd_snd_zero_fst_eq_of_isBrokenEndChainsChart hΓ he hbs
        exact (h q').2.trans (h q).2.symm
      · rw [Bool.not_eq_true] at hbs
        exact (hsq' hbs).trans ((congrArg Fₛ (hLs hbs).symm).trans (hsq hbs).symm)
    · have hj' : j < n := by omega
      exact (hbq' ⟨j, hj'⟩).2.trans
        ((congrArg (F' ⟨j, hj'⟩) (hLb j hj').symm).trans (hbq ⟨j, hj'⟩).2.symm)
  have hexit (j : Fin (n + 1)) :
      ((e q' : Chains M (n + 1)).2.2 j).2 = ((e q : Chains M (n + 1)).2.2 j).2 := by
    by_cases hj : (j : ℕ) < n
    · exact (hbq' ⟨j, hj⟩).1.trans
        ((congrArg (F ⟨j, hj⟩) (hLb j hj).symm).trans (hbq ⟨j, hj⟩).1.symm)
    · obtain rfl : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      by_cases hbe : be = true
      · exact (ht.snd_last_snd_eq_c_of_isBrokenEndChainsChart he hbe (hK hbe) q').trans
          (ht.snd_last_snd_eq_c_of_isBrokenEndChainsChart he hbe (hK hbe) q).symm
      · rw [Bool.not_eq_true] at hbe
        exact (heq' hbe).trans ((congrArg Fₑ (hLe hbe).symm).trans (heq hbe).symm)
  -- The first points are carried by the flow to the entrance points into box `0`.
  have hfst : (e q' : Chains M (n + 1)).1 = (e q : Chains M (n + 1)).1 := by
    have hT := fun q ↦ (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q)).entrance_zero
    rw [← Flow.map_neg_apply_map (negGradientFlow g hf) (T 0) (e q' : Chains M (n + 1)).1,
      ← Flow.map_neg_apply_map (negGradientFlow g hf) (T 0) (e q : Chains M (n + 1)).1]
    exact congrArg (negGradientFlow g hf (-T 0)) ((hT q').symm.trans ((hent 0).trans (hT q)))
  -- The box parameters of both chains are those of their common `τ`.
  have hpar : (e q' : Chains M (n + 1)).2.1 = (e q : Chains M (n + 1)).2.1 := by
    rw [(isPadEndsChart_def.1 he.isPadEndsChart q').2.1,
      (isPadEndsChart_def.1 he.isPadEndsChart q).2.1, hqq']
  refine (huniq q q' 0 (fun _ ↦ rfl) (fun _ ↦ rfl) ?_).symm
  rw [Pi.zero_apply, Flow.map_zero_apply, Chains.flowMove_zero]
  exact Prod.ext hfst (Prod.ext hpar (funext fun j ↦ Prod.ext (hent j) (hexit j)))

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
