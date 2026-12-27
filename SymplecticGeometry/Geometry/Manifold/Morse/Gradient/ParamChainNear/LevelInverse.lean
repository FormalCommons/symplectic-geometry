/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbitLimit
import SymplecticGeometry.Analysis.Normed.Module.BrouwerCovering

/-!
# The gluing through several boxes: prescribed level coordinates at fixed box parameters

Let `e` be a continuous chart of the chains of the ends on the cube `[0, a] ^ k × (S × K)`
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`), for the chart `P` of a gluing tower,
and read the chain `e (τ, w)` through a map `φ` of its points on the levels
(`SymplecticGeometry.BoxChainData.chainLevelPoints`) into a finite-dimensional space `V`: in the
charts of the broken trajectory space, `φ` is the family of the maps `φ_s` of the levels, read in
charts at the points of the broken trajectory `γ`. Write `F (τ, w)` for this reading.

If `F (0, ·)`, the reading of the broken chains, is injective on a compact neighbourhood `W` of
`w₀` and maps `W` onto a neighbourhood of `F (0, w₀)`, then for box parameters `τ ≥ 0` near `0`
and `ξ` near `0` there is `w ∈ W` with `F (τ, w) = F (0, w₀) + ξ`, and `w` may be chosen so that
it tends to `w₀` as `(τ, ξ) → 0`. The point of the cube is `(τ, w)`, so the broken trajectory of
the chain `e (τ, w)` has box parameters `τ` and level coordinates `F (0, w₀) + ξ`: it is the
inverse that `TauCeti.exists_homeomorph_cornerBall_of_injOn` asks for, at fixed box parameters.
The choice of `w` need not be continuous.

The proof is the Brouwer argument of `ContinuousOn.exists_tendsto_eq_add_of_injOn`
(`Analysis/Normed/Module/BrouwerCovering.lean`): `F (τ, ·)` tends to `F (0, ·)` uniformly on
`W`, by the continuity of the points on the levels
(`SymplecticGeometry.BoxChainData.IsGluingTower.continuous_chainLevelPoints`).

## Main results

* `IsBrokenEndChainsChart.exists_levelCoords_eq`: points of `W`, tending to `w₀`, at which the
  chains with given box parameters take given level coordinates.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

/-- **Prescribed level coordinates at fixed box parameters.** Let `e` be a continuous chart of the
chains of the ends `D'.brokenEndChains G bs be a K` on the cube `[0, a] ^ k × (S × K)`, `a > 0`
(`BoxChainData.IsBrokenEndChainsChart`), for the chart `P` of a gluing tower and the data `D'` of
`D` with the fields `ρ₀`, `r`, `T` of the tower, under the hypotheses of
`IsGluingTower.continuous_chainLevelPoints`. Let `φ` read the points of the chains on the levels
`lv` in a finite-dimensional space `V`, and let `F` be the reading of the cube:
`F q = φ (points of e q on the levels)`.

Let `W ⊆ S × K` be compact and `0 < a' ≤ a`. The hypotheses on `φ` and `F` are only asked at
the points `q` of the smaller set `[0, a'] ^ k × W`: `φ` is continuous on the points on the
levels of the chains `e q`, and `F q` is the reading of `e q`. So `φ` need only behave well near
the points on the levels of the broken chains, as the level maps `φ_s`, which are `C¹` only near
the broken trajectory, do. If `w₀ ∈ W`, `F (0, ·)` is injective on `W` and `F (0, ·) '' W` is a
neighbourhood of `F (0, w₀)`, then there is a map `σ` such that for `τ` near `0` with `τ i ≥ 0`
for all `i`, and `ξ` near `0`, the point `σ (τ, ξ)` lies in `W`, `τ` lies in `[0, a'] ^ k`,
`(τ, σ (τ, ξ))` lies in the cube, and `F (τ, σ (τ, ξ)) = F (0, w₀) + ξ`; and
`σ (τ, ξ)` tends to `w₀` as `(τ, ξ) → 0`. -/
theorem IsBrokenEndChainsChart.exists_levelCoords_eq {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) (hec : Continuous e)
    {a' : ℝ} (ha' : 0 < a') (ha'a : a' ≤ a)
    {ι : Type*} {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {φ : (lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) → M) → V}
    {W : Set (Y × (D.B n).unstable)} (hWc : IsCompact W) (hWS : W ⊆ S ×ˢ K)
    (hφ : ContinuousOn φ ((fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) ''
        {q | q.val ∈ (univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W}))
    {F : (Fin k → ℝ) × Y × (D.B n).unstable → V}
    (hF : ∀ q, q.val ∈ (univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W →
      F q.val = φ (D.chainLevelPoints (e q : Chains M (n + 1)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))))
    {w₀ : Y × (D.B n).unstable} (hw₀ : w₀ ∈ W) (hinj : InjOn (fun w ↦ F (0, w)) W)
    (hnhds : (fun w ↦ F (0, w)) '' W ∈ 𝓝 (F (0, w₀))) :
    ∃ σ : (Fin k → ℝ) × V → Y × (D.B n).unstable,
      (∀ᶠ p in 𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0, σ p ∈ W ∧
        p.1 ∈ univ.pi (fun _ : Fin k ↦ Icc 0 a') ∧
        (p.1, σ p) ∈ (univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) ∧
        F (p.1, σ p) = F (0, w₀) + p.2) ∧
      Tendsto σ (𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0) (𝓝 w₀) := by
  -- `F` is continuous on `[0, a'] ^ k × W`, by the continuity of the points on the levels.
  have hrec := IsGluingTower.continuous_chainLevelPoints D ht hΦ hcrit he hec hlv
  have hAW : (univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W ⊆
      (univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) :=
    prod_mono (pi_mono fun _ _ ↦ Icc_subset_Icc_right ha'a) hWS
  have hFC : ContinuousOn F ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ((univ.pi fun _ : Fin k ↦ Icc 0 a') ×ˢ W).domRestrict F =
        fun q ↦ φ (D.chainLevelPoints (e (inclusion hAW q) : Chains M (n + 1)) lv
        (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :=
      funext fun q ↦ by
        simpa only [domRestrict_apply, coe_inclusion] using
          hF (inclusion hAW q) (by simpa only [coe_inclusion] using q.prop)
    rw [this]
    exact hφ.comp_continuous (hrec.comp (continuous_inclusion hAW))
      fun q ↦ ⟨inclusion hAW q, by simpa only [mem_ofPred_eq, coe_inclusion] using q.prop, rfl⟩
  have h0 : (0 : Fin k → ℝ) ∈ univ.pi fun _ : Fin k ↦ Icc 0 a' :=
    fun _ _ ↦ ⟨le_rfl, ha'.le⟩
  obtain ⟨σ, hσ, hσt⟩ := hFC.exists_tendsto_eq_add_of_injOn hWc h0 hw₀ hinj hnhds
  -- Near `0`, the box parameters with nonnegative entries lie in `[0, a'] ^ k`.
  have hle : 𝓝[univ.pi fun _ ↦ Ici 0] (0 : Fin k → ℝ) ≤ 𝓝[univ.pi fun _ ↦ Icc 0 a'] 0 := by
    refine nhdsWithin_le_of_mem ?_
    have hIic : (univ.pi fun _ : Fin k ↦ Iic a') ∈ 𝓝 (0 : Fin k → ℝ) :=
      set_pi_mem_nhds finite_univ fun _ _ ↦ Iic_mem_nhds ha'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIic] with τ h₁ h₂
    exact fun i _ ↦ ⟨h₁ i (mem_univ i), h₂ i (mem_univ i)⟩
  have hle' := prod_mono_left (𝓝 (0 : V)) hle
  refine ⟨σ, ?_, hσt.mono_left hle'⟩
  filter_upwards [hle' hσ, hle' (prod_mem_prod self_mem_nhdsWithin univ_mem)] with p hp hpA
  exact ⟨hp.1, hpA.1, hAW ⟨hpA.1, hp.1⟩, hp.2⟩

end BoxChainData

end SymplecticGeometry

end
