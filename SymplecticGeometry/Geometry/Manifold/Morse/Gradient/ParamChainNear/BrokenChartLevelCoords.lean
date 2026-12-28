/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartBreaks
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartEnds
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelCoords

/-!
# The chart of the ends at a broken trajectory: the joint reading on the chart levels

Let `C` be a `SymplecticGeometry.BrokenTrajectoryChart` at a broken trajectory from `x` to `y`
with critical points `c : Fin (k + 2) → M` and points `z : Fin (k + 1) → M`, and let
`b : Fin (k + 1) → ℝ` be chart levels, `b s` strictly between `f (c (s + 1))` and `f (c s)` and
none of them a critical value of `f`. Let `z' s` be the point on the level `b s` of the broken
trajectory through the points `z`, and read the level `b s` near `z' s` by a `C¹` map
`φ s : E → ℝ^(d s)` in the extended chart at `z' s`, whose derivative is injective on the span of
the tangent cone of the stratum `W^u(c s) ∩ W^s(c (s + 1)) ∩ f⁻¹(b s)` at `z' s`, where
`d s + ind (c (s + 1)) + 1 = ind (c s)`.

This file instantiates the two lemmas on the cube of a chart of the chains of the ends,
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords` and
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`,
at the chart `C.e`, with the data at the breaks and at the ends from
`SymplecticGeometry.BrokenTrajectoryChart.exists_sections`,
`SymplecticGeometry.BrokenTrajectoryChart.exists_eq_apply_negGradientFlow_w`,
`SymplecticGeometry.BrokenTrajectoryChart.exists_sectionAtStart`,
`SymplecticGeometry.BrokenTrajectoryChart.exists_sectionAtEnd` and
`SymplecticGeometry.BrokenTrajectoryChart.exists_hasEqualTimeEstimate`, so that the statement
mentions none of these data. The lower bound of the derivatives of the `φ s` on the tangent cones
that the first lemma takes comes from `LinearMap.exists_mul_norm_le_of_forall_ker_inf_eq_bot`.

## Main results

* `SymplecticGeometry.BrokenTrajectoryChart.mem_Ioo_cond`: a chart level lies strictly between
  the values of `f` at the ends of the chains of `C.e`.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_injOn_jointLevelCoords`: the joint reading
  `F` of the chains `C.e q` on the chart levels is injective at fixed box parameters near `C.q₀`,
  and at zero box parameters it is injective on a compact neighbourhood `W` of the point of the
  broken chain and open at that point; the points of the chains over `[0, a'] ^ k × W` on the
  chart levels lie in given neighbourhoods of the `z' s`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool} {n k : ℕ}
  {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
  {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}

open BoxChainData (Chains)

namespace BrokenTrajectoryChart

variable (C : BrokenTrajectoryChart g hf bs be hk lv x y c z)

/-- Let `c 0 = x` and `c (Fin.last (k + 1)) = y`, and let each chart level `b s` lie strictly
between `f (c (s + 1))` and `f (c s)`. Then each `b s` lies strictly between the values of `f` at
the ends `cond be (C.D.c (n + 1)) y` and `cond bs (C.D.c 1) x` of the chains of `C.e`, which are
`y` and `x`: `f ∘ c` is strictly decreasing. -/
theorem mem_Ioo_cond (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y) {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) (s : Fin (k + 1)) :
    b s ∈ Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) := by
  have hanti : StrictAnti (f ∘ c) :=
    Fin.strictAnti_iff_succ_lt.2 fun i ↦ (hb i).1.trans (hb i).2
  rw [C.cond_start, C.cond_end, ← hc₀, ← hcl]
  exact ⟨(hanti.antitone (Fin.le_last _)).trans_lt (hb s).1,
    (hb s).2.trans_le (hanti.antitone (Fin.zero_le _))⟩

/-- **The joint reading on the chart levels of a broken trajectory chart.** Let `C` be a
`BrokenTrajectoryChart` for a Morse–Smale negative gradient with isolated critical points, with
the Riemannian structure of `g`, at a broken trajectory with `c 0 = x` and
`c (Fin.last (k + 1)) = y`. Let `b : Fin (k + 1) → ℝ` be chart levels, `b s` strictly between
`f (c (s + 1))` and `f (c s)` and none of them a critical value, and let `z' s` be
the point on the level `b s` of the broken trajectory through the points `z`
(`Flow.brokenTrajectoryLevelPoint` of `Flow.brokenRecordThrough`). Let each
`φ s : E → ℝ^(d s)` be `C¹` at the chart point of `z' s`, with derivative there whose kernel meets
the span of the tangent cone of the stratum `W^u(c s) ∩ W^s(c (s + 1)) ∩ f⁻¹(b s)` at `z' s` only
in `0`, where `d s + ind (c (s + 1)) + 1 = ind (c s)`. Let `F q` be the family of the readings
`φ s` of the points of the chain `C.e q` on the levels `b s`, in the extended charts at the
`z' s`, and let `O s` be neighbourhoods of the `z' s`. Then there are `a'` with `0 < a' ≤ C.a`
and a compact set `W ⊆ C.S ×ˢ C.K` that contains the point `w₀` of the broken chain
(`C.q₀ = (0, w₀)`) and is a neighbourhood of it within `C.S ×ˢ C.K`, such that:
* two points of the cube with the same box parameters in `[0, a'] ^ k`, second components in `W`
  and the same value of `F` are equal;
* `w ↦ F (0, w)` is injective on `W` and maps `W` onto a neighbourhood of `F (0, w₀)`;
* for every point `q` of the cube in `[0, a'] ^ k ×ˢ W`, the point of the chain `C.e q` on the
  level `b s` lies in `O s`. -/
theorem exists_injOn_jointLevelCoords (hMS : IsMorseSmaleGradient g f)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y) {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, z' s = (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0)
      (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
      (Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z) (b s))
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc))
    {F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → ∀ s, EuclideanSpace ℝ (Fin (d s))}
    (hF : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      F q = fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
        (C.D.chainLevelPoints (C.e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))
          ⟨.inr s, C.mem_Ioo_cond hc₀ hcl hb s⟩)))
    {O : Fin (k + 1) → Set M} (hO : ∀ s, O s ∈ 𝓝 (z' s)) :
    ∃ a' > 0, a' ≤ C.a ∧ ∃ W ⊆ C.S ×ˢ C.K, IsCompact W ∧
      (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W ∧
      W ∈ 𝓝[C.S ×ˢ C.K] (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∧
      (∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
        (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 l ≤ a') →
        (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W →
        (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W → F q = F q' → q = q') ∧
      InjOn (fun w ↦ F (0, w)) W ∧
      (fun w ↦ F (0, w)) '' W ∈ 𝓝 (F (0, (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2)) ∧
      ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
        (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable) ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ W →
        ∀ s, C.D.chainLevelPoints (C.e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))
          ⟨.inr s, C.mem_Ioo_cond hc₀ hcl hb s⟩ ∈ O s := by
  have hbI := C.mem_Ioo_cond hc₀ hcl hb
  have hc₀' : c 0 = cond bs (C.D.c 1) x := hc₀.trans C.cond_start.symm
  have hcl' : c (Fin.last (k + 1)) = cond be (C.D.c (n + 1)) y := hcl.trans C.cond_end.symm
  have hcj : ∀ j : Fin k, c j.succ.castSucc = C.D.c (bs.toNat + (j : ℕ) + 1) :=
    fun j ↦ (C.c_eq j).symm
  -- The points `z' s` are the points of the broken chain `C.e C.q₀` on the chart levels.
  have hz : ∀ s, z' s = C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩ := fun s ↦ by
    rw [hz' s, C.brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀ hc₀ hcl hbI hbc s]
  -- The data at the breaks and at the ends.
  obtain ⟨W', _, _, pr, H, ℓ, hℓH, hℓ0, hℓ, hv, hPk⟩ := C.exists_sections
  obtain ⟨t, hi⟩ := C.exists_eq_apply_negGradientFlow_w hc₀ hcl hb
  obtain ⟨yₛ, σₛ, tₛ, r₁, hfirst, hfirst'⟩ := C.exists_sectionAtStart hc₀ hcl hb
  obtain ⟨zₑ, σₑ, tₑ, hlast, hlast'⟩ := C.exists_sectionAtEnd hc₀ hcl hb
  have hec : Continuous C.e := C.e.continuous
  have hinj : Function.Injective fun q ↦ (C.e q : Chains M (n + 1)) :=
    Subtype.val_injective.comp C.e.injective
  have hrR : ∀ j < n, C.r j ≤ C.R j := fun j hj ↦ (C.r_lt j hj.le).le
  have hrR' : ∀ j < n, C.r (j + 1) < C.R (j + 1) := fun j hj ↦ C.r_lt (j + 1) hj
  -- One lower bound `c₀` of the derivatives of the `φ s` on the tangent cones of the strata,
  -- in the three forms that the injectivity takes, by the kind of segment.
  obtain ⟨c₀, hc₀pos, hcone⟩ := LinearMap.exists_mul_norm_le_of_forall_ker_inf_eq_bot
    (fun s ↦ (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).toLinearMap) hker
  obtain ⟨hφc, hφₛ, hφₑ⟩ := BoxChainData.forall_segment_of_forall_castSucc_succ hk hc₀' hcl' hcj
    (Q := fun s p q ↦ ∀ u ∈ mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p ∩
      (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {b s}) (z' s),
      c₀ * ‖u‖ ≤ ‖fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)) u‖)
    fun s u hu ↦ hcone s u (Submodule.subset_span hu)
  -- The injectivity at fixed box parameters, for box parameters in `[0, a₁] ^ k` and second
  -- components in `N`.
  obtain ⟨a₁, ha₁, N, hN, hrec⟩ := C.isBrokenEndChainsChart.exists_injOn_jointLevelCoords
    C.isGluingTower hg C.Γ_zero C.S₀_subset C.readsFlow C.nondegenerate
    C.isBrokenChainRecord.toIsBrokenChain C.S₀_eq C.K_eq hec hinj hbI hbc hℓH hℓ0 hℓ hv hPk hi
    C.fst_q₀ C.snd_e_q₀ hfirst hlast C.exists_hasEqualTimeEstimate hMS
    C.isBrokenChainRecord.c_ne hrR hrR' C.mapsTo_target
    (fun j hj ↦ C.unstableSetOnFactor_R j hj.le)
    (fun j hj ↦ C.unstableFactorInUnstableSet_R j hj.le)
    (fun j hj ↦ C.stableSetOnFactor_R (j + 1) hj)
    (fun j hj ↦ C.stableFactorInStableSet_R (j + 1) hj) hfirst' hlast' hz hc₀pos
    (fun s ↦ (hφ s).hasStrictFDerivAt_fderiv one_ne_zero) hφc hφₛ hφₑ
  -- The compact neighbourhood `W ⊆ N` at zero box parameters.
  obtain ⟨a', ha', ha'a, W, hWN, hWc, hWS, hW, hw₀, hinj₀, hnhds, hO'⟩ :=
    C.isBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero C.isGluingTower hg hec hinj
      C.e.surjective C.a_pos C.isCompact_S C.isCompact_K C.uniq C.apply_c_one_lt
      C.lt_apply_c_last C.isBrokenChainRecord hisol C.fst_entrance_eq C.Γ_zero C.y₀_mem C.S₀_eq
      C.S₀_subset C.slice_start C.S₀_mem_nhdsWithin C.readsFlow C.ρ₀_pos C.ρ₀_le
      C.nondegenerate C.stableSetOnFactor C.unstableSetOnFactor C.v₀_eq C.K_eq C.exists_K_eq hbI
      hbc hc₀' hcl' hcj hb hℓH hℓ0 hℓ hv hPk hi C.fst_q₀ C.snd_e_q₀ C.chainLevelPoints_e_q₀
      hfirst hlast C.exists_hasEqualTimeEstimate hMS hrR hrR' C.mapsTo_target
      (fun j hj ↦ C.unstableSetOnFactor_R j hj.le)
      (fun j hj ↦ C.unstableFactorInUnstableSet_R j hj.le)
      (fun j hj ↦ C.stableSetOnFactor_R (j + 1) hj)
      (fun j hj ↦ C.stableFactorInStableSet_R (j + 1) hj) hfirst' hlast' hz hφ hker hd
      (fun w hq ↦ hF ⟨(0, w), hq⟩) hO hN
  refine ⟨min a' a₁, lt_min ha' ha₁, (min_le_left _ _).trans ha'a, W, hWS, hWc, hw₀, hW,
    fun q q' hτ hle hq hq' hFq ↦ ?_, hinj₀, hnhds, fun q hq ↦ hO' q ⟨fun l _ ↦ ?_, hq.2⟩⟩
  · refine hrec q q' hτ (fun l ↦ (hle l).trans (min_le_right _ _)) (hWN hq) (hWN hq') ?_
    rw [← hF q, ← hF q']
    exact hFq
  · exact ⟨(hq.1 l (mem_univ l)).1, (hq.1 l (mem_univ l)).2.trans (min_le_left _ _)⟩

end BrokenTrajectoryChart

end SymplecticGeometry

end
