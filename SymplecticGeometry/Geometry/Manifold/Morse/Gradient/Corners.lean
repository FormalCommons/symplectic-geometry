/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
public import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartBreaks
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartLevelCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.CornerCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelInverse
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality

/-!
# Level charts of the spaces of broken trajectories of a Morse–Smale negative gradient

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a
function whose negative gradient for `g` is Morse–Smale. The space of broken trajectories of the
negative gradient flow from a critical point `x` to a critical point `y` is read near a broken
trajectory `γ` by *level charts*: by the points of the nearby broken trajectories on one regular
level in each segment of `γ`, read through maps `φ s` that are coordinates on the strata of these
levels, and by the gluing parameters at the breaks of `γ`. Such a chart is a homeomorphism from an
open neighbourhood of `γ` onto a corner ball `TauCeti.cornerBall`, whose coordinates in the corner
directions are the gluing parameters.

The case without breaks and without boxes comes first: `x` is a nondegenerate maximum, of
Morse index the dimension of `M`, `y` a nondegenerate minimum, of index `0`, and `γ` is not broken,
that is its point `z₀` on a level `b₀` between `f y` and `f x` lies on a trajectory from `x` to
`y`. Then the chart has no corner coordinate (`ι = Fin 0`), and its other coordinate is
`φ₀ (extChartAt z₀ (γ'(b₀))) - φ₀ (extChartAt z₀ z₀)`, for any `φ₀ : E → ℝ^d` that is `C¹` at the
chart point of `z₀` with derivative there injective on the tangent space of the stratum
`Σ₀ = Wᵘ(x) ∩ Wˢ(y) ∩ f ⁻¹' {b₀}`, of dimension `d`
(`IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`, in the
namespace `SymplecticGeometry`).

The proof: `Wᵘ(x)` and `Wˢ(y)` are open
(`SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`,
`SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`), so the
broken trajectories near `γ` have their point on `b₀` in `Σ₀`, by the continuity of that point
(`SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level`), and each of
them is the record through that point
(`Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`, with one piece). The stratum
`Σ₀` is flattened by the slice chart of
`SymplecticGeometry.IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level`,
in which `φ₀` is a local homeomorphism of `Σ₀`
(`IsMorseSmaleGradient.exists_openPartialHomeomorph_comp_extChartAt_level`). So the reading of
a broken trajectory near `γ` is injective on a compact neighbourhood of `γ`, the records through
the inverse images of a closed ball around `φ₀ (extChartAt z₀ z₀)`, and its values near `0`
are hit by the records through the inverse of that local homeomorphism, which tend to `γ`. Tau
Ceti's `TauCeti.exists_homeomorph_cornerBall_of_injOn`, with `ι = Fin 0`, then gives the chart.
Here the reading on one level is the inverse of `Flow.brokenRecordThrough`, as Tau Ceti's
`Flow.levelSliceHomeomorph` reads the unbroken trajectories between two levels; this file needs
it on an open part of `Σ₀` only, as a map into the space of broken trajectories.

The case with at least one box, `0 < bs.toNat + k + be.toNat`, where `bs` says whether `x` is
not a maximum and `be` whether `y` is not a minimum, is
`IsMorseSmaleGradient.exists_levelChart_of_pos`; its corner coordinates are the box parameters
`τ j` of a chart of the chains of the boxes near `γ`. It is
`SymplecticGeometry.BrokenTrajectoryChart.exists_levelChart`, at the data that
`SymplecticGeometry.IsMorseSmaleGradient.nonempty_brokenTrajectoryChart` chooses at `γ`. Its
proof: the box parameters, read on the records of the chains, are continuous functions `τ j`
that vanish exactly at the breaks
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`); the records of
the chains over a compact neighbourhood `B` of the broken chain in the cube form a compact
neighbourhood of `γ`, as the records of the chains form a closed embedding of the cube onto a
neighbourhood of `γ`
(`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`).
On it the reading is injective, by the injectivity of the joint reading on the chart levels at
fixed box parameters
(`SymplecticGeometry.BrokenTrajectoryChart.exists_injOn_jointLevelCoords`, whose bound `a'` and
set `W` are also so small that the points on the chart levels stay where the `φ s` are `C¹`).
Near `0`, the values of the reading are hit by the records of the chains at the points that
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_levelCoords_eq` gives, which tend
to `γ`; the points of a record on the chart levels are those of its chain, by
`IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`.
`TauCeti.exists_homeomorph_cornerBall_of_injOn`, with `ι = Fin k`, then gives the chart. The box
parameter of a box plays the part of the corner parameter $e^{-T}$ of a gluing of
[Wehrheim2012], Theorem 2.7 (iv), and of the corner of Tau Ceti's
`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`, for the boxes of this library; it is not a
transit time between two levels.

The two cases together are `IsMorseSmaleGradient.exists_levelChart`, the level chart at every
broken trajectory of the space, given by its critical points and its points on the strata: without
a box, `k = 0` and the two ends are a maximum and a minimum, and the chart of the first case is
read in the product of the coordinate spaces over `Fin 1`.

The charts give the space of broken trajectories the topological structure of a manifold with
corners whose depth is the number of breaks, as [Wehrheim2012], Theorem 2.3, states with a smooth
structure; the first case here is the interior chart at an unbroken trajectory between a maximum
and a minimum, and the second gives the charts at the broken trajectories with a box. The
corner-ball model and the chart theorem are those of Tau Ceti's
`TauCeti/Geometry/Manifold/Corners/CornerBall.lean`; the corner that such charts model at a
twice-broken trajectory is built, for the model gluing in split hyperbolic boxes, in Tau Ceti's
`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`.

## Main results

* `IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`:
  the level chart at an unbroken trajectory from a maximum to a minimum.
* `BrokenTrajectoryChart.exists_levelChart`: the level chart at the data of a broken trajectory
  chart.
* `IsMorseSmaleGradient.exists_levelChart_of_pos`: the level chart at a broken trajectory with at
  least one box.
* `IsMorseSmaleGradient.exists_levelChart`: the level chart at every broken trajectory.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorems 2.3 and 2.7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Set Filter Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The level chart at an unbroken trajectory from a maximum to a minimum.** Let the negative
gradient of `f` for `g` be Morse–Smale, with isolated critical points, let `x` be a nondegenerate
critical point of Morse index the dimension of `M` and `y` one of index `0`, and let `lv` be
levels dense between `f y` and `f x`, none of those between them a critical value. Let `γ` be a
broken trajectory from `x` to `y` whose point `z₀` on a level `b₀ ∈ (f y, f x)` lies on a
trajectory from `x` to `y`, so that `γ` is not broken. Let `φ₀ : E → ℝ^d` be `C¹` at
`extChartAt 𝓘(ℝ, E) z₀ z₀`, with derivative there injective on the tangent space of
`Wᵘ(x) ∩ Wˢ(y) ∩ f ⁻¹' {b₀}` at `z₀` (the span of `TauCeti.mtangentConeAt`), and
`d + ind y + 1 = ind x`, the dimension of that space.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0` and a
homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin 0) ℝ^d δ`, the ball
`B(0, δ)` of `ℝ^d` with no corner coordinate, that sends a broken trajectory `γ'` to
`φ₀ (extChartAt 𝓘(ℝ, E) z₀ (γ'(b₀))) - φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)`, where `γ'(b₀)` is the
point of `γ'` on the level `b₀`. -/
theorem IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero
    (hms : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {x y : M} (hx : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x)
    (hy : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f y)
    (hxind : manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E)
    (hyind : manifoldMorseIndex 𝓘(ℝ, E) f y = 0)
    {ι : Type*} {lv : ι → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hc : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) {b₀ : ℝ}
    (hb₀ : b₀ ∈ Ioo (f y) (f x)) {z₀ : M}
    (hz₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) γ b₀ = z₀)
    (hz₀m : z₀ ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y)
    {d : ℕ} {φ₀ : E → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀))
    (hker : (fderiv ℝ φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y ∩
          f ⁻¹' {b₀}) z₀) = ⊥)
    (hd : d + manifoldMorseIndex 𝓘(ℝ, E) f y + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv x y)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (Fin 0) (EuclideanSpace ℝ (Fin d)) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ ∀ γ' : O,
        (χ γ' : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d)) =
          (Fin.elim0, φ₀ (extChartAt 𝓘(ℝ, E) z₀
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
                ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) (γ' : _) b₀)) -
            φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)) := by
  -- Abbreviations; `γ` is reverted so that they also abbreviate its type.
  revert γ
  set Φ := negGradientFlow g hf
  set L := Φ.brokenTrajectorySpace f lv x y
  intro γ hz₀
  set U := Φ.unstableSet x ∩ Φ.stableSet y
  set S₀ := U ∩ f ⁻¹' {b₀}
  set P : L → M := fun γ' ↦ Φ.brokenTrajectoryLevelPoint f x y
    ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) γ' b₀
  have hstrict : ∀ w, (∃ t, Φ t w ≠ w) → StrictAnti fun t ↦ f (Φ t w) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hxy : x ≠ y := fun h ↦ by
    have := hb₀.1.trans hb₀.2
    rw [h] at this
    exact lt_irrefl _ this
  -- The chain `x, y` of the unbroken trajectories, and its rest points.
  set ch : Fin 2 → M := ![x, y]
  have hxc : ∀ j t, Φ t (ch j) = ch j := fun j t ↦ by
    fin_cases j
    · exact (forall_negGradientFlow_eq_self_iff g hf).2 hx.mem_criticalPoints t
    · exact (forall_negGradientFlow_eq_self_iff g hf).2 hy.mem_criticalPoints t
  have hxne : ∀ s : Fin 1, ch s.castSucc ≠ ch s.succ := fun s ↦ by
    obtain rfl := Fin.fin_one_eq_zero s
    exact hxy
  have hcch : ∀ i : lv ⁻¹' Ioo (f (ch (Fin.last 1))) (f (ch 0)), ∀ j, lv i ≠ f (ch j) := by
    intro i j
    fin_cases j
    · exact (hc i x hx.mem_criticalPoints).symm
    · exact (hc i y hy.mem_criticalPoints).symm
  have hseg : ∀ s : Fin 1, Φ.unstableSet (ch s.castSucc) ∩ Φ.stableSet (ch s.succ) = U := by
    intro s
    obtain rfl := Fin.fin_one_eq_zero s
    rfl
  -- The record through a point of `Wᵘ(x) ∩ Wˢ(y)`.
  set R : M → (lv ⁻¹' Ioo (f y) (f x) → M) := fun p ↦
    Flow.brokenRecordThrough Φ f lv ch fun _ ↦ p
  have hRmem : ∀ p ∈ U, R p ∈ L := fun p hp ↦
    Flow.brokenRecordThrough_mem_brokenTrajectorySpace (hf.continuous (n := 2)) hstrict hxne hxc
      (fun s ↦ by rw [hseg]; exact hp) hcch
  have hRcont : ContinuousOn R U := by
    have h := Flow.continuousOn_brokenRecordThrough (c := lv) (hf.continuous (n := 2)) hstrict
      hxne
    exact h.comp (continuous_pi fun _ ↦ continuous_id).continuousOn
      fun p hp s _ ↦ by fin_cases s; exact hp
  have hPR : ∀ p ∈ S₀, Φ.brokenTrajectoryLevelPoint f x y
      ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) (R p) b₀ = p := fun p hp ↦ by
    have h := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
      (hf.continuous (n := 2)) hstrict hxne hdense hxc (fun s ↦ by rw [hseg]; exact hp.1) hcch 0
    rwa [show f p = b₀ from hp.2] at h
  -- A broken trajectory whose point on `b₀` lies in `Wᵘ(x) ∩ Wˢ(y)` is the record through it.
  have hRP : ∀ γ' : L, P γ' ∈ U → (γ' : lv ⁻¹' Ioo (f y) (f x) → M) = R (P γ') :=
    fun γ' h ↦ Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem
      (x := ch) (hf.continuous (n := 2)) hstrict hxne hdense hcch γ'.property
      (b := fun _ ↦ b₀) fun s ↦ by rw [hseg]; exact h
  have hPcont : Continuous P :=
    (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense
      b₀).domRestrict
  have hPlev : ∀ γ' : L, f (P γ') = b₀ := fun γ' ↦
    apply_brokenTrajectoryLevelPoint_negGradientFlow g hf γ'.property (Ioo_subset_Icc_self hb₀)
  have hUo : IsOpen U :=
    (isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank g hf hx hxind).inter
      (isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero g hf hy hyind)
  have hz₀S : z₀ ∈ S₀ := ⟨hz₀m, by rw [← hz₀]; exact hPlev γ⟩
  -- `φ₀` read in the chart at `z₀` is a local homeomorphism `e` of `S₀` at `z₀`.
  obtain ⟨e, hze, he⟩ := hms.exists_openPartialHomeomorph_comp_extChartAt_level hf hx hy hxy hz₀S
    hφ hker hd
  -- An open set `V` of `M` cutting the source of `e` out of `S₀`.
  obtain ⟨V, hVo, hVe⟩ := isOpen_induced_iff.1 e.open_source
  have hz₀V : z₀ ∈ V := by
    have : (⟨z₀, hz₀S⟩ : S₀) ∈ Subtype.val ⁻¹' V := hVe ▸ hze
    exact this
  have hmemS : ∀ γ' : L, P γ' ∈ U → P γ' ∈ S₀ := fun γ' h ↦ ⟨h, hPlev γ'⟩
  have hmeme : ∀ γ' : L, ∀ h : P γ' ∈ U, P γ' ∈ V → (⟨P γ', hmemS γ' h⟩ : S₀) ∈ e.source :=
    fun γ' h hV ↦ by rw [← hVe]; exact hV
  -- The broken trajectories whose point on `b₀` lies in `U ∩ V`.
  set W : Set L := P ⁻¹' (U ∩ V)
  have hWo : IsOpen W := (hUo.inter hVo).preimage hPcont
  have hγW : γ ∈ W := by
    simp only [W, mem_preimage]
    rw [show P γ = z₀ from hz₀]
    exact ⟨hz₀m, hz₀V⟩
  set a := φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)
  have hea : e ⟨z₀, hz₀S⟩ = a := (he _ hze).2
  -- `e` read on `W` is continuous.
  have hG : Continuous fun γ'' : W ↦ e ⟨P γ'', hmemS γ'' γ''.property.1⟩ :=
    e.continuousOn.comp_continuous ((hPcont.comp continuous_subtypeVal).subtype_mk _)
      fun γ'' ↦ hmeme γ'' γ''.property.1 γ''.property.2
  -- A compact neighbourhood `N` of `γ` in `W`: the records through the points of `S₀` whose
  -- image by `e` lies in a closed ball around `a` in the target of `e`.
  set Rs : EuclideanSpace ℝ (Fin d) → L := fun p ↦ ⟨R (e.symm p), hRmem _ (e.symm p).property.1⟩
  have hRsc : ContinuousOn Rs e.target :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
      hRcont.comp (continuous_subtypeVal.comp_continuousOn e.continuousOn_symm)
        fun p _ ↦ (e.symm p).property.1
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (hea ▸ e.map_source hze))
  set N : Set L := Rs '' Metric.closedBall a r
  have hNc : IsCompact N := (isCompact_closedBall a r).image_of_continuousOn (hRsc.mono hrt)
  have hNW : N ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩
    have hs := e.map_target (hrt hp)
    rw [← hVe] at hs
    simp only [W, mem_preimage, Rs, P, hPR _ (e.symm p).property]
    exact ⟨(e.symm p).property.1, hs⟩
  have hNγ : N ∈ 𝓝 γ := by
    refine mem_of_superset ((hWo.isOpenMap_subtypeVal _
      ((Metric.isOpen_ball (x := a) (ε := r)).preimage hG)).mem_nhds
      ⟨⟨γ, hγW⟩, ?_, rfl⟩) ?_
    · simp only [mem_preimage, Metric.mem_ball, show P γ = z₀ from hz₀, hea, dist_self, hr]
    · rintro _ ⟨γ'', hγ'', rfl⟩
      refine ⟨_, Metric.ball_subset_closedBall hγ'', Subtype.ext ?_⟩
      simp only [Rs]
      rw [e.left_inv (hmeme γ'' γ''.property.1 γ''.property.2)]
      exact (hRP γ'' γ''.property.1).symm
  -- The reading `Ξ` and the records `Λ` through the inverse of `e`.
  set Ξ : L → (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) :=
    fun γ' ↦ (Fin.elim0, φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) - a)
  have hΞe : ∀ γ' (hW : γ' ∈ W),
      φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) = e ⟨P γ', hmemS γ' hW.1⟩ := fun γ' hW ↦
    ((he _ (hmeme γ' hW.1 hW.2)).2).symm
  set Λ : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) → L := fun s ↦ Rs (s.2 + a)
  have hpos : {s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) | ∀ i, 0 < s.1 i} = univ :=
    eq_univ_of_forall fun _ i ↦ i.elim0
  have hta : e.symm a = ⟨z₀, hz₀S⟩ := by
    rw [← hea, e.left_inv hze]
  have hRz₀ : R z₀ = γ := by
    rw [← hz₀]
    exact (hRP γ (by rw [show P γ = z₀ from hz₀]; exact hz₀m)).symm
  -- Continuity of the reading on `N`, where it is read by `e`.
  have hΞc : ContinuousOn Ξ N := by
    refine continuousOn_const.prodMk (ContinuousOn.sub ?_ continuousOn_const)
    refine ContinuousOn.mono (s := W) (continuousOn_iff_continuous_domRestrict.2 ?_) hNW
    convert hG using 1
    funext γ''
    exact hΞe γ'' γ''.property
  -- Injectivity: the point on `b₀` determines the broken trajectory, and `e` is injective.
  have hΞi : InjOn Ξ N := by
    intro γ₁ h₁ γ₂ h₂ heq
    have h2 : φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ₁)) = φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ₂)) :=
      sub_left_inj.1 (congrArg Prod.snd heq)
    rw [hΞe γ₁ (hNW h₁), hΞe γ₂ (hNW h₂)] at h2
    have hP12 : P γ₁ = P γ₂ := congrArg Subtype.val
      (e.injOn (hmeme γ₁ (hNW h₁).1 (hNW h₁).2) (hmeme γ₂ (hNW h₂).1 (hNW h₂).2) h2)
    exact Subtype.ext ((hRP γ₁ (hNW h₁).1).trans (hP12 ▸ (hRP γ₂ (hNW h₂).1).symm))
  -- The records `Λ s` tend to `γ`.
  have hΛ : Tendsto Λ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 γ) := by
    rw [hpos, nhdsWithin_univ]
    refine tendsto_subtype_rng.2 ?_
    have h1 : Tendsto (fun s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) ↦ s.2 + a) (𝓝 0)
        (𝓝 a) :=
      (continuous_snd.add continuous_const).tendsto' 0 a (zero_add a)
    have h2 := (continuous_subtypeVal.continuousAt.comp
      (e.continuousAt_symm (hea ▸ e.map_source hze))).tendsto.comp h1
    have h3 := (hRcont.continuousAt (hUo.mem_nhds hz₀m)).tendsto.comp
      (by simpa [Function.comp_def, hta] using h2)
    rw [hRz₀] at h3
    exact h3
  -- Near `0`, the reading of `Λ s` is `s`.
  have hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, Ξ (Λ s) = s := by
    rw [hpos, nhdsWithin_univ]
    have ht : {s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) | s.2 + a ∈ e.target} ∈ 𝓝 0 :=
      (e.open_target.preimage (continuous_snd.add continuous_const)).mem_nhds
        (show (0 : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d)).2 + a ∈ e.target by
          rw [Prod.snd_zero, zero_add, ← hea]; exact e.map_source hze)
    filter_upwards [ht] with s hs
    have hPΛ : P (Λ s) = e.symm (s.2 + a) := hPR _ (e.symm (s.2 + a)).property
    refine Prod.ext (funext fun i ↦ i.elim0) ?_
    simp only [Ξ]
    rw [hPΛ, ← (he _ (e.map_target hs)).2, e.right_inv hs, add_sub_cancel_right]
  obtain ⟨O, δ, χ, hOo, hγO, -, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNγ hNc hΞc hΞi
    (fun _ _ i ↦ i.elim0) (by simp [Ξ, show P γ = z₀ from hz₀, a, Prod.ext_iff, funext_iff]) hΛ
    hΞΛ
  exact ⟨O, δ, χ, hOo, hγO, hδ, fun γ' ↦ hχ γ'⟩

open BoxChainData (Chains)

namespace BrokenTrajectoryChart

variable [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool} {n k : ℕ}
  {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
  {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}

variable (C : BrokenTrajectoryChart g hf bs be hk lv x y c z)

/-- **Injectivity of a reading of the records of the chains.** Let `F` be injective at fixed box
parameters on the points `q` of the cube with box parameters at most `a'` and `q.2 ∈ W`, and let
`B` be a set of such points of the cube. Let `Ξ` send each broken trajectory that is the record
on the levels `lv` of a chain `C.e q`, `q ∈ B`, to `(q.1, F q - F C.q₀)`. Then `Ξ` is injective on
the records of the chains `C.e q`, `q ∈ B`. -/
theorem injOn_of_forall_chainLevelPoints_eq {V : Type*} [AddCommGroup V]
    {F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → V} {a' : ℝ}
    {W : Set (C.Y × (C.D.B n).unstable)}
    (hFinj : ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 l ≤ a') →
        (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W →
        (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W → F q = F q' → q = q')
    {B : Set ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _)}
    (hB : ∀ q ∈ B,
      (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable) ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ W)
    {Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × V}
    (hΞ : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)),
      (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀)) :
    InjOn Ξ (Subtype.val ⁻¹' ((fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
      (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) '' B)) := by
  rintro γ₁ ⟨q₁, hq₁, hqγ₁⟩ γ₂ ⟨q₂, hq₂, hqγ₂⟩ heq
  rw [hΞ q₁ γ₁ hqγ₁.symm, hΞ q₂ γ₂ hqγ₂.symm, Prod.ext_iff] at heq
  obtain rfl := hFinj q₁ q₂ heq.1 (fun l ↦ ((hB q₁ hq₁).1 l (mem_univ l)).2) (hB q₁ hq₁).2
    (hB q₂ hq₂).2 (sub_left_inj.1 heq.2)
  exact Subtype.ext (hqγ₁.symm.trans hqγ₂)

/-- **Records of the chains inverting a reading near `0`.** Let `σ` be such that, for `p` near
`0` with nonnegative box parameters `p.1`, the point `(p.1, σ p)` lies in the cube and
`F (p.1, σ p) = F (0, w₀) + p.2`, where `w₀` is the second component of `C.q₀`, and `σ p` tends
to `w₀`. Let `Ξ` send each broken trajectory that is the record on the levels `lv` of a chain
`C.e q` to `(q.1, F q - F C.q₀)`, and let `γ` be the record of the broken chain of `C`. Then there
are broken trajectories `Λ p` that tend to `γ` as `p` tends to `0` with positive box parameters,
and `Ξ (Λ p) = p` for such `p` near `0`. -/
theorem exists_tendsto_eventually_eq_of_chainLevelPoints_eq
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {V : Type*} [NormedAddCommGroup V] {F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → V}
    {σ : (Fin k → ℝ) × V → C.Y × (C.D.B n).unstable}
    (hσ : ∀ᶠ p in 𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0,
      (p.1, σ p) ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) ∧
        F (p.1, σ p) = F (0, (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2) + p.2)
    (hσt : Tendsto σ (𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0)
      (𝓝 (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2))
    {Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × V}
    (hΞ : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)),
      (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀))
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y))
    (hγ : (γ : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x))) :
    ∃ Λ : (Fin k → ℝ) × V → (negGradientFlow g hf).brokenTrajectorySpace f lv
        (cond bs (C.D.c 1) x) (cond be (C.D.c (n + 1)) y),
      Tendsto Λ (𝓝[{p | ∀ i, 0 < p.1 i}] 0) (𝓝 γ) ∧
        ∀ᶠ p in 𝓝[{p | ∀ i, 0 < p.1 i}] 0, Ξ (Λ p) = p := by
  have hle : 𝓝[{p : (Fin k → ℝ) × V | ∀ i, 0 < p.1 i}] 0 ≤
      𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0 := by
    rw [← nhdsWithin_univ (a := (0 : V)), ← nhdsWithin_prod_eq]
    exact nhdsWithin_mono _ fun p hp ↦ ⟨fun i _ ↦ (hp i).le, mem_univ _⟩
  -- The points `(p.1, σ p)` of the cube tend to `C.q₀`.
  have hψ : Tendsto (fun p : (Fin k → ℝ) × V ↦ (p.1, σ p)) (𝓝[{p | ∀ i, 0 < p.1 i}] 0)
      (𝓝 (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable)) := by
    rw [C.coe_q₀_eq_mk_zero_snd]
    exact ((continuous_fst.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds).prodMk_nhds
      (hσt.mono_left hle)
  obtain ⟨Λ, hΛmem, hΛt, hΛL⟩ := C.exists_tendsto_chainLevelPoints hisol hψ
    (mem_of_superset (hle hσ) fun _ hp ↦ hp.1)
  rw [← hγ] at hΛt
  refine ⟨fun p ↦ ⟨Λ p, hΛmem p⟩, tendsto_subtype_rng.2 hΛt, ?_⟩
  filter_upwards [hle hσ, hΛL] with p hp hp'
  obtain ⟨hpc, hΛp⟩ := hp'
  rw [hΞ _ _ hΛp, hp.2, ← C.coe_q₀_eq_mk_zero_snd, add_sub_cancel_left]

/-- **The level chart at the data of a broken trajectory chart.** Let `C` be a
`BrokenTrajectoryChart` for a Morse–Smale negative gradient with isolated critical points, with the
Riemannian structure of `g`, at the broken trajectory given by `c` and `z`, with `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let `xs` and `ye` be the ends `cond bs (C.D.c 1) x` and
`cond be (C.D.c (n + 1)) y` of the chains of `C.e`. Let `b`, `z'`, `φ` be as in
`BrokenTrajectoryChart.exists_injOn_jointLevelCoords`: chart levels `b s` strictly between
`f (c (s + 1))` and `f (c s)` and none of them a critical value, the points `z' s` of the
record through the points `z` on them, and maps `φ s` that are `C¹` at the chart points of the
`z' s`, with derivative there injective on the span of the tangent cone of the stratum, of
dimension `d s`. Let `γ` be the broken trajectory from `xs` to `ye` that the broken chain of `C`
records on the levels `lv`.

Then there are an open neighbourhood `O` of `γ`, `δ > 0`, functions `τ j` on the broken
trajectories, continuous on `O`, that vanish at a point `γ'` of `O` exactly when the point of
`γ'` on the level of `c (j + 1)` is `c (j + 1)`, and a homeomorphism `χ` from `O` onto the corner
ball `TauCeti.cornerBall (Fin k) V δ`, `V = ∀ s, ℝ^(d s)`, that sends `γ'` to the `τ j γ'` and the
differences `φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`. The proof takes
for the `τ j` the box parameters of the chains of `C.e`, read on their records
(`BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`). -/
theorem exists_levelChart (hMS : IsMorseSmaleGradient g f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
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
    {xs ye : M} (hxs : cond bs (C.D.c 1) x = xs) (hye : cond be (C.D.c (n + 1)) y = ye)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv xs ye)
    (hγ : (γ : lv ⁻¹' Ioo (f ye) (f xs) → M) =
      C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f ye) (f xs)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv xs ye)) (δ : ℝ)
      (τ : Fin k → (negGradientFlow g hf).brokenTrajectorySpace f lv xs ye → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f xs
          ye
          ((lv ⁻¹' Ioo (f ye) (f xs)).domRestrict lv)
          γ' (f (c j.succ.castSucc)) = c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f xs
            ye
            ((lv ⁻¹' Ioo (f ye) (f xs)).domRestrict
              lv) (γ' : _) (b s))) - φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  classical
  subst hxs hye
  have hbI := C.mem_Ioo_cond hc₀ hcl hb
  have hrec := C.isBrokenChainRecord
  -- The point of the record of a chain on a chart level is its point there.
  have hlp := C.brokenTrajectoryLevelPoint_chainLevelPoints_e hbI hbc
  have hγ₀ : (γ : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) := by
    rw [hγ, C.chainLevelPoints_e_q₀]
  have hz : ∀ s, z' s = C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩ := fun s ↦ by
    rw [hz' s, C.brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀ hc₀ hcl hbI hbc s]
  have hγz : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)
      ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
      γ (b s) = z' s := fun s ↦ by
    rw [hγ₀, hlp, hz]
  -- Neighbourhoods of the `z' s` on which the readings `φ s` in the charts are continuous.
  set O : Fin (k + 1) → Set M := fun s ↦ (extChartAt 𝓘(ℝ, E) (z' s)).source ∩
    extChartAt 𝓘(ℝ, E) (z' s) ⁻¹' {p | ContDiffAt ℝ 1 (φ s) p}
  have hO : ∀ s, O s ∈ 𝓝 (z' s) := fun s ↦ inter_mem (extChartAt_source_mem_nhds (z' s))
    ((continuousAt_extChartAt (z' s)).preimage_mem_nhds ((hφ s).eventually (by simp)))
  have hOc : ∀ s, ∀ p ∈ O s, ContinuousAt (fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p)) p :=
    fun s p hp ↦ (show ContDiffAt ℝ 1 (φ s) _ from hp.2).continuousAt.comp
      (continuousAt_extChartAt' hp.1)
  -- The joint reading `F` of the cube on the chart levels.
  set F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → ∀ s, EuclideanSpace ℝ (Fin (d s)) :=
    fun q ↦ if hq : q ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) then
      fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
        (C.D.chainLevelPoints (C.e ⟨q, hq⟩ : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩))
    else 0
  have hF : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      F q = fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
        (C.D.chainLevelPoints (C.e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩)) :=
    fun q ↦ dite_eq_left_of_eq_true (eq_true q.property)
  obtain ⟨a', ha', ha'a, W, hWS, hWc, hw₀, hW, hFinj, hinj₀, hnhds, hO'⟩ :=
    C.exists_injOn_jointLevelCoords hMS hg hisol hc₀ hcl hb hbc hz' hφ hker hd hF hO
  -- The chains with given box parameters and level coordinates.
  have hlvb : ∀ i : Sum.elim lv b ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ Sum.elim lv b i := by
    rintro ⟨i | s, hi⟩ q hq
    · exact hrec.lv_ne ⟨i, hi⟩ q hq
    · exact hbc s q hq
  obtain ⟨σ, hσ, hσt⟩ := C.isBrokenEndChainsChart.exists_levelCoords_eq C.isGluingTower
    C.readsFlow hrec.c_mem_criticalPoints C.e.continuous ha' ha'a hlvb hWc hWS
    (φ := fun u s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) (u ⟨.inr s, hbI s⟩)))
    (by
      rintro _ ⟨q, hq, rfl⟩
      refine (continuousAt_pi.2 fun s ↦ ?_).continuousWithinAt
      exact ContinuousAt.comp (g := fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p))
        (f := fun u : Sum.elim lv b ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
          (f (cond bs (C.D.c 1) x)) → M ↦ u ⟨.inr s, hbI s⟩) (hOc s _ (hO' q hq s))
        (continuous_apply _).continuousAt)
    (fun q _ ↦ hF q) hw₀ hinj₀ hnhds
  -- The corner coordinates, and the records of the chains as a closed embedding of the cube.
  obtain ⟨N₀, hN₀, -, τ, hτL, hτc, hτI, hτ0, hτiff⟩ :=
    C.isBrokenEndChainsChart.exists_cornerCoords C.isGluingTower C.e.continuous C.e.surjective
      C.a_pos C.isCompact_S C.isCompact_K C.uniq C.apply_c_one_lt C.lt_apply_c_last hrec hisol
      C.fst_entrance_eq C.Γ_zero C.y₀_mem C.S₀_eq C.S₀_subset C.slice_start C.S₀_mem_nhdsWithin
      C.readsFlow C.ρ₀_pos C.ρ₀_le C.nondegenerate C.stableSetOnFactor C.unstableSetOnFactor
      C.v₀_eq C.K_eq C.exists_K_eq
  obtain ⟨-, hsub, -⟩ := C.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin hisol
  set L := fun q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) ↦
    C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x))
  -- A compact neighbourhood `B` of `C.q₀` in the cube, inside `[0, a'] ^ k ×ˢ W`, whose records
  -- lie in `N₀` and form a compact neighbourhood `N` of `γ`.
  obtain ⟨B, hBA, -, -, hBN₀, hBc, hBγ⟩ := C.exists_isCompact_image_chainLevelPoints_mem_nhdsWithin
    hisol (C.preimage_pi_Icc_prod_mem_nhds_q₀ ha' hW) hN₀
  rw [← hγ] at hBγ hτ0
  set N : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
    (cond be (C.D.c (n + 1)) y)) := Subtype.val ⁻¹' (L '' B) with hNdef
  have hNγ : N ∈ 𝓝 γ := preimage_coe_mem_nhds_subtype.2 hBγ
  have hNc : IsCompact N := by
    rw [Subtype.isCompact_iff, hNdef, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right ((image_subset_range _ _).trans hsub)]
    exact hBc
  have hNN₀ : ∀ γ' ∈ N, (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)) → M) ∈ N₀ := fun _ h ↦ hBN₀ h
  -- The reading `Ξ`.
  set Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s)) :=
    fun γ' ↦ (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)
        ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
        (γ' : _) (b s))) - φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) with hΞdef
  have hΞL : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)), (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)) → M) = L q →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀) := fun q γ' hγ' ↦ by
    obtain rfl : γ' = ⟨L q, hsub ⟨q, rfl⟩⟩ := Subtype.ext hγ'
    refine Prod.ext (funext fun j ↦ hτL q j) (funext fun s ↦ ?_)
    simp only [hΞdef, Pi.sub_apply, hF]
    rw [← hz, hlp]
  -- `Ξ` is continuous on `N`: the points on the chart levels of its records lie in the `O s`.
  have hΞc : ContinuousOn Ξ N := by
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦
      (hτc j).comp continuous_subtypeVal.continuousOn hNN₀) ?_
    rintro γ' ⟨q, hq, hqγ⟩
    refine (continuousAt_pi.2 fun s ↦ ContinuousAt.sub ?_ continuousAt_const).continuousWithinAt
    have hP := ((continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol
      hrec.dense (b s)).domRestrict).continuousAt (x := γ')
    have hmem : (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)
        ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
        (γ' : _) (b s) ∈ O s := by
      rw [← hqγ, hlp]
      exact hO' q (hBA hq) s
    exact ContinuousAt.comp (g := fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p)) (hOc s _ hmem) hP
  -- `Ξ` is injective on `N`, by the injectivity of the joint reading at fixed box parameters.
  have hΞi : InjOn Ξ N := C.injOn_of_forall_chainLevelPoints_eq hFinj (fun _ hq ↦ hBA hq) hΞL
  have hw0 : Ξ γ = 0 := Prod.ext (funext fun j ↦ hτ0 j) (funext fun s ↦
    (congrArg (fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p) - _) (hγz s)).trans (sub_self _))
  -- The inverse near `0`: the record of the chain at `(τ, σ (τ, ξ))`.
  obtain ⟨Λ, hΛt, hΞΛ⟩ := C.exists_tendsto_eventually_eq_of_chainLevelPoints_eq hisol
    (hσ.mono fun _ hp ↦ hp.2.2) hσt hΞL γ hγ
  obtain ⟨O', δ, χ, hO'o, hγO', hO'N, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNγ hNc hΞc
    hΞi (fun γ' hγ' i ↦ (hτI i _ (hNN₀ γ' hγ')).1) hw0 hΛt hΞΛ
  refine ⟨O', δ, fun j γ' ↦ τ j γ', χ, hO'o, hγO', hδ,
    fun j ↦ (hτc j).comp continuous_subtypeVal.continuousOn fun γ' h ↦ hNN₀ γ' (hO'N h),
    fun j γ' hγ' ↦ ?_, hχ⟩
  rw [← C.c_eq j]
  exact hτiff j _ (hNN₀ γ' (hO'N hγ'))

end BrokenTrajectoryChart

/-- **The level chart at a broken trajectory with a box.** Let the negative gradient of a Morse
function `f` for `g` be Morse–Smale, with the Riemannian structure of `g`, and let `γ` be the
broken trajectory from `c 0` to `c (Fin.last (k + 1))` given by critical points `c`, consecutive
ones distinct, and points `z s ∈ Wᵘ(c s) ∩ Wˢ(c (s + 1))`, that is the record
`Flow.brokenRecordThrough` through the `z s` on levels `lv` dense between the values of `f` at the
ends, none of them a critical value. Let `bs` say whether `c 0` is not a maximum and `be` whether
`c (Fin.last (k + 1))` is not a minimum, and let there be a box:
`0 < bs.toNat + k + be.toNat`. Let `b s ∈ (f (c (s + 1)), f (c s))` be levels that are not
critical values, `z' s = γ(b s)` the points of `γ` on them, and `φ s : E → ℝ^(d s)` maps that are
`C¹` at `extChartAt (z' s) (z' s)`, with derivative there whose kernel meets the span of
`TauCeti.mtangentConeAt` of the stratum `Wᵘ(c s) ∩ Wˢ(c (s + 1)) ∩ f ⁻¹' {b s}` at `z' s` only in
`0`, where `d s + ind (c (s + 1)) + 1 = ind (c s)`.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0`,
functions `τ j`, `j : Fin k`, continuous on `O`, that vanish at a point `γ'` of `O` exactly when
the point of `γ'` on the level of `c (j + 1)` is `c (j + 1)`, that is when `γ'` breaks there, and
a homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin k) V δ`,
`V = ∀ s, ℝ^(d s)`, a neighbourhood of `0` in the quadrant `[0, ∞)^k × V`, that sends `γ'` to
the `τ j γ'` and the differences
`φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`.
Any choice of the levels `b` and of the maps `φ` gives such a chart. The `τ j` are the box
parameters of a chart of the chains near `γ` that the proof chooses, so they appear
existentially. -/
theorem IsMorseSmaleGradient.exists_levelChart_of_pos
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    {bs be : Bool} (hbs : bs = true ↔ manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E)
    (hbe : be = true ↔ 0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last (k + 1))))
    (hpos : 0 < bs.toNat + k + be.toNat)
    {I : Type*} {lv : I → ℝ}
    (hdense : Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)),
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))))
    (hγ : (γ : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) → M) =
      Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ (b s) = z' s)
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1)))))
      (δ : ℝ) (τ : Fin k →
        (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))) → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
          ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ'
          (f (c j.succ.castSucc)) =
          c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
            ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) (γ' : _) (b s))) -
          φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  have hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q,
      y ∈ criticalPoints 𝓘(ℝ, E) f → y = q := fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q
  obtain ⟨n, hk⟩ : ∃ n, n + 1 = bs.toNat + k + be.toNat := ⟨_, Nat.succ_pred_eq_of_pos hpos⟩
  obtain ⟨C⟩ := hMS.nonempty_brokenTrajectoryChart hmorse hg rfl rfl hcc hz bs be hbs hbe hk
    hdense hlv
  have hz'' : ∀ s, z' s = (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0)
      (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
      (Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z) (b s) := fun s ↦ by
    rw [← hz' s, hγ]
  have hγ' := hγ.trans C.chainLevelPoints_eq.symm
  exact C.exists_levelChart hMS hg hisol rfl rfl hb hbc hz'' hφ hker hd C.cond_start C.cond_end γ
    hγ'


/-- **The level chart at a broken trajectory.** Let the negative gradient of a Morse function `f`
for `g` be Morse–Smale, with the Riemannian structure of `g`, and let `γ` be the broken trajectory
from `c 0` to `c (Fin.last (k + 1))` given by critical points `c`, consecutive ones distinct, and
points `z s ∈ Wᵘ(c s) ∩ Wˢ(c (s + 1))`, that is the record `Flow.brokenRecordThrough` through the
`z s` on levels `lv` dense between the values of `f` at the ends, none of those between them a
critical value. Let `bs` say whether `c 0` is not a maximum and `be` whether
`c (Fin.last (k + 1))` is not a minimum. Let `b s ∈ (f (c (s + 1)), f (c s))` be levels that are
not critical values, `z' s = γ(b s)` the points of `γ` on them, and `φ s : E → ℝ^(d s)` maps that
are `C¹` at `extChartAt (z' s) (z' s)`, with derivative there whose kernel meets the span of
`TauCeti.mtangentConeAt` of the stratum `Wᵘ(c s) ∩ Wˢ(c (s + 1)) ∩ f ⁻¹' {b s}` at `z' s` only in
`0`, where `d s + ind (c (s + 1)) + 1 = ind (c s)`.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0`,
functions `τ j`, `j : Fin k`, continuous on `O`, that vanish at a point `γ'` of `O` exactly when
the point of `γ'` on the level of `c (j + 1)` is `c (j + 1)`, that is when `γ'` breaks there, and
a homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin k) V δ`,
`V = ∀ s, ℝ^(d s)`, a neighbourhood of `0` in the quadrant `[0, ∞)^k × V`, that sends `γ'` to
the `τ j γ'` and the differences
`φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`.
Any choice of the levels `b` and of the maps `φ` gives such a chart, and the `τ j` appear
existentially. With a box, `0 < bs.toNat + k + be.toNat`, this is
`IsMorseSmaleGradient.exists_levelChart_of_pos`; without one, `γ` is an unbroken trajectory from a
maximum to a minimum, and this is
`IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`. -/
theorem IsMorseSmaleGradient.exists_levelChart
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    {bs be : Bool} (hbs : bs = true ↔ manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E)
    (hbe : be = true ↔ 0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last (k + 1))))
    {I : Type*} {lv : I → ℝ}
    (hdense : Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)),
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))))
    (hγ : (γ : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) → M) =
      Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ (b s) = z' s)
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1)))))
      (δ : ℝ) (τ : Fin k →
        (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))) → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
          ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ'
          (f (c j.succ.castSucc)) =
          c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
            ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) (γ' : _) (b s))) -
          φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  by_cases hpos : 0 < bs.toNat + k + be.toNat
  · exact hMS.exists_levelChart_of_pos hmorse hg hf hcc hz hbs hbe hpos hdense hlv γ hγ hb hbc hz'
      hφ hker hd
  -- Without a box, `k = 0`, `c 0` is a maximum and `c 1` a minimum.
  obtain ⟨⟨hbs0, rfl⟩, hbe0⟩ : (bs = false ∧ k = 0) ∧ be = false := by
    simpa only [Nat.add_eq_zero_iff, Bool.toNat_eq_zero] using Nat.eq_zero_of_not_pos hpos
  have hcrit := mem_criticalPoints_of_chain g hf hz
  have hxind : manifoldMorseIndex 𝓘(ℝ, E) f (c 0) = Module.finrank ℝ E :=
    manifoldMorseIndex_le_finrank.antisymm (not_lt.1 (hbs.not.1 (by simp [hbs0])))
  have hyind : manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last 1)) = 0 :=
    Nat.eq_zero_of_not_pos (hbe.not.1 (by simp [hbe0]))
  -- The point `z' 0` lies on the trajectory through `z 0`.
  have hz'm : z' 0 ∈ (negGradientFlow g hf).unstableSet (c 0) ∩
      (negGradientFlow g hf).stableSet (c (Fin.last 1)) := by
    set t := Flow.levelCrossingTime (negGradientFlow g hf) f (b 0) (z 0)
    have hft : f (negGradientFlow g hf t (z 0)) = b 0 :=
      (hf.continuous (n := 2)).apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
        (hz 0) (hb 0)
    have h := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough (c := lv)
      (hf.continuous (n := 2)) (fun _ ↦ strictAnti_negGradientFlow g hf) hcc hdense
      (fun j t ↦ (forall_negGradientFlow_eq_self_iff g hf).2 (hcrit j) t) hz
      (fun i j ↦ (hlv i _ (hcrit j)).symm) (Or.inr ⟨0, t, rfl⟩)
    rw [hft, ← hγ, hz' 0] at h
    rw [h]
    exact Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t (hz 0)
  obtain ⟨O, δ, χ, hO, hγO, hδ, hχ⟩ :=
    hMS.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero hf
      (fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q)
      (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit 0))
      (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit (Fin.last 1)))
      hxind hyind hdense hlv γ (hb 0) (hz' 0) hz'm (hφ 0) (hker 0) (hd 0)
  -- The chart into `ℝ^(d 0)`, read in the product over `Fin 1`.
  set e := Homeomorph.piUnique fun s : Fin 1 ↦ EuclideanSpace ℝ (Fin (d s))
  have hne : ∀ v, ‖e.symm v‖ = ‖v‖ := fun v ↦
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun s ↦ by
      rw [Subsingleton.elim s default]; exact le_of_eq (congrArg norm (e.apply_symm_apply v)))
      ((congrArg norm (e.apply_symm_apply v)).symm.le.trans (norm_le_pi_norm (e.symm v) default))
  refine ⟨O, δ, Fin.elim0, χ.trans (((Homeomorph.refl (Fin 0 → ℝ)).prodCongr e.symm).subtype
    fun p ↦ ?_), hO, hγO, hδ, fun j ↦ j.elim0, fun j ↦ j.elim0, fun γ' ↦ ?_⟩
  · simp [cornerBall_def, hne]
  · refine Prod.ext (funext fun j ↦ j.elim0) (funext fun s ↦ ?_)
    obtain rfl := Fin.fin_one_eq_zero s
    rw [Homeomorph.trans_apply, Homeomorph.subtype_apply_coe, Homeomorph.coe_prodCongr,
      Prod.map_snd, hχ γ']
    exact uniqueElim_default (ι := Fin 1) (α := fun s ↦ EuclideanSpace ℝ (Fin (d s))) _

end SymplecticGeometry

end
