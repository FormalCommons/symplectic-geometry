/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Compact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Geometry.Manifold.TangentCone.LocalHomeomorph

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

This file treats the case without breaks and without boxes: `x` is a nondegenerate maximum, of
Morse index the dimension of `M`, `y` a nondegenerate minimum, of index `0`, and `γ` is not broken,
that is its point `z₀` on a level `b₀` between `f y` and `f x` lies on a trajectory from `x` to
`y`. Then the chart has no corner coordinate (`ι = Fin 0`), and its other coordinate is
`φ₀ (extChartAt z₀ (γ'(b₀))) - φ₀ (extChartAt z₀ z₀)`, for any `φ₀ : E → ℝ^d` that is `C¹` at the
chart point of `z₀` with derivative there injective on the tangent space of the stratum
`Σ₀ = Wᵘ(x) ∩ Wˢ(y) ∩ f ⁻¹' {b₀}`, of dimension `d`
(`IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`, in the
namespace `SymplecticGeometry`). The step that reads `φ₀` as a local homeomorphism of the stratum
holds on any stratum `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`
(`IsMorseSmaleGradient.exists_openPartialHomeomorph_comp_extChartAt_level`).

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
(`TauCeti.IsSliceChart.exists_openPartialHomeomorph_comp_extChartAt`). So the reading of a broken
trajectory near `γ` is injective on a compact neighbourhood of `γ` (the space is compact,
`SymplecticGeometry.compactSpace_brokenTrajectorySpace_negGradientFlow`), and its values near `0`
are hit by the records through the inverse of that local homeomorphism, which tend to `γ`. Tau
Ceti's `TauCeti.exists_homeomorph_cornerBall_of_injOn`, with `ι = Fin 0`, then gives the chart.
Here the reading on one level is the inverse of `Flow.brokenRecordThrough`, as Tau Ceti's
`Flow.levelSliceHomeomorph` reads the unbroken trajectories between two levels; this file needs
it on an open part of `Σ₀` only, as a map into the space of broken trajectories.

The charts give the space of broken trajectories the topological structure of a manifold with
corners whose depth is the number of breaks, as [Wehrheim2012], Theorem 2.3, states with a smooth
structure; the case here is the interior chart at an unbroken trajectory between a maximum and a
minimum. The corner-ball model and the chart theorem are those of Tau Ceti's
`TauCeti/Geometry/Manifold/Corners/CornerBall.lean`; the corner that such charts model at a
twice-broken trajectory is built, for the model gluing in split hyperbolic boxes, in Tau Ceti's
`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`.

## Main results

* `IsMorseSmaleGradient.exists_openPartialHomeomorph_comp_extChartAt_level`: a coordinate map
  on a stratum of a level is a local homeomorphism of it.
* `IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`:
  the level chart at an unbroken trajectory from a maximum to a minimum.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorem 2.3.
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

/-- **A coordinate map on a stratum of a level is a local homeomorphism of it.** Let the negative
gradient of `f` for `g` be Morse–Smale, let `a ≠ b` be nondegenerate critical points and let `z`
lie in the stratum `Wᵘ(a) ∩ Wˢ(b) ∩ f ⁻¹' {c}`. Let `φ : E → ℝ^d` be `C¹` at the point
`extChartAt 𝓘(ℝ, E) z z`, with derivative there injective on the tangent space of the stratum at
`z` (the span of `TauCeti.mtangentConeAt`), and `d + ind b + 1 = ind a`, the dimension of that
space. Then `φ` read in the extended chart at `z` is, near `z`, a local homeomorphism of the
stratum: an `OpenPartialHomeomorph` of the stratum into `ℝ^d`, defined at `z`, whose source lies
in the source of the extended chart and which agrees there with `φ ∘ extChartAt 𝓘(ℝ, E) z`. -/
theorem IsMorseSmaleGradient.exists_openPartialHomeomorph_comp_extChartAt_level
    (hms : IsMorseSmaleGradient g f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b z : M} {c : ℝ}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hb : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f b) (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
      f ⁻¹' {c})
    {d : ℕ} {φ : E → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 1 φ (extChartAt 𝓘(ℝ, E) z z))
    (hker : (fderiv ℝ φ (extChartAt 𝓘(ℝ, E) z z)).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b ∩
          f ⁻¹' {c}) z) = ⊥)
    (hd : d + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 = manifoldMorseIndex 𝓘(ℝ, E) f a) :
    ∃ e : OpenPartialHomeomorph ((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∩ f ⁻¹' {c} : Set M) (EuclideanSpace ℝ (Fin d)),
      ⟨z, hz⟩ ∈ e.source ∧ ∀ w ∈ e.source, (w : M) ∈ (extChartAt 𝓘(ℝ, E) z).source ∧
        e w = φ (extChartAt 𝓘(ℝ, E) z w) := by
  obtain ⟨q, hzq, hq, hsl⟩ := hms.exists_isSliceChart_unstableSet_inter_stableSet_level hf ha hb
    hab hz.1 hz.2
  have hlevel : {w | f w = c} = f ⁻¹' {c} := by
    ext
    simp
  rw [hlevel] at hsl
  have hdim := hms.finrank_inf_ker_add_manifoldMorseIndex_add_one hf ha hb hab hz.1
  have hfin := hsl.finrank_span_mtangentConeAt (by simp) hq
    (Submodule.isClosed_of_finiteDimensional _) hzq hz
  exact hsl.exists_openPartialHomeomorph_comp_extChartAt (by simp) hq hzq hz
    (hφ.hasStrictFDerivAt_fderiv one_ne_zero)
    (LinearMap.injOn_of_disjoint_ker subset_rfl (disjoint_iff.2 (by rw [inf_comm]; exact hker)))
    (by rw [hfin, finrank_euclideanSpace_fin]; omega)

/-- **The level chart at an unbroken trajectory from a maximum to a minimum.** Let the negative
gradient of `f` for `g` be Morse–Smale, with isolated critical points, let `x` be a nondegenerate
critical point of Morse index the dimension of `M` and `y` one of index `0`, and let `lv` be
countably many levels dense between `f y` and `f x`, none of them a critical value. Let `γ` be a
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
    {ι : Type*} [Countable ι] {lv : ι → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), lv i ≠ f q)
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
    fin_cases s
    exact hxy
  have hcch : ∀ i : lv ⁻¹' Ioo (f (ch (Fin.last 1))) (f (ch 0)), ∀ j, lv i ≠ f (ch j) := by
    intro i j
    fin_cases j
    · exact hc i ⟨x, hx.mem_criticalPoints⟩
    · exact hc i ⟨y, hy.mem_criticalPoints⟩
  have hseg : ∀ s : Fin 1, Φ.unstableSet (ch s.castSucc) ∩ Φ.stableSet (ch s.succ) = U := by
    intro s
    fin_cases s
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
  -- The broken trajectories whose point on `b₀` lies in `U ∩ V`, and a compact neighbourhood
  -- of `γ` among them.
  set W : Set L := P ⁻¹' (U ∩ V)
  have hWo : IsOpen W := (hUo.inter hVo).preimage hPcont
  have hγW : γ ∈ W := by
    change P γ ∈ U ∩ V
    rw [show P γ = z₀ from hz₀]
    exact ⟨hz₀m, hz₀V⟩
  have : CompactSpace L :=
    compactSpace_brokenTrajectorySpace_negGradientFlow g hf
      (finite_criticalPoints_of_forall_eventually_eq (hf.of_le (by norm_num)) hisol) hc x y
  obtain ⟨N, hNγ, hNW, hNc⟩ := local_compact_nhds (hWo.mem_nhds hγW)
  -- The reading `Ξ` and the records `Λ` through the inverse of `e`.
  set a := φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)
  set Ξ : L → (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) :=
    fun γ' ↦ (Fin.elim0, φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) - a)
  have hΞe : ∀ γ' (hW : γ' ∈ W),
      φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) = e ⟨P γ', hmemS γ' hW.1⟩ := fun γ' hW ↦
    ((he _ (hmeme γ' hW.1 hW.2)).2).symm
  have hea : e ⟨z₀, hz₀S⟩ = a := (he _ hze).2
  set Λ : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) → L :=
    fun s ↦ ⟨R (e.symm (s.2 + a)), hRmem _ (e.symm (s.2 + a)).property.1⟩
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
    have hG : Continuous fun γ'' : W ↦ e ⟨P γ'', hmemS γ'' γ''.property.1⟩ :=
      e.continuousOn.comp_continuous ((hPcont.comp continuous_subtypeVal).subtype_mk _)
        fun γ'' ↦ hmeme γ'' γ''.property.1 γ''.property.2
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
    change φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P (Λ s))) - a = s.2
    rw [hPΛ, ← (he _ (e.map_target hs)).2, e.right_inv hs, add_sub_cancel_right]
  obtain ⟨O, δ, χ, hOo, hγO, -, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNγ hNc hΞc hΞi
    (fun _ _ i ↦ i.elim0) (by simp [Ξ, show P γ = z₀ from hz₀, a, Prod.ext_iff, funext_iff]) hΛ
    hΞΛ
  exact ⟨O, δ, χ, hOo, hγO, hδ, fun γ' ↦ hχ γ'⟩

end SymplecticGeometry

end
