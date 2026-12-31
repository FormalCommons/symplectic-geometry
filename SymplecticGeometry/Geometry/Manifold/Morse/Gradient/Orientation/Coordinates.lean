/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.LevelDerivative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.TangentCone.Curve

/-!
# Orienting coordinates on the one-dimensional level slices of a Morse–Smale gradient

Let the negative gradient of `f` for `g` be Morse–Smale, and `p`, `q` nondegenerate critical
points with `ind p = 1 + 1 + ind q`. Each level slice `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` is then a
curve, whose tangent lines are oriented pointwise by
`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation`. This file
turns these pointwise orientations into orienting coordinates of `S` in the sense of
`TauCeti.IsOrientingCoordinates`: around each point of `S` a smooth real function, injective along
`S`, which increases along every positive tangent vector of `S` where it is defined.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.exists_isOrientingCoordinates`: orienting coordinates
  of a one-dimensional level slice, smooth on their domains and with positive derivative along the
  positive tangent vectors of the slice.

## Implementation notes

The proof follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isOrientingCoordinates`
(`TauCeti.Geometry.Manifold.Morse.Boundary.OrientingCoordinates`), written there for an adapted
pseudo-gradient and the unstable frame of its Morse charts. At a point `x` of `S`, a slice chart
`q'` of `S`
(`SymplecticGeometry.IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level`)
and a linear form `ℓ` give a coordinate `ℓ ∘ q'`, injective along `S` on the source of `q'`, with
positive derivative along a positive tangent vector at `x`
(`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). Near `x` it then increases along the
orientation at every point of `S`
(`IsMorseSmaleGradient.eventually_unstableSetInterStableSetLevelOrientation_eq_iff_mvfderiv_pos`),
and Tau Ceti's `TauCeti.isOrientingCoordinates_of_mvfderiv_pos` assembles these coordinates.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3 (orientations of the spaces of
  trajectories).
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q : M}

namespace IsMorseSmaleGradient

/-- **Orienting coordinates on a one-dimensional level slice.** Let the negative gradient of `f`
be Morse–Smale, `p`, `q` nondegenerate critical points with `ind p = 1 + 1 + ind q`, and `op`,
`oq` orientations of their unstable tangent spaces. Then the level slice
`S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` has orienting coordinates (`TauCeti.IsOrientingCoordinates`):
for each `x ∈ S` a function `φ x : M → ℝ` on an open neighbourhood `U x` of `x` in `S`, smooth at
each point `z` of `U x`, whose derivative at `z` is positive on every vector `b 0` spanning the
tangent line of `S` at `z` that is positive for `unstableSetInterStableSetLevelOrientation`. -/
theorem exists_isOrientingCoordinates
    (h : IsMorseSmaleGradient g f) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) (c : ℝ) :
    ∃ (U : ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) →
        Set ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}))
      (φ : ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) → M → ℝ),
      IsOrientingCoordinates U (fun x z ↦ φ x z) ∧
      ∀ x, ∀ z ∈ U x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ x) z ∧
        ∀ b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
            ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
              f ⁻¹' {c}) z)),
          h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ z.property =
              b.orientation →
            0 < mvfderiv 𝓘(ℝ, E) (φ x) z (b 0 : E) := by
  set S := (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {c}
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  -- Near each point of `S`, a chart of the maximal atlas flattens `S` onto a line.
  have hslice (z : M) (hz : z ∈ S) : ∃ q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
      z ∈ q'.source ∧ ∃ L : Submodule ℝ E, IsSliceChart q' (L : Set E) S ∧
        Module.finrank ℝ L = 1 := by
    obtain ⟨q', hzq', hq', hs⟩ :=
      h.exists_isSliceChart_unstableSet_inter_stableSet_level hf hp hq hpq hz.1 hz.2
    have hlevel : {w | f w = c} = f ⁻¹' {c} := by
      ext
      simp
    rw [hlevel] at hs
    have hdim := h.finrank_inf_ker_add_manifoldMorseIndex_add_one hf hp hq hpq hz.1
    exact ⟨q', hq', hzq', _, hs, by omega⟩
  -- The tangent lines of `S` have dimension one.
  have hcard (z : M) (hz : z ∈ S) : Fintype.card (Fin 1) =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z)) := by
    rw [Fintype.card_fin, h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp
      hq hk₁ hz]
  -- At each point `x` of `S`, a coordinate `ℓ ∘ q'`, injective along `S` on the source of `q'`,
  -- which on an open neighbourhood `V` of `x` increases exactly along the orientation.
  have hcoord (x : S) : ∃ (q' : OpenPartialHomeomorph M E) (ℓ : E →L[ℝ] ℝ) (V : Set M),
      q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧ IsOpen V ∧ (x : M) ∈ V ∧ V ⊆ q'.source ∧
      InjOn (ℓ ∘ q') (q'.source ∩ S) ∧
      ∀ z ∈ V, ∀ (hz : z ∈ S)
        (b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z))),
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz = b.orientation ↔
          0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ q') z (b 0 : E)) := by
    obtain ⟨q', hq', hxq', L, hs, hL⟩ := hslice x x.property
    -- A positive vector `b₀ 0` of the tangent line at `x`.
    set b₀ := (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ x.property).someBasis
      (hcard x x.property)
    have hb₀ : h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ x.property =
        b₀.orientation :=
      (Orientation.someBasis_orientation _ _).symm
    have hτ0 : (b₀ 0 : E) ≠ 0 :=
      fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
    obtain ⟨ℓ, hinj, hpos⟩ :=
      hs.exists_injOn_comp_mvfderiv_pos (by simp) hq' hL hxq' x.property (b₀ 0).property hτ0
    have hG : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (ℓ ∘ q') x :=
      ℓ.contDiff.contMDiff.contMDiffAt.comp _
        ((contMDiffAt_of_mem_maximalAtlas hq' hxq').of_le (by simp))
    obtain ⟨V, hVS, hV, hxV⟩ := eventually_nhds_iff.1
      (h.eventually_unstableSetInterStableSetLevelOrientation_eq_iff_mvfderiv_pos hp hq op oq hk₁
        x.property hG b₀ hb₀ hpos)
    exact ⟨q', ℓ, V ∩ q'.source, hq', hV.inter q'.open_source, ⟨hxV, hxq'⟩, inter_subset_right,
      hinj, fun z hz ↦ hVS z hz.1⟩
  choose q' ℓ V hq' hV hxV hVq hinj hpos using hcoord
  have hdiff (x : S) (z : M) (hz : z ∈ V x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ℓ x ∘ q' x) z :=
    (ℓ x).contDiff.contMDiff.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas (hq' x) (hVq x hz))
  refine ⟨fun x ↦ Subtype.val ⁻¹' V x, fun x ↦ ℓ x ∘ q' x,
    isOrientingCoordinates_of_mvfderiv_pos (n := ∞) (s := S) (V := V) (g := fun x ↦ ℓ x ∘ q' x)
      (by simp) hslice hV hxV (fun x z hz ↦ (hdiff x z hz).mdifferentiableAt (by simp))
      (fun x ↦ (hinj x).mono (inter_subset_inter_left _ (hVq x))) (fun z hz ↦ ?_),
    fun x z hz ↦ ⟨hdiff x z hz, fun b hb ↦ (hpos x z hz z.property b).1 hb⟩⟩
  -- At `z`, a positive vector of the tangent line has positive derivative under every coordinate
  -- defined there.
  set b := (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz).someBasis
    (hcard z hz)
  exact ⟨_, (b 0).property, fun x hzx ↦
    (hpos x z hzx hz b).1 (Orientation.someBasis_orientation _ _).symm⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
