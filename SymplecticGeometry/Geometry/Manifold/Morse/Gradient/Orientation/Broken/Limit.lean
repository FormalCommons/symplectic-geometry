/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# The glued comparison map at a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`)
and let `p`, `r`, `q` be nondegenerate critical points with `ind p = m₁ + 1 + ind r` and
`ind r = m₂ + 1 + ind q`. Let `y₀` be a point of `W^u(p) ∩ W^s(r)` and `z₀` one of
`W^u(r) ∩ W^s(q)`, and write

* `A = negGradientTrajectoryComparison g hf p r y₀ : T_{y₀} W^u(p) → ℝ × T_{y₀} M ⧸ T_{y₀} W^s(r)`,
* `B = (B₁, B₂) = negGradientTrajectoryComparison g hf r q z₀ :
  T_{z₀} W^u(r) → ℝ × T_{z₀} M ⧸ T_{z₀} W^s(q)`,

for the comparison maps `v ↦ (-df v, [v])` of the two trajectories. Let
`ι : T_{y₀} M ⧸ T_{y₀} W^s(r) ≃ T_{z₀} W^u(r)` be any linear isomorphism from the normal space of
`W^s(r)` at `y₀` onto the tangent space of `W^u(r)` at `z₀`, and glue the two comparison maps
into `G = (id × (B₂ ∘ ι)) ∘ A`. The file is linear algebra at the break, with no analysis: it
finds the sign relating the orientation of `ker G` to those of the two pieces, for every such
`ι`. It makes no claim about limits of the comparison maps of nearby unbroken trajectories,
which for a general metric need not converge to `G`.

* `G` is onto, since `A` and `B` are (`surjective_negGradientTrajectoryComparison`), and its kernel
  has dimension `m₁ + m₂ + 1`.
* If `ι` carries the coorientation of `W^s(r)` induced by `or` to the orientation of `W^u(r)`
  induced by `or`, then a basis `b` of `ker G` made of a gluing direction `b 0`, with
  `A (b 0) = (0, w₀)` and `B (ι w₀) = (1, 0)`, then of a positive basis of the tangent space of
  the level slice of `W^u(p) ∩ W^s(r)` at `y₀`, then of lifts along `A` of a positive basis of
  the tangent space of the level slice of `W^u(r) ∩ W^s(q)` at `z₀`, placed in the second factor,
  has orientation `(-1) ^ (m₁ + 1)` times the orientation of `ker G` induced, subspace first,
  from the orientation of `W^u(p)` and the product of the standard orientation of `ℝ` with the
  coorientation of `W^s(q)`. This is the way
  `SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation` orients the
  spaces of trajectories.

The sign comes from Tau Ceti's linear algebra
(`Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons`), applied here
to the library's own comparison maps, which read the line `ℝ` through `-df`, along the flow, and
to the gluing direction normalised by `B (ι w₀) = (1, 0)` in that reading. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_of_broken` reads the
line through `df`, for its maps and for its gluing direction. Passing from one reading to the
other reverses the orientations of the three kernels and the sign of the gluing direction: four
reversals, of which three act on the basis and one on the orientation it is compared with, so the
sign `(-1) ^ (m₁ + 1)` is the same in both readings.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.surjective_prodMap_comp_negGradientTrajectoryComparison`:
  the glued map `G` is onto;
* `SymplecticGeometry.finrank_ker_prodMap_comp_negGradientTrajectoryComparison`: its kernel has
  dimension `m₁ + m₂ + 1`;
* `SymplecticGeometry.IsMorseSmaleGradient.basis_orientation_eq_shortExactLeft_ker_of_broken`: the
  orientation of `ker G` read on a basis made of the gluing direction and positive bases of the
  two spaces of trajectories.

## Implementation notes

The statements and proofs adapt Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.surjective_prodMap_comp_trajectoryComparison_of_surjective`,
`TauCeti.IsAdaptedPseudoGradient.finrank_ker_prodMap_comp_trajectoryComparison` and
`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_of_broken`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Orientation`), stated there for comparison maps
read in Morse charts of an adapted pseudo-gradient. Tau Ceti counts the kernel only where it has
dimension `1`; `finrank_ker_prodMap_comp_negGradientTrajectoryComparison` generalises the count
to dimension `m₁ + m₂ + 1`. Here the spaces of trajectories are the
tangent spaces of level slices rather than kernels of comparison maps, so their orientations are
first carried to those kernels, along `Orientation.map_shortExact`; and the normal space of
`W^s(r)` at `y₀` is identified with the tangent space of `W^u(r)` at `z₀` through `ι`.

## References

* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3 (orientations of the spaces of
  trajectories and the boundary of the compactified space of trajectories).
* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

section Limit

variable {p r q y₀ z₀ : M}

/-- **The kernel of the glued map at a broken trajectory.** Where the map
`G = (id × (B₂ ∘ ι)) ∘ A` glued from the comparison maps is onto, as at a broken trajectory
(`IsMorseSmaleGradient.surjective_prodMap_comp_negGradientTrajectoryComparison`),
its kernel has dimension `m₁ + m₂ + 1` when `ind p = m₁ + 1 + ind r` and
`ind r = m₂ + 1 + ind q`. -/
theorem finrank_ker_prodMap_comp_negGradientTrajectoryComparison {m₁ m₂ : ℕ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).stableSet q)
    (ι : (TangentSpace 𝓘(ℝ, E) y₀ ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀))
    (hG : Function.Surjective ((LinearMap.id.prodMap (LinearMap.snd ℝ ℝ _ ∘ₗ
        negGradientTrajectoryComparison g hf r q z₀ ∘ₗ ι.toLinearMap)) ∘ₗ
      negGradientTrajectoryComparison g hf p r y₀)) :
    finrank ℝ (LinearMap.ker ((LinearMap.id.prodMap (LinearMap.snd ℝ ℝ _ ∘ₗ
        negGradientTrajectoryComparison g hf r q z₀ ∘ₗ ι.toLinearMap)) ∘ₗ
      negGradientTrajectoryComparison g hf p r y₀)) = m₁ + m₂ + 1 := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker ((LinearMap.id.prodMap
    (LinearMap.snd ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf r q z₀ ∘ₗ ι.toLinearMap)) ∘ₗ
      negGradientTrajectoryComparison g hf p r y₀)
  rw [LinearMap.range_eq_top.2 hG, finrank_top,
    finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz₀,
    finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp hy₀] at h₁
  omega

variable (h : IsMorseSmaleGradient g f)
include h

/-- **The glued map at a broken trajectory is onto.** For a Morse–Smale negative gradient and
critical points `p ≠ r ≠ q`, at points `y₀` of `W^u(p) ∩ W^s(r)` and `z₀` of `W^u(r) ∩ W^s(q)`,
and for a linear isomorphism `ι` from the normal space of `W^s(r)` at `y₀` onto the tangent space
of `W^u(r)` at `z₀`, the map `G = (id × (B₂ ∘ ι)) ∘ A` is onto, where `A` and `B = (B₁, B₂)` are
the comparison maps at `y₀` and at `z₀`. -/
theorem IsMorseSmaleGradient.surjective_prodMap_comp_negGradientTrajectoryComparison
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0)
    (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) (hpr : p ≠ r) (hrq : r ≠ q)
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    (ι : (TangentSpace 𝓘(ℝ, E) y₀ ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)) :
    Function.Surjective ((LinearMap.id.prodMap (LinearMap.snd ℝ ℝ _ ∘ₗ
        negGradientTrajectoryComparison g hf r q z₀ ∘ₗ ι.toLinearMap)) ∘ₗ
      negGradientTrajectoryComparison g hf p r y₀) := by
  have hA := h.surjective_negGradientTrajectoryComparison hf hp hr hpr hy₀
  have hB := h.surjective_negGradientTrajectoryComparison hf hr hq hrq hz₀
  rw [LinearMap.coe_comp, LinearMap.coe_prodMap]
  refine (Function.Surjective.prodMap Function.surjective_id fun w ↦ ?_).comp hA
  obtain ⟨v, hv⟩ := hB (0, w)
  exact ⟨ι.symm v, by simpa using congrArg Prod.snd hv⟩

end Limit

namespace IsMorseSmaleGradient

variable (h : IsMorseSmaleGradient g f)
include h

section Orientation

variable {p q z : M} {k : ℕ} {c : ℝ}
  (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
  (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)

/-- The orientation of a level slice, carried to the kernel of a map `C` that is the comparison
map followed by `id × ι`, for an isomorphism `ι` of the normal space: the vectors of a positive
basis of the tangent space of the level slice form a basis of `ker C`, positive for the orientation
induced, subspace first, by the orientation of `W^u(p)` and the product of the standard
orientation of `ℝ` with the image of the coorientation of `W^s(q)` under `ι`. -/
private theorem exists_basis_ker_orientation_eq_shortExactLeft {W : Type*} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W]
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (ι : (TangentSpace 𝓘(ℝ, E) z ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)) ≃ₗ[ℝ]
      W)
    (C : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) →ₗ[ℝ]
      ℝ × W)
    (hC : ∀ v, C v = (LinearMap.id.prodMap ι.toLinearMap)
      (negGradientTrajectoryComparison g hf p q z v))
    (hCs : Function.Surjective C) (hW : finrank ℝ W = manifoldMorseIndex 𝓘(ℝ, E) f q)
    (b : Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)))
    (hb : h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk hz = b.orientation) :
    ∃ b' : Basis (Fin k) ℝ (LinearMap.ker C),
      (∀ i, (b' i : Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) =
        Submodule.inclusion
          (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf) (b i)) ∧
      b'.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map C) hCs
        ((finrank_eq_card_basis b').trans (Fintype.card_fin _))
        (by rw [finrank_prod, finrank_self, hW])
        (Orientation.reindex ℝ _ (finCongr (hk.trans (add_assoc _ _ _)))
          (unstableSetOrientation g hf hp op hz.1.1))
        ((Basis.singleton (Fin 1) ℝ).orientation.prod
          (Orientation.map _ ι (stableCoorientation g hf hq oq hz.1.2)) (finrank_self ℝ)
          (ι.finrank_eq.symm.trans
            (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))) := by
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk
  have hex := h.exact_inclusion_negGradientTrajectoryComparison hf hp hq hpq hz
  -- The kernel of `C` is that of the comparison map, the range of the inclusion.
  have hexC : Function.Exact (Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf (q := q)
        (c := c))) C := by
    simpa [Function.Exact, hC] using hex.comp_injective (g' := LinearMap.id.prodMap ι.toLinearMap)
      (Function.injective_id.prodMap ι.injective) (map_zero _)
  set e := hexC.linearEquivOfInjective (Submodule.inclusion_injective _)
  refine ⟨b.map e, fun i ↦ by simp [e], ?_⟩
  -- Carry the sequence of the level slice to that of `ker C`, along `e`, the identity of
  -- `T_z W^u(p)` and `id × ι`.
  have key := Orientation.map_shortExact (Submodule.inclusion_injective _) hex
    (h.surjective_negGradientTrajectoryComparison hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hpq hz.1)
    (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk hz)
    (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.1.2)
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map C) hCs e
    (LinearEquiv.refl ℝ _) ((LinearEquiv.refl ℝ ℝ).prodCongr ι) (LinearMap.ext fun v ↦ by simp [e])
    (LinearMap.ext fun v ↦ hC v) (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk hz)
    ((Basis.singleton (Fin 1) ℝ).orientation.prod (stableCoorientation g hf hq oq hz.1.2)
      (finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
  rw [shortExact_unstableSetInterStableSetLevelOrientation, Orientation.map_refl,
    Equiv.refl_apply, Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply] at key
  rw [eq_comm, Orientation.shortExactLeft_eq_iff, Basis.orientation_map, ← hb]
  exact key.symm

end Orientation

variable {p r q y₀ z₀ : M} {m₁ m₂ : ℕ} {c₁ c₂ : ℝ}
  (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
  (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
  (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
  (hrq : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
  (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
    f ⁻¹' {c₁})
  (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
    f ⁻¹' {c₂})
  (ι : (TangentSpace 𝓘(ℝ, E) y₀ ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)) ≃ₗ[ℝ]
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀))

/-- **The orientation of the glued kernel at a broken trajectory.** Let the negative gradient
of `f` be Morse–Smale, and `p`, `r`, `q` nondegenerate critical points with
`ind p = m₁ + 1 + ind r` and `ind r = m₂ + 1 + ind q`, with orientations `op`, `or`, `oq` of their
unstable tangent spaces. Let `y₀` be a point of a level slice of `W^u(p) ∩ W^s(r)` and `z₀` one of
`W^u(r) ∩ W^s(q)`, with comparison maps `A` at `y₀` and `B = (B₁, B₂)` at `z₀`, and let `ι` be a
linear isomorphism from the normal space of `W^s(r)` at `y₀` onto the tangent space of `W^u(r)` at
`z₀` which carries the coorientation of `W^s(r)` to the orientation of `W^u(r)`, both induced by
`or`. Let `b₁` and `b₂` be positive bases of the tangent spaces of the two level slices, and
`w₀` a normal vector with `B (ι w₀) = (1, 0)`.

Orient the kernel of `G = (id × (B₂ ∘ ι)) ∘ A` from the orientation of `W^u(p)` and the standard
orientation of `ℝ` followed by the coorientation of `W^s(q)`, subspace first, as
`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation` orients the
spaces of trajectories. Then a basis `b` of `ker G` made of a gluing direction `b 0`, with
`A (b 0) = (0, w₀)`, then of `b₁`, then of vectors `v` with `A v = (0, ι⁻¹ (b₂ j))`, has orientation
`(-1) ^ (m₁ + 1)` times that of `ker G`.

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_of_broken`
states this for comparison maps read in Morse charts through `df`, with positive bases of the
kernels of the comparison maps; here the maps read the line through `-df` and the bases are those
of the tangent spaces of the level slices. -/
theorem basis_orientation_eq_shortExactLeft_ker_of_broken
    (hι : Orientation.map _ ι (stableCoorientation g hf hr or hy₀.1.2) =
      unstableSetOrientation g hf hr or hz₀.1.1)
    (b₁ : Basis (Fin m₁) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
        f ⁻¹' {c₁}) y₀)))
    (hb₁ : h.unstableSetInterStableSetLevelOrientation hf hp hr op or hpr hy₀ = b₁.orientation)
    (b₂ : Basis (Fin m₂) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c₂}) z₀)))
    (hb₂ : h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hrq hz₀ = b₂.orientation)
    {w₀ : TangentSpace 𝓘(ℝ, E) y₀ ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)}
    (hw₀ : negGradientTrajectoryComparison g hf r q z₀ (ι w₀) = (1, 0))
    (b : Basis (Fin (m₁ + m₂ + 1)) ℝ (LinearMap.ker ((LinearMap.id.prodMap
      (LinearMap.snd ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf r q z₀ ∘ₗ ι.toLinearMap)) ∘ₗ
        negGradientTrajectoryComparison g hf p r y₀)))
    (hb_0 : negGradientTrajectoryComparison g hf p r y₀ (b 0) = (0, w₀))
    (hb_1 : ∀ i, (b (Fin.castAdd m₂ i).succ : Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)) =
      Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf) (b₁ i))
    (hb_2 : ∀ j, negGradientTrajectoryComparison g hf p r y₀ (b (Fin.natAdd m₁ j).succ) =
      (0, ι.symm (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf) (b₂ j)))) :
    b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) • Orientation.shortExactLeft
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _)
      (h.surjective_prodMap_comp_negGradientTrajectoryComparison hf
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
        (ne_of_manifoldMorseIndex_eq_add_one_add hpr)
        (ne_of_manifoldMorseIndex_eq_add_one_add hrq) hy₀.1 hz₀.1 ι)
      ((finrank_eq_card_basis b).trans (Fintype.card_fin _))
      (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz₀.1.2)
      (Orientation.reindex ℝ _ (finCongr (by omega)) (unstableSetOrientation g hf hp op hy₀.1.1))
      ((Basis.singleton (Fin 1) ℝ).orientation.prod (stableCoorientation g hf hq oq hz₀.1.2)
        (finrank_self ℝ)
        (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz₀.1.2)) := by
  have hA := h.surjective_negGradientTrajectoryComparison hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints)
    (ne_of_manifoldMorseIndex_eq_add_one_add hpr) hy₀.1
  have hB := h.surjective_negGradientTrajectoryComparison hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
    (ne_of_manifoldMorseIndex_eq_add_one_add hrq) hz₀.1
  -- The comparison map at `y₀` followed by `ι`, a map onto `ℝ × T_{z₀} W^u(r)`.
  set A' := (LinearMap.id.prodMap ι.toLinearMap) ∘ₗ negGradientTrajectoryComparison g hf p r y₀
  have hA' : Function.Surjective A' := by
    rw [LinearMap.coe_comp, LinearMap.coe_prodMap]
    exact (Function.surjective_id.prodMap ι.surjective).comp hA
  have hR := finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hr hz₀.1.1
  have hc := finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz₀.1.2
  obtain ⟨b₁', hb₁'v, hb₁'⟩ := exists_basis_ker_orientation_eq_shortExactLeft hf h hp hr op or hpr
    hy₀ ι A' (fun _ ↦ rfl) hA' (ι.finrank_eq.symm.trans
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hr hy₀.1.2)) b₁ hb₁
  obtain ⟨b₂', hb₂'v, hb₂'⟩ := exists_basis_ker_orientation_eq_shortExactLeft hf h hr hq or oq hrq
    hz₀ (LinearEquiv.refl ℝ _) _ (fun _ ↦ rfl) hB hc b₂ hb₂
  rw [hι] at hb₁'
  rw [Orientation.map_refl, Equiv.refl_apply] at hb₂'
  -- The kernel of `G` is that of `(id × B₂) ∘ (id × ι) ∘ A`, the form that Tau Ceti's lemma reads.
  suffices H : ∀ (G : Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀) →ₗ[ℝ]
        ℝ × (TangentSpace 𝓘(ℝ, E) z₀ ⧸
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z₀)))
      (_ : LinearMap.id.prodMap
        (LinearMap.snd ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf r q z₀) ∘ₗ A' = G)
      (hGs : Function.Surjective G) (b : Basis (Fin (m₁ + m₂ + 1)) ℝ (LinearMap.ker G)),
      A' (b 0) = (0, ι w₀) → (∀ i, (b (Fin.castAdd m₂ i).succ : Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)) = b₁' i) →
      (∀ j, A' (b (Fin.natAdd m₁ j).succ) = (0, (b₂' j : Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet r) z₀)))) →
      b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) • Orientation.shortExactLeft
        (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map G) hGs
        ((finrank_eq_card_basis b).trans (Fintype.card_fin _))
        (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz₀.1.2)
        (Orientation.reindex ℝ _ (finCongr (by omega))
          (unstableSetOrientation g hf hp op hy₀.1.1))
        ((Basis.singleton (Fin 1) ℝ).orientation.prod (stableCoorientation g hf hq oq hz₀.1.2)
          (finrank_self ℝ) hc) by
    exact H _ (LinearMap.ext fun _ ↦ rfl) _ b
      ((congrArg (LinearMap.id.prodMap ι.toLinearMap) hb_0).trans (by simp))
      (fun i ↦ (hb_1 i).trans (hb₁'v i).symm)
      (fun j ↦ (congrArg (LinearMap.id.prodMap ι.toLinearMap) (hb_2 j)).trans (by simp [hb₂'v]))
  rintro _ rfl _ b hb_0 hb_1 hb_2
  exact Orientation.basis_orientation_eq_shortExactLeft_ker_prodMap_comp_ker_prod_cons hA' hB
    (fun _ ↦ rfl) (unstableSetOrientation g hf hp op hy₀.1.1)
    (unstableSetOrientation g hf hr or hz₀.1.1) (stableCoorientation g hf hq oq hz₀.1.2)
    (by omega) (by omega) hR hc b₁' b₂'
    (by rw [hb₁']) (by rw [hb₂'])
    hw₀ b hb_0 hb_1 hb_2

end IsMorseSmaleGradient

end SymplecticGeometry

end
