/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Complement
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.Orientation.Prod
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# Two blocks of vectors give positive bases near a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale, and `p`, `r`, `q` nondegenerate critical
points with `ind p = m₁ + 1 + ind r` and `ind r = m₂ + 1 + ind q`, oriented by `op`, `or`, `oq`.
Let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀ ∈ W^u(p) ∩ W^s(r)`, and `zₙ = φ_{Tₙ} yₙ` tend to
`z₀ ∈ W^u(r) ∩ W^s(q)` with `Tₙ → ∞`. Write `Dₙ` for the derivative of `φ_{Tₙ}` at `yₙ`.

Identify the tangent spaces of `W^u(p)` at `yₙ` and at `y₀` with the fixed space
`unstableTangent g hf p` by isomorphisms `τₙ`, `τ₀` that carry `op` to
`unstableSetOrientation` and converge in a chart at `y₀`, such as those of
`SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet`. Let `K'` be the
subspace that `τ₀` sends onto the tangent space of `W^u(p) ∩ W^s(r)` at `y₀` (the kernel of the
map to the normal space of `W^s(r)`), and `jC : C → unstableTangent g hf p` an injective linear
map onto a complement of `K'`; `C` is a normed space of its own, since `unstableTangent g hf p`
carries no norm. This file proves that the orientation of `W^u(p) ∩ W^s(q)` at `yₙ` is read on
two blocks of vectors:

1. `τₙ (κₙ,ᵢ - jC γₙ,ᵢ)`, `i < m₁ + 1`, with `κₙ,ᵢ ∈ K'` tending to the image under `τ₀⁻¹` of a
   positive basis of the tangent space of `W^u(p) ∩ W^s(r)` at `y₀`, `γₙ,ᵢ ∈ C`, and the images
   under `Dₙ` tangent to `W^s(q)`;
2. `τₙ (jC γ'ₙ,ⱼ)`, `j < m₂ + 1`, with `γ'ₙ,ⱼ ∈ C`, the images under `Dₙ` tangent to `W^s(q)` and
   tending, read in a chart at `z₀`, to a positive basis of the tangent space of
   `W^u(r) ∩ W^s(q)` at `z₀`.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken`:
  eventually the two blocks form a basis of the tangent space of `W^u(p) ∩ W^s(q)` at `yₙ`
  that is positive for `unstableSetInterStableSetOrientation`. No sign appears.

The proof: the second block followed by lifts in `C` of a positive basis of the normal space of
`W^s(q)` at `zₙ` is eventually a basis of `C` positive for the orientation that matches `C` with
the normal space of `W^s(r)` at `y₀`
(`SymplecticGeometry.IsMorseSmaleGradient.eventually_exists_basis_append_orientation_eq_of_broken`).
The lifts exist since the first block shows that `K'` and `C` have the same image in that normal
space. Along `K' ⊕ C`, subtracting the `γₙ,ᵢ` is unitriangular, so the basis of the kernel at `yₙ`
made of the two blocks has the orientation induced by the product of the orientations of the
`κₙ,ᵢ` and of `C` (`Orientation.exists_basis_orientation_eq_shortExactLeft_reindex_map_prodEquivOfIsCompl_prod`).
The `κₙ,ᵢ` tend to a basis of `K'`, so their orientation is eventually the limit's
(`Module.Basis.eventually_orientation_eq_of_tendsto`); at `y₀`, that product orientation is `op`,
by the definition of `unstableSetInterStableSetOrientation` of `p` and `r`. Then `τₙ` carries the
short exact sequence of the kernel to that of `W^u(p) ∩ W^s(q)` at `yₙ`
(`Orientation.map_shortExact`), and the flow carries the coorientation of `W^s(q)` from `yₙ` to
`zₙ` (`SymplecticGeometry.stableCoorientation_negGradientFlow`).

When `ind q = 0` and the coorientation of `W^s(q)` is the negative orientation of the zero space,
no basis has that orientation; then the statement for `-op`, `-or`, `-oq`, which has the same
hypotheses and conclusion, is the one proved.

This is the counterpart, for any metric, of Tau Ceti's
`IsAdaptedPseudoGradient.eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken`
(namespace `TauCeti`, in `TauCeti/Geometry/Manifold/Morse/Boundary/Broken/Orientation.lean`), for
an adapted pseudo-gradient. There the comparison maps converge; here no limit of the vectors of
the blocks in `C` is used, and the proof does not follow Tau Ceti's.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p r q : M}

/-- In dimension zero the coorientation of `W^s(q)` defined by the positive orientation of
`unstableTangent g hf q` is the positive orientation. -/
private theorem stableCoorientation_positiveOrientation_of_isEmpty
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    [IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))] {z : M}
    (hz : z ∈ Flow.stableSet (negGradientFlow g hf) q) :
    stableCoorientation g hf hq positiveOrientation hz = positiveOrientation := by
  obtain ⟨T, hT⟩ := exists_forall_le_negGradientFlow_mem_stableSliceChart_source hq hz
  rw [stableCoorientation_eq g hf hq _ hz rfl hT, stableCoorientationAt_def,
    stableSliceOrientation_def, Orientation.map_positiveOrientation_of_isEmpty,
    Orientation.map_positiveOrientation_of_isEmpty]

/-- **Near a once-broken trajectory, two blocks of vectors give positive bases.** Let the
negative gradient be Morse–Smale, `p`, `r`, `q` nondegenerate critical points with
`ind p = m₁ + 1 + ind r` and `ind r = m₂ + 1 + ind q`, oriented by `op`, `or`, `oq`, and `B` a box
chart at `r` reading `W^s(r)` and `W^u(r)` on a closed ball. Let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to
`y₀ ∈ W^u(p) ∩ W^s(r)` and `Tₙ → ∞` with `zₙ = φ_{Tₙ} yₙ → z₀ ∈ W^u(r) ∩ W^s(q)`, and write `Dₙ`
for the derivative of `φ_{Tₙ}` at `yₙ`. Let

* `τ n` and `τ₀` be isomorphisms from `unstableTangent g hf p` onto the tangent spaces of `W^u(p)`
  at `yₙ` and `y₀` carrying `op` to `unstableSetOrientation` (eventually, for `τ n`), and `F` a map
  continuous at `y₀` that reads them in a chart `e₀` of the maximal `C¹` atlas at `y₀`;
* `jC : C →ₗ[ℝ] unstableTangent g hf p` injective, with range a complement of the subspace `K'`
  that `τ₀` sends to the kernel of the map to the normal space of `W^s(r)` at `y₀`;
* `κ n i ∈ K'` tending to `τ₀⁻¹ (b i)`, for a basis `b` of the tangent space of `W^u(p) ∩ W^s(r)`
  at `y₀` positive for `unstableSetInterStableSetOrientation`, and `γ n i ∈ C`, with
  `Dₙ (τ n (κ n i - jC (γ n i)))` eventually tangent to `W^s(q)`;
* `γ' n j ∈ C` with `Dₙ (τ n (jC (γ' n j)))` eventually tangent to `W^s(q)` and tending, read in a
  chart `e` at `z₀`, to a basis `b'` of the tangent space of `W^u(r) ∩ W^s(q)` at `z₀` positive for
  `unstableSetInterStableSetOrientation`.

Then eventually the vectors `τ n (κ n i - jC (γ n i))` followed by the `τ n (jC (γ' n j))` form a
basis of the tangent space of `W^u(p) ∩ W^s(q)` at `yₙ` positive for
`unstableSetInterStableSetOrientation`. -/
theorem eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken
    (h : IsMorseSmaleGradient g f) (B : NegGradientBoxChart g hf r)
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {m₁ m₂ : ℕ}
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    {y : ℕ → M} {T : ℕ → ℝ}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    (τ₀ : unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀))
    (hτ₀ : Orientation.map _ τ₀ op = unstableSetOrientation g hf hp op hy₀.1)
    (τ : ∀ n, unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)))
    (hτ : ∀ᶠ n in atTop, Orientation.map _ (τ n) op = unstableSetOrientation g hf hp op (hyn n).1)
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {F : M → (unstableTangent g hf p →L[ℝ] E)} (hF : ContinuousAt F y₀)
    (hFτ₀ : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ (τ₀ v : E) = F y₀ v)
    (hFτ : ∀ᶠ n in atTop, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) (τ n v : E) = F (y n) v)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (jC : C →ₗ[ℝ] unstableTangent g hf p)
    (hjC : Function.Injective jC)
    (hC : IsCompl (LinearMap.ker
      (((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap)) (LinearMap.range jC))
    (b : Module.Basis (Fin (m₁ + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r) y₀)))
    (hb : b.orientation = h.unstableSetInterStableSetOrientation hf hp hr op or hk₁ hy₀)
    {κ : ℕ → Fin (m₁ + 1) → unstableTangent g hf p}
    (hκK : ∀ n i, κ n i ∈ LinearMap.ker
      (((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap))
    (hκ : Tendsto κ atTop (𝓝 fun i ↦ τ₀.symm
      (Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)
        (b i))))
    {γ : ℕ → Fin (m₁ + 1) → C}
    (hγS : ∀ᶠ n in atTop, ∀ i,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
        (τ n (κ n i - jC (γ n i)) : E) ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
        (negGradientFlow g hf (T n) (y n))))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source)
    (b' : Module.Basis (Fin (m₂ + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀)))
    (hb' : b'.orientation = h.unstableSetInterStableSetOrientation hf hr hq or oq hk₂ hz₀)
    {γ' : ℕ → Fin (m₂ + 1) → C}
    (hγ'S : ∀ᶠ n in atTop, ∀ j,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
        (τ n (jC (γ' n j)) : E) ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
        (negGradientFlow g hf (T n) (y n))))
    (hγ' : Tendsto (fun n j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
          (τ n (jC (γ' n j)) : E))) atTop
      (𝓝 fun j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (b' j : E))) :
    ∀ᶠ n in atTop, ∃ bn : Module.Basis (Fin (m₁ + 1 + (m₂ + 1))) ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) (y n))),
      (∀ i, (bn i : E) = Fin.append (fun i ↦ (τ n (κ n i - jC (γ n i)) : E))
        (fun l ↦ (τ n (jC (γ' n l)) : E)) i) ∧
      bn.orientation = h.unstableSetInterStableSetOrientation hf hp hq op oq
        (k := m₁ + 1 + (m₂ + 1)) (by omega) (hyn n) := by
  have hzq (n : ℕ) : negGradientFlow g hf (T n) (y n) ∈ (negGradientFlow g hf).stableSet q :=
    Flow.isInvariant_stableSet _ q (T n) (hyn n).2
  -- Reduce to the case where the coorientation of `W^s(q)` at every `zₙ` is that of a basis.
  wlog hβ : ∀ n, ∃ β : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
      (TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf (T n) (y n)))),
      β.orientation = stableCoorientation g hf hq oq (hzq n) generalizing op or oq with H
  · have hfin (n : ℕ) := finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq
      (hzq n)
    -- Otherwise `ind q = 0`, and `oq` is the negative orientation of the zero space.
    have hq0 : IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) := by
      refine Fin.isEmpty_iff.2 (Nat.eq_zero_of_not_pos fun hpos ↦ hβ fun n ↦ ?_)
      have : Nonempty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) := ⟨⟨0, hpos⟩⟩
      exact ⟨(stableCoorientation g hf hq oq (hzq n)).someBasis (by simp [hfin n]),
        Orientation.someBasis_orientation _ _⟩
    have hpos (n : ℕ) : ∃ β : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
        (TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
            (negGradientFlow g hf (T n) (y n)))),
        β.orientation = positiveOrientation :=
      ⟨Module.finBasisOfFinrankEq ℝ _ (hfin n), Module.Basis.orientation_isEmpty _⟩
    have hpos' (o : Orientation ℝ (unstableTangent g hf q)
        (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) (ho : o = positiveOrientation) (n : ℕ) :
        ∃ β : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
          (TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
              (negGradientFlow g hf (T n) (y n)))),
          β.orientation = stableCoorientation g hf hq o (hzq n) := by
      obtain ⟨β, hβo⟩ := hpos n
      subst ho
      exact ⟨β, hβo.trans (stableCoorientation_positiveOrientation_of_isEmpty hq (hzq n)).symm⟩
    rcases oq.eq_or_eq_neg_of_isEmpty with rfl | rfl
    · exact absurd (hpos' _ rfl) hβ
    · have hop : Orientation.map _ τ₀ (-op) = unstableSetOrientation g hf hp (-op) hy₀.1 := by
        rw [Orientation.map_neg, hτ₀, unstableSetOrientation_neg]
      have hτ' : ∀ᶠ n in atTop, Orientation.map _ (τ n) (-op) =
          unstableSetOrientation g hf hp (-op) (hyn n).1 :=
        hτ.mono fun n hn ↦ by rw [Orientation.map_neg, hn, unstableSetOrientation_neg]
      have hb₁ : b.orientation = h.unstableSetInterStableSetOrientation hf hp hr (-op) (-or) hk₁
          hy₀ := by
        rw [hb, unstableSetInterStableSetOrientation_neg_left,
          unstableSetInterStableSetOrientation_neg_right]
        exact (neg_neg (G := Orientation ℝ _ (Fin (m₁ + 1))) _).symm
      have hb₁' : b'.orientation = h.unstableSetInterStableSetOrientation hf hr hq (-or)
          positiveOrientation hk₂ hz₀ := by
        rw [hb']; simp
      have := H (-op) (-or) positiveOrientation hop hτ' hb₁ hb₁' (hpos' _ rfl)
      simpa using this
  have : FiniteDimensional ℝ C := Module.Finite.of_injective jC hjC
  have hp0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints
  have hr0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints
  have hq0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints
  -- The map `π₀` to the normal space of `W^s(r)` at `y₀`, read through `τ₀`, and its kernel `K'`.
  set π₀ := ((Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
      τ₀.toLinearMap with hπ₀
  set K' := LinearMap.ker π₀ with hK'
  set eC := LinearEquiv.ofInjective jC hjC
  have hπ₀s : Function.Surjective π₀ :=
    (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hr0 hy₀).comp τ₀.surjective
  have hfinW : Module.finrank ℝ (unstableTangent g hf p) = manifoldMorseIndex 𝓘(ℝ, E) f p :=
    finrank_unstableTangent (g := g) (hf := hf) hp
  have hfinK' : Module.finrank ℝ K' = m₁ + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π₀
    have h2 : Module.finrank ℝ (LinearMap.range π₀) = manifoldMorseIndex 𝓘(ℝ, E) f r := by
      rw [LinearMap.range_eq_top.2 hπ₀s, finrank_top]
      exact finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hr hy₀.2
    rw [h2, hfinW, hk₁, ← hK'] at h1
    omega
  have hfinN : Module.finrank ℝ (LinearMap.range jC) = manifoldMorseIndex 𝓘(ℝ, E) f r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    rw [hfinK', hfinW, hk₁] at h1
    omega
  have hfinC : Module.finrank ℝ C = manifoldMorseIndex 𝓘(ℝ, E) f r :=
    eC.finrank_eq.trans hfinN
  have hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r := by omega
  have hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E := by
    have h1 : Module.finrank ℝ (unstableTangent g hf p) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le (unstableTangent g hf p)
    omega
  -- The vectors of `C` in the tangent spaces at `yₙ` and `y₀`, and the orientation `oC` of `C`.
  let ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n) := fun n ↦ LinearMap.toContinuousLinearMap
    ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))).subtype ∘ₗ
        (τ n).toLinearMap ∘ₗ jC)
  let ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀ := LinearMap.toContinuousLinearMap
    ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype ∘ₗ
        τ₀.toLinearMap ∘ₗ jC)
  have hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) r) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)) := by
    -- The composite is `π₀ ∘ jC`, by unfolding `ι₀`.
    change Function.Bijective (π₀ ∘ₗ jC)
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ hjC ?_, fun x ↦ ?_⟩
    · rw [map_zero]
      exact (Submodule.disjoint_def.1 hC.disjoint) _ (LinearMap.mem_ker.2 hc)
        (LinearMap.mem_range_self _ _)
    · obtain ⟨v, rfl⟩ := hπ₀s x
      obtain ⟨k, hk, c, ⟨c', rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := v))
      exact ⟨c', by simp [LinearMap.mem_ker.1 hk]⟩
  let oC : Orientation ℝ C (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) :=
    (Orientation.map _ (LinearEquiv.ofBijective _ hι₀)).symm (stableCoorientation g hf hr or hy₀.2)
  have hoC : oC.map _ (LinearEquiv.ofBijective _ hι₀) = stableCoorientation g hf hr or hy₀.2 :=
    Equiv.apply_symm_apply _ _
  have hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)) := by
    let jL : C →L[ℝ] unstableTangent g hf p := LinearMap.toContinuousLinearMap jC
    have h0 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E) = F y₀ ∘L jL :=
      ContinuousLinearMap.ext fun c ↦ hFτ₀ (jC c)
    rw [h0]
    have h3 : Tendsto (fun n ↦ F (y n) ∘L jL) atTop (𝓝 (F y₀ ∘L jL)) :=
      ((ContinuousLinearMap.precomp E jL).continuous.tendsto _).comp (hF.tendsto.comp hy)
    refine Tendsto.congr' ?_ h3
    filter_upwards [hFτ] with n hn
    exact ContinuousLinearMap.ext fun c ↦ (hn (jC c)).symm
  -- The maps `πq n` to the normal spaces of `W^s(q)` at `yₙ`, and the transport `eW n` to `zₙ`.
  let πq : ∀ n, unstableTangent g hf p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (y n) ⧸ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) (y n)) := fun n ↦
    ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) (y n))).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))).subtype) ∘ₗ
      (τ n).toLinearMap
  have hπqs (n : ℕ) : Function.Surjective (πq n) :=
    (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hq0 (hyn n)).comp (τ n).surjective
  let eW : ∀ n, (TangentSpace 𝓘(ℝ, E) (y n) ⧸ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) (y n))) ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf (T n) (y n))) := fun n ↦
    Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf) one_ne_zero
      (Flow.isInvariant_stableSet _ q) (T n) rfl
  have hS (n : ℕ) (v : unstableTangent g hf p)
      (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (τ n v : E) ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf (T n) (y n)))) : πq n v = 0 := by
    rw [← (eW n).map_eq_zero_iff]
    exact (Flow.mfderivQuotientEquiv_mk _ _ _ _ _ _).trans
      ((Submodule.Quotient.mk_eq_zero _).2 hv)
  have hπa : ∀ᶠ n in atTop, ∀ i, πq n (κ n i - jC (γ n i)) = 0 :=
    hγS.mono fun n hn i ↦ hS n _ (hn i)
  have hπc : ∀ᶠ n in atTop, ∀ j, πq n (jC (γ' n j)) = 0 :=
    hγ'S.mono fun n hn j ↦ hS n _ (hn j)
  -- The limit of the `κ n` is a basis of `K'`, so the `κ n` eventually are too.
  let κ₀ : Fin (m₁ + 1) → unstableTangent g hf p := fun i ↦ τ₀.symm
    (Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) (b i))
  have hκ₀K (i : Fin (m₁ + 1)) : κ₀ i ∈ K' := by
    simp only [hK', hπ₀, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, κ₀,
      LinearEquiv.apply_symm_apply]
    exact (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hr
      hy₀).apply_apply_eq_zero (b i)
  have hκ₀li : LinearIndependent ℝ κ₀ :=
    (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (Submodule.inclusion_injective _))).map'
      _ τ₀.symm.ker
  have hcard : Fintype.card (Fin (m₁ + 1)) = Module.finrank ℝ K' := by simp [hfinK']
  let bH₀ : Module.Basis (Fin (m₁ + 1)) ℝ K' := basisOfLinearIndependentOfCardEqFinrank
    (b := fun i ↦ (⟨κ₀ i, hκ₀K i⟩ : K')) (LinearIndependent.of_comp K'.subtype hκ₀li) hcard
  -- Neither `unstableTangent g hf p` nor `K'` carries a norm: read the limits in `E` and in
  -- the coordinates of `bH₀`.
  let κE : ℕ → Fin (m₁ + 1) → E := fun n i ↦ (κ n i : TangentSpace 𝓘(ℝ, E) p)
  let κ₀E : Fin (m₁ + 1) → E := fun i ↦ (κ₀ i : TangentSpace 𝓘(ℝ, E) p)
  have hκE : Tendsto κE atTop (𝓝 κ₀E) :=
    tendsto_pi_nhds.2 fun i ↦ ((unstableTangent g hf p).subtypeL.continuous.tendsto _).comp
      (tendsto_pi_nhds.1 hκ i)
  have hκ₀E : LinearIndependent ℝ κ₀E :=
    hκ₀li.map' (unstableTangent g hf p).subtype (Submodule.ker_subtype _)
  have hκli : ∀ᶠ n in atTop, LinearIndependent ℝ (κ n) :=
    (hκE.eventually hκ₀E.eventually).mono fun n hn ↦
      LinearIndependent.of_comp (unstableTangent g hf p).subtype hn
  let φ := (bH₀.equivFun : K' →ₗ[ℝ] Fin (m₁ + 1) → ℝ)
  have hκK' : Tendsto (fun n i ↦ bH₀.equivFun (⟨κ n i, hκK n i⟩ : K')) atTop
      (𝓝 ⇑((Pi.basisFun ℝ (Fin (m₁ + 1))))) := by
    have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have h1 : bH₀.equivFun (bH₀ i) = Pi.basisFun ℝ (Fin (m₁ + 1)) i := by
      funext j
      rw [Module.Basis.equivFun_self, Pi.basisFun_apply]
      simp [Pi.single_apply, eq_comm]
    rw [← h1]
    refine (hφ.tendsto _).comp (tendsto_subtype_rng.2 ?_)
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact tendsto_pi_nhds.1 hκ i
  have hbHo := (Pi.basisFun ℝ (Fin (m₁ + 1))).eventually_orientation_eq_of_tendsto hκK'
  -- Eventually `K'` and `C` have the same image in the normal space of `W^s(q)` at `yₙ`.
  have hsurjC : ∀ᶠ n in atTop, Function.Surjective (πq n ∘ₗ jC) := by
    filter_upwards [hκli, hπa] with n hli ha x
    let bH : Module.Basis (Fin (m₁ + 1)) ℝ K' := basisOfLinearIndependentOfCardEqFinrank
      (b := fun i ↦ (⟨κ n i, hκK n i⟩ : K')) (LinearIndependent.of_comp K'.subtype hli) hcard
    obtain ⟨v, rfl⟩ := hπqs n x
    obtain ⟨k, hk, c, ⟨c', rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := v))
    have hk' : πq n k = ∑ i, bH.repr ⟨k, hk⟩ i • πq n (jC (γ n i)) := by
      have h1 := congrArg (fun u : K' ↦ πq n u) (bH.sum_repr ⟨k, hk⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, bH,
        coe_basisOfLinearIndependentOfCardEqFinrank] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_eq_zero, ← smul_sub, ← map_sub, ha i,
        smul_zero]
    refine ⟨c' + ∑ i, bH.repr ⟨k, hk⟩ i • γ n i, ?_⟩
    simp only [LinearMap.comp_apply, map_add, map_sum, map_smul, hk']
    exact add_comm _ _
  -- Lifts in `C` of positive bases of the normal spaces of `W^s(q)` at `zₙ`.
  choose β hβo using hβ
  have hw0 (n : ℕ) : ∃ w : Fin (manifoldMorseIndex 𝓘(ℝ, E) f q) → C,
      Function.Surjective (πq n ∘ₗ jC) → ∀ l, πq n (jC (w l)) = (eW n).symm (β n l) := by
    by_cases hs : Function.Surjective (πq n ∘ₗ jC)
    · exact ⟨fun l ↦ (hs ((eW n).symm (β n l))).choose, fun _ l ↦ (hs _).choose_spec⟩
    · exact ⟨0, fun h' ↦ absurd h' hs⟩
  choose w hw using hw0
  have hw' : ∀ᶠ n in atTop, ∃ β' : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
        (TangentSpace 𝓘(ℝ, E) (negGradientFlow g hf (T n) (y n)) ⧸ Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
            (negGradientFlow g hf (T n) (y n)))),
      (∀ l, β' l = Submodule.Quotient.mk
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (ι n (w n l)))) ∧
        β'.orientation = stableCoorientation g hf hq oq
          (Flow.isInvariant_stableSet (negGradientFlow g hf) q (T n) (hyn n).2) := by
    filter_upwards [hsurjC] with n hn
    refine ⟨β n, fun l ↦ ?_, hβo n⟩
    rw [← Flow.mfderivQuotientEquiv_mk (contMDiff_negGradientFlow_apply g hf le_rfl hf)
      one_ne_zero (Flow.isInvariant_stableSet _ q) (T n) rfl]
    -- The class of `ι n (w n l)` is `πq n (jC (w n l))`, by unfolding `ι`.
    change β n l = eW n (πq n (jC (w n l)))
    rw [hw n hn l, LinearEquiv.apply_symm_apply]
  -- The second block and the lifts form a basis of `C` positive for `oC`.
  have key := h.eventually_exists_basis_append_orientation_eq_of_broken B hr hind hind' or hρ hB hq
    oq hk₂ hy₀.2 hz₀ (fun n ↦ (hyn n).2) hy hT hyz ι₀ hι₀ oC hoC he₀ hy₀e hι he hz₀e b' hb'
    hγ'S hγ' hw'
  -- At `y₀`, the product orientation of `K' ⊕ C` is `op`.
  have hO : Orientation.map _ (Submodule.prodEquivOfIsCompl K' (LinearMap.range jC) hC)
      (bH₀.orientation.prod (oC.map _ eC) hfinK' hfinN) =
      Orientation.reindex ℝ _ (finCongr hk₁) op := by
    have : Nonempty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)) := ⟨⟨0, hind⟩⟩
    let Bc₀ := oC.someBasis (by simp [hfinC])
    obtain ⟨B₀, hB₀₁, hB₀₂, hB₀⟩ :=
      Orientation.exists_basis_orientation_eq_map_prodEquivOfIsCompl_prod hC bH₀ (Bc₀.map eC) 0
        hfinK' hfinN
    rw [Module.Basis.orientation_map, Orientation.someBasis_orientation] at hB₀
    rw [← hB₀]
    have he₁ : (Bc₀.map (LinearEquiv.ofBijective _ hι₀)).orientation =
        stableCoorientation g hf hr or hy₀.2 := by
      rw [Module.Basis.orientation_map, Orientation.someBasis_orientation, hoC]
    have hiff := h.unstableSetInterStableSetOrientation_eq_orientation_iff hf hp hr op or hk₁ hy₀ b
      _ he₁ (B₀.map τ₀) (fun i ↦ by simp [hB₀₁, bH₀, κ₀])
      (fun j ↦ by rw [Module.Basis.map_apply, hB₀₂]; rfl)
    have h2 := hiff.1 hb.symm
    rw [Module.Basis.orientation_map, ← hτ₀, ← Orientation.map_reindex] at h2
    exact (Orientation.map _ τ₀).injective h2
  have hk : manifoldMorseIndex 𝓘(ℝ, E) f p =
      m₁ + 1 + (m₂ + 1) + manifoldMorseIndex 𝓘(ℝ, E) f q := by omega
  filter_upwards [key, hbHo, hκli, hπa, hπc, hsurjC, hτ] with n ⟨Bc, hBc, hBco⟩ hon hli ha hc hs hτn
  let bH : Module.Basis (Fin (m₁ + 1)) ℝ K' := basisOfLinearIndependentOfCardEqFinrank
    (b := fun i ↦ (⟨κ n i, hκK n i⟩ : K')) (LinearIndependent.of_comp K'.subtype hli) hcard
  have hbH : bH.orientation = bH₀.orientation := by
    have h1 := hon (bH.map bH₀.equivFun) (by
      rw [Module.Basis.coe_map, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl)
    have hstd : bH₀.map bH₀.equivFun = Pi.basisFun ℝ (Fin (m₁ + 1)) :=
      Module.Basis.eq_of_apply_eq fun i ↦ by
        rw [Module.Basis.map_apply]
        funext j
        rw [Module.Basis.equivFun_self, Pi.basisFun_apply]
        simp [Pi.single_apply, eq_comm]
    rw [Module.Basis.orientation_map, ← hstd, Module.Basis.orientation_map] at h1
    exact (Orientation.map _ bH₀.equivFun).injective h1
  have hfinq := finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq (hyn n).2
  have hfinker : Module.finrank ℝ (LinearMap.ker (πq n)) = m₁ + 1 + (m₂ + 1) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (πq n)
    have h2 : Module.finrank ℝ (LinearMap.range (πq n)) = manifoldMorseIndex 𝓘(ℝ, E) f q := by
      rw [LinearMap.range_eq_top.2 (hπqs n), finrank_top]
      exact hfinq
    rw [h2, hfinW] at h1
    omega
  let bW := (β n).map (eW n).symm
  have hbW : bW.orientation = stableCoorientation g hf hq oq (hyn n).2 := by
    rw [Module.Basis.orientation_map, hβo n,
      ← stableCoorientation_negGradientFlow g hf hq oq (hyn n).2 (T n), ← Orientation.map_symm,
      Equiv.symm_apply_apply]
  -- The two blocks form a basis of the kernel of `πq n`, oriented through the short exact sequence.
  obtain ⟨Bk, hBk₁, hBk₂, hBko⟩ :=
    Orientation.exists_basis_orientation_eq_shortExactLeft_reindex_map_prodEquivOfIsCompl_prod hC
      bH (Bc.map eC) (fun i ↦ eC (γ n i)) hfinK' (hfinN.trans hk₂) (πq n) (hπqs n) bW hfinker hfinq
      (fun l ↦ by rw [Module.Basis.map_apply, hBc, Fin.append_right, LinearEquiv.ofInjective_apply,
        hw n hs l, Module.Basis.map_apply])
      (fun i ↦ by simpa [bH, eC] using ha i)
      (fun j ↦ by
        rw [Module.Basis.map_apply, hBc, Fin.append_left, LinearEquiv.ofInjective_apply]
        exact hc j)
  -- `τ n` carries the kernel of `πq n` onto the tangent space of `W^u(p) ∩ W^s(q)` at `yₙ`.
  have hmem (v : LinearMap.ker (πq n)) : (τ n v).1 ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) (y n)) := by
    rw [h.span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq (hyn n)]
    exact ⟨(τ n v).2, (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 v.2)⟩
  let eU₀ : LinearMap.ker (πq n) →ₗ[ℝ] Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) (y n)) :=
    LinearMap.codRestrict _ ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))).subtype ∘ₗ
        (τ n).toLinearMap ∘ₗ (LinearMap.ker (πq n)).subtype) hmem
  have heU₀ : Function.Injective eU₀ := by
    intro u v huv
    have h1 := congrArg Subtype.val huv
    exact Subtype.ext ((τ n).injective (Subtype.ext h1))
  have hfinI := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk (hyn n)
  let eU := LinearEquiv.ofBijective eU₀ ⟨heU₀,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinker.trans hfinI.symm)).1 heU₀⟩
  have hval (v : LinearMap.ker (πq n)) : ((eU v : _) : E) = (τ n v : E) := rfl
  refine ⟨Bk.map eU, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Module.Basis.map_apply, hval, hBk₁, Fin.append_left]
      simp [bH, eC]
    · rw [Module.Basis.map_apply, hval, hBk₂, Fin.append_right, Module.Basis.map_apply, hBc,
        Fin.append_left, LinearEquiv.ofInjective_apply]
  · have hmain := Orientation.map_shortExact (LinearMap.ker (πq n)).injective_subtype
      (πq n).exact_subtype_ker_map (hπqs n) hfinker hfinq (Submodule.inclusion_injective _)
      (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq (hyn n))
      (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hq0 (hyn n)) eU (τ n)
      (LinearEquiv.refl ℝ _) (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
      (Orientation.shortExactLeft (LinearMap.ker (πq n)).injective_subtype
        (πq n).exact_subtype_ker_map (hπqs n) hfinker hfinq
        (Orientation.reindex ℝ _ (finCongr (add_assoc (m₁ + 1) (m₂ + 1) _).symm)
          (Orientation.map _ (Submodule.prodEquivOfIsCompl K' (LinearMap.range jC) hC)
            (bH.orientation.prod (Bc.map eC).orientation hfinK' (hfinN.trans hk₂))))
        bW.orientation) bW.orientation
    have hV : Orientation.map _ (τ n)
        (Orientation.reindex ℝ _ (finCongr (add_assoc (m₁ + 1) (m₂ + 1) _).symm)
          (Orientation.map _ (Submodule.prodEquivOfIsCompl K' (LinearMap.range jC) hC)
            (bH.orientation.prod (Bc.map eC).orientation hfinK' (hfinN.trans hk₂)))) =
        Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op (hyn n).1) := by
      rw [hbH, Module.Basis.orientation_map, hBco, Orientation.map_reindex eC (finCongr hk₂) oC,
        Orientation.prod_reindex_finCongr_right,
        Orientation.map_reindex (Submodule.prodEquivOfIsCompl K' (LinearMap.range jC) hC), hO,
        Orientation.reindex_finCongr_reindex_finCongr,
        Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_reindex (τ n), hτn]
    rw [Orientation.shortExact_shortExactLeft, hV, ← hBko, Orientation.map_refl,
      Equiv.refl_apply, hbW] at hmain
    rw [eq_comm, unstableSetInterStableSetOrientation_eq_iff, Module.Basis.orientation_map]
    exact hmain.symm

end IsMorseSmaleGradient

end SymplecticGeometry

end
