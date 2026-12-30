/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.TwoBlocks
import SymplecticGeometry.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Tendsto
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.LevelProjection
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality

/-!
# Level bases near a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale, and `p`, `r`, `q` nondegenerate critical
points with `ind p = m₁ + 1 + ind r` and `ind r = m₂ + 1 + ind q`, oriented by `op`, `or`, `oq`.
Let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀ ∈ W^u(p) ∩ W^s(r)`, and `zₙ = φ_{Tₙ} yₙ` tend to
`z₀ ∈ W^u(r) ∩ W^s(q)` with `Tₙ → ∞`. This file reads the orientation of the level slice of
`W^u(p) ∩ W^s(q)` through `yₙ` on vectors built from positive bases `u` and `v` of the level
slices of `W^u(p) ∩ W^s(r)` at `y₀` and of `W^u(r) ∩ W^s(q)` at `z₀`, and from a gluing vector
whose image under the flow tends to a vector `w` along which `f` decreases at `z₀`. The setting
and the names are those of
`eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken`
(`Orientation/Broken/TwoBlocks.lean`).

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`:
  eventually the projections onto the kernel of `df_{yₙ}` along `-∇f(yₙ)` of the gluing vector,
  of the first block and of the second block form a basis of the tangent space of the level
  slice of `W^u(p) ∩ W^s(q)` at `yₙ`, of orientation `(-1) ^ (m₁ + 1)` times
  `unstableSetInterStableSetLevelOrientation`.

The proof applies the two-block theorem with `m₁ + 1` and `m₂ + 1` vectors. The last vector of
the first block is `-∇f(yₙ)` itself: its preimages under `τ n` tend to that of `-∇f(y₀)` under
`τ₀`, since the gradient is continuous in the chart `e₀`
(`Filter.Tendsto.tendsto_symm_apply_of_continuousAt_mvfderiv_chart`), so they split along the
complement `K' ⊕ range jC` as the theorem asks
(`Submodule.exists_tendsto_and_sub_mem_of_isCompl`), and the flow carries `-∇f(yₙ)` to
`-∇f(zₙ)`, tangent to `W^s(q)` (`mfderiv_negGradientFlow_apply_neg_mgradient`). The last vector
of the second block is the gluing vector. The limit bases are positive by
`exists_basis_coe_eq_snoc_and_orientation_eq_of_level` (`Orientation/Trajectory.lean`). At each
`yₙ`, `exists_unstableSetInterStableSetOrientation_eq_orientation_iff_neg_one_pow_level`
(`Orientation/Broken/LevelProjection.lean`) then projects the positive basis onto the level
slice, with the sign `(-1) ^ (m₁ + 1)`.

This is the counterpart, for any metric, of Tau Ceti's
`IsAdaptedPseudoGradient.eventually_basis_orientation_eq_trajectorySpaceOrientation_of_broken`
(namespace `TauCeti`, in `TauCeti/Geometry/Manifold/Morse/Boundary/Broken/Orientation.lean`), for
an adapted pseudo-gradient, where the orientation is read on the trajectory spaces through a
convergence of comparison maps; the proof here does not follow it. It does not use
`basis_orientation_eq_shortExactLeft_ker_of_broken` (`Orientation/Broken/Limit.lean`) either.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

/-- The step at one point of
`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`: a basis
`bn` of `W^u(p) ∩ W^s(q)` at `y`, positive for `unstableSetInterStableSetOrientation`, whose
vectors are, in `T_y W^u(p)`, the vectors `a i`, a vector `v` with `df_y v < 0`, the vectors
`c' j` and a vector `γ`, projects along `v` onto a basis of the level slice through `y` of
orientation `(-1) ^ (m₁ + 1)` times `unstableSetInterStableSetLevelOrientation`. -/
private theorem exists_basis_level_of_coe_eq_append_snoc (h : IsMorseSmaleGradient g f)
    {p q y : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    {m₁ m₂ : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + (m₂ + 1) + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (bn : Module.Basis (Fin (m₁ + 1 + (m₂ + 1))) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) y)))
    (hbno : bn.orientation = h.unstableSetInterStableSetOrientation hf hp hq op oq hk hy)
    {a : Fin m₁ → Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y)}
    {v γ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y)}
    {c' : Fin m₂ → Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y)}
    (hbn : ∀ i, (bn i).val = (Fin.append (Fin.snoc a v) (Fin.snoc c' γ) :
      Fin (m₁ + 1 + (m₂ + 1)) → _) i)
    (hv : mvfderiv 𝓘(ℝ, E) f y v.val < 0) :
    ∃ b : Module.Basis (Fin (m₁ + m₂ + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f y}) y)),
      (∀ i, (b i).val = ((Fin.cons γ (Fin.append a c') : Fin (m₁ + m₂ + 1) → _) i).val -
        (mvfderiv 𝓘(ℝ, E) f y ((Fin.cons γ (Fin.append a c') : Fin (m₁ + m₂ + 1) → _) i).val /
          mvfderiv 𝓘(ℝ, E) f y v.val) • v.val) ∧
      b.orientation = (-1 : ℝˣ) ^ (m₁ + 1) •
        h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := m₁ + m₂ + 1)
          (by omega) ⟨hy, rfl⟩ := by
  have hvn : (bn (Fin.castAdd (m₂ + 1) (Fin.last m₁))).val = v.val := by
    rw [hbn, Fin.append_left, Fin.snoc_last]
  obtain ⟨b, hb, hiff⟩ :=
    h.exists_unstableSetInterStableSetOrientation_eq_orientation_iff_neg_one_pow_level hp hq op oq
      hk (⟨hy, rfl⟩ : y ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {f y}) bn
      (a := fun i ↦ bn (Fin.castAdd (m₂ + 1) (Fin.castSucc i)))
      (v := bn (Fin.castAdd (m₂ + 1) (Fin.last m₁)))
      (c' := fun j ↦ bn (Fin.natAdd (m₁ + 1) (Fin.castSucc j)))
      (γ := bn (Fin.natAdd (m₁ + 1) (Fin.last m₂)))
      (by
        funext i
        induction i using Fin.addCases with
        | left i =>
          induction i using Fin.lastCases <;>
            simp only [Fin.append_left, Fin.snoc_last, Fin.snoc_castSucc]
        | right i =>
          induction i using Fin.lastCases <;>
            simp only [Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc])
      (by rwa [hvn])
  -- The vectors of `b` before projection, read in `T_y W^u(p)`.
  have hval (i : Fin (m₁ + m₂ + 1)) : ((Fin.cons (bn (Fin.natAdd (m₁ + 1) (Fin.last m₂)))
      (Fin.append (fun i ↦ bn (Fin.castAdd (m₂ + 1) (Fin.castSucc i)))
        (fun j ↦ bn (Fin.natAdd (m₁ + 1) (Fin.castSucc j)))) : Fin (m₁ + m₂ + 1) → _) i).val =
      ((Fin.cons γ (Fin.append a c') : Fin (m₁ + m₂ + 1) → _) i).val := by
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_zero, hbn, Fin.append_right, Fin.snoc_last]
    | succ i =>
      rw [Fin.cons_succ, Fin.cons_succ]
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left, hbn, Fin.append_left, Fin.snoc_castSucc]
      | right i =>
        rw [Fin.append_right, Fin.append_right, hbn, Fin.append_right, Fin.snoc_castSucc]
  refine ⟨b, fun i ↦ ?_, hiff.1 hbno.symm⟩
  have h1 := congrArg Subtype.val (hb i)
  rwa [Submodule.coe_inclusion, Submodule.coe_sub, Submodule.coe_smul, hval i, hvn] at h1

variable (h : IsMorseSmaleGradient g f) {p r q : M} (B : NegGradientBoxChart g hf r)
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
  (u : Module.Basis (Fin m₁) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
    ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      f ⁻¹' {f y₀}) y₀)))
  (hu : u.orientation =
    h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ ⟨hy₀, rfl⟩)
  {κ : ℕ → Fin m₁ → unstableTangent g hf p}
  (hκK : ∀ n i, κ n i ∈ LinearMap.ker
    (((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
      τ₀.toLinearMap))
  (hκ : Tendsto κ atTop (𝓝 fun i ↦ τ₀.symm (Submodule.inclusion
    (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf) (u i))))
  {γ : ℕ → Fin m₁ → C}
  (hγS : ∀ᶠ n in atTop, ∀ i,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
      (τ n (κ n i - jC (γ n i)) : E) ∈
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
      (negGradientFlow g hf (T n) (y n))))
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
  (hz₀e : z₀ ∈ e.source)
  (v : Module.Basis (Fin m₂) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
    ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {f z₀}) z₀)))
  (hv : v.orientation =
    h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ ⟨hz₀, rfl⟩)
  {γ' : ℕ → Fin m₂ → C}
  (hγ'S : ∀ᶠ n in atTop, ∀ j,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
      (τ n (jC (γ' n j)) : E) ∈
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
      (negGradientFlow g hf (T n) (y n))))
  (hγ' : Tendsto (fun n j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
        (τ n (jC (γ' n j)) : E))) atTop
    (𝓝 fun j ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ (v j : E)))
  {w : TangentSpace 𝓘(ℝ, E) z₀}
  (hw : w ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
    ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) z₀))
  (hwf : mvfderiv 𝓘(ℝ, E) f z₀ w < 0) {γg : ℕ → C}
  (hγgS : ∀ᶠ n in atTop,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (τ n (jC (γg n)) : E) ∈
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
      (negGradientFlow g hf (T n) (y n))))
  (hγg : Tendsto (fun n ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (τ n (jC (γg n)) : E)))
    atTop (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ w)))

include h B hp hr hq hk₁ hk₂ hρ hB hy₀ hz₀ hyn hy hT hyz hτ₀ hτ he₀ hy₀e hF hFτ₀ hFτ hjC hC hu hκK
  hκ hγS he hz₀e hv hγ'S hγ' hw hwf hγgS hγg

/-- The two-block theorem with one more vector at the end of each block: `κm n - jC (γm n)`, with
`κm n ∈ K'` tending to `τ₀⁻¹ x₀` for a tangent vector `x₀` of `W^u(p) ∩ W^s(r)` at `y₀` along
which `f` decreases, at the end of the first block, and the gluing vector at the end of the
second. -/
private theorem eventually_basis_coe_eq_append_snoc_of_broken
    {x₀ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r) y₀)}
    (hx₀ : mvfderiv 𝓘(ℝ, E) f y₀ x₀.val < 0) {κm : ℕ → unstableTangent g hf p} {γm : ℕ → C}
    (hκmK : ∀ n, κm n ∈ LinearMap.ker
      (((Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap))
    (hκmt : Tendsto κm atTop (𝓝 (τ₀.symm (Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) x₀))))
    (hγmS : ∀ᶠ n in atTop, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
      (τ n (κm n - jC (γm n)) : E) ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).stableSet q) (negGradientFlow g hf (T n) (y n)))) :
    ∀ᶠ n in atTop, ∃ bn : Module.Basis (Fin (m₁ + 1 + (m₂ + 1))) ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) (y n))),
      (∀ i, (bn i).val = (Fin.append (Fin.snoc (fun i ↦ τ n (κ n i - jC (γ n i)))
          (τ n (κm n - jC (γm n)))) (Fin.snoc (fun j ↦ τ n (jC (γ' n j))) (τ n (jC (γg n)))) :
            Fin (m₁ + 1 + (m₂ + 1)) → Submodule.span ℝ
              (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))) i) ∧
      bn.orientation = h.unstableSetInterStableSetOrientation hf hp hq op oq
        (k := m₁ + 1 + (m₂ + 1)) (by omega) (hyn n) := by
  -- The limit bases: `u` followed by `x₀`, and `v` followed by `w`.
  obtain ⟨b, hb, hbo⟩ := h.exists_basis_coe_eq_snoc_and_orientation_eq_of_level hf hp hr op or hk₁
    ⟨hy₀, rfl⟩ u hu x₀ hx₀
  obtain ⟨b', hb', hb'o⟩ := h.exists_basis_coe_eq_snoc_and_orientation_eq_of_level hf hr hq or oq
    hk₂ ⟨hz₀, rfl⟩ v hv ⟨w, hw⟩ hwf
  have hT2 := h.eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken B hp
    hr hq op or oq hk₁ hk₂ hρ hB hy₀ hz₀ hyn hy hT hyz τ₀ hτ₀ τ hτ he₀ hy₀e hF hFτ₀ hFτ jC hjC hC b
    hbo (κ := fun n ↦ Fin.snoc (κ n) (κm n))
    (fun n i ↦ by
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hκmK n
      | cast i => rw [Fin.snoc_castSucc]; exact hκK n i)
    (tendsto_pi_nhds.2 fun i ↦ by
      induction i using Fin.lastCases with
      | last => simp only [hb, Fin.snoc_last]; exact hκmt
      | cast i => simp only [hb, Fin.snoc_castSucc]; exact tendsto_pi_nhds.1 hκ i)
    (γ := fun n ↦ Fin.snoc (γ n) (γm n))
    ((hγS.and hγmS).mono fun n hn i ↦ by
      induction i using Fin.lastCases with
      | last => simpa using hn.2
      | cast i => simpa using hn.1 i)
    he hz₀e b' hb'o (γ' := fun n ↦ Fin.snoc (γ' n) (γg n))
    ((hγ'S.and hγgS).mono fun n hn j ↦ by
      induction j using Fin.lastCases with
      | last => simpa using hn.2
      | cast j => simpa using hn.1 j)
    (tendsto_pi_nhds.2 fun j ↦ by
      induction j using Fin.lastCases with
      | last => simp only [hb', Fin.snoc_last]; exact hγg
      | cast j => simpa [hb'] using tendsto_pi_nhds.1 hγ' j)
  filter_upwards [hT2] with n ⟨bn, hbn, hbno⟩
  refine ⟨bn, fun i ↦ ?_, hbno⟩
  rw [hbn]
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases <;>
      simp only [Fin.append_left, Fin.snoc_last, Fin.snoc_castSucc]
  | right j =>
    induction j using Fin.lastCases <;>
      simp only [Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc]

/-- **Near a once-broken trajectory, the projected level bases have the sign `(-1) ^ (m₁ + 1)`.**
In the setting of
`eventually_basis_orientation_eq_unstableSetInterStableSetOrientation_of_broken`, let

* `κ n i ∈ K'` tend to `τ₀⁻¹ (u i)`, for a basis `u` of the tangent space of the level slice of
  `W^u(p) ∩ W^s(r)` at `y₀` positive for `unstableSetInterStableSetLevelOrientation`, and
  `γ n i ∈ C`, with `Dₙ (τ n (κ n i - jC (γ n i)))` eventually tangent to `W^s(q)`, `i < m₁`;
* `γ' n j ∈ C` with `Dₙ (τ n (jC (γ' n j)))` eventually tangent to `W^s(q)` and tending, read in
  the chart `e` at `z₀`, to a basis `v` of the tangent space of the level slice of
  `W^u(r) ∩ W^s(q)` at `z₀` positive for `unstableSetInterStableSetLevelOrientation`, `j < m₂`;
* a gluing vector `γg n ∈ C` with `Dₙ (τ n (jC (γg n)))` eventually tangent to `W^s(q)` and
  tending, read in `e`, to a tangent vector `w` of `W^u(r) ∩ W^s(q)` at `z₀` with `df_{z₀} w < 0`.

Write `πₙ x = x - (df_{yₙ} x / df_{yₙ} (-∇f(yₙ))) • (-∇f(yₙ))` for the projection onto the kernel
of `df_{yₙ}` along `-∇f(yₙ)`. Then eventually `πₙ (τ n (jC (γg n)))`, the
`πₙ (τ n (κ n i - jC (γ n i)))` and the `πₙ (τ n (jC (γ' n j)))`, in this order, form a basis of
the tangent space at `yₙ` of the level slice of `W^u(p) ∩ W^s(q)` through `yₙ`, whose orientation
is `(-1) ^ (m₁ + 1)` times `unstableSetInterStableSetLevelOrientation`. -/
theorem eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ n in atTop, ∃ bn : Module.Basis (Fin (m₁ + m₂ + 1)) ℝ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {f (y n)}) (y n))),
      (∀ i, (bn i).val =
        ((Fin.cons (τ n (jC (γg n))) (Fin.append (fun i ↦ τ n (κ n i - jC (γ n i)))
          (fun j ↦ τ n (jC (γ' n j)))) : Fin (m₁ + m₂ + 1) → Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))) i).val -
        (mvfderiv 𝓘(ℝ, E) f (y n) ((Fin.cons (τ n (jC (γg n)))
          (Fin.append (fun i ↦ τ n (κ n i - jC (γ n i))) (fun j ↦ τ n (jC (γ' n j)))) :
            Fin (m₁ + m₂ + 1) → Submodule.span ℝ
              (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))) i).val /
          mvfderiv 𝓘(ℝ, E) f (y n) (-mgradient 𝓘(ℝ, E) f (y n))) •
          -- `show` gives the vector the type `E` of the other term of the difference.
          (show E from -mgradient 𝓘(ℝ, E) f (y n))) ∧
      bn.orientation = (-1 : ℝˣ) ^ (m₁ + 1) •
        h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := m₁ + m₂ + 1)
          (by omega) ⟨hyn n, rfl⟩ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set K' := LinearMap.ker
    (((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
      τ₀.toLinearMap) with hK'
  -- The flow direction, as a tangent vector of `W^u(p)` at `yₙ` and at `y₀`.
  have hgn (n : ℕ) : -mgradient 𝓘(ℝ, E) f (y n) ∈
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)) :=
    span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf
      (neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf (hyn n))
  set w₀ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r) y₀) :=
    ⟨_, neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hy₀⟩
  have hg₀ := span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf w₀.property
  have hw₀ : Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) w₀ = ⟨_, hg₀⟩ :=
    Subtype.ext (Submodule.coe_inclusion _ _)
  set N : ℕ → unstableTangent g hf p := fun n ↦ (τ n).symm ⟨_, hgn n⟩ with hN
  -- `N₀` lies in `K'`, since `-∇f(y₀)` is tangent to `W^s(r)`.
  have hN₀K : τ₀.symm ⟨_, hg₀⟩ ∈ K' := by
    rw [hK', LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.span_mono (mtangentConeAt_mono inter_subset_right y₀) w₀.property
  -- `Nₙ` tends to `N₀`, and splits along `K' ⊕ range jC`.
  have hNt : Tendsto N atTop (𝓝 (τ₀.symm ⟨_, hg₀⟩)) :=
    hy.tendsto_symm_apply_of_continuousAt_mvfderiv_chart he₀ hy₀e τ₀ τ hF hFτ₀ hFτ
      ((contMDiffAt_of_mem_maximalAtlas he₀ hy₀e).continuousAt_mvfderiv_apply (g := id)
        (V := fun x ↦ -mgradient 𝓘(ℝ, E) f x)
        (((contMDiff_neg_mgradient_one hf) y₀).of_le zero_le_one) le_rfl) hg₀ hgn
  obtain ⟨κm, hκmK, hκmt, hsub⟩ := Submodule.exists_tendsto_and_sub_mem_of_isCompl hC hN₀K hNt
  choose γm hγm using fun n ↦ LinearMap.mem_range.1 (neg_mem (hsub n))
  have hvn (n : ℕ) : τ n (κm n - jC (γm n)) = ⟨_, hgn n⟩ := by
    rw [hγm, neg_sub, sub_sub_cancel, hN, LinearEquiv.apply_symm_apply]
  -- The flow carries `-∇f(yₙ)` to `-∇f(zₙ)`, which is tangent to `W^s(q)`.
  have hγmS (n : ℕ) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n)
      (τ n (κm n - jC (γm n)) : E) ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).stableSet q) (negGradientFlow g hf (T n) (y n))) := by
    rw [hvn]
    exact (mfderiv_negGradientFlow_apply_neg_mgradient g hf (T n) (y n)).symm ▸
      Submodule.subset_span (Flow.mem_mtangentConeAt_of_isInvariant
        (isMIntegralCurve_negGradientFlow g hf) (Flow.isInvariant_stableSet _ q)
        (Flow.isInvariant_stableSet _ q (T n) (hyn n).2))
  filter_upwards [eventually_basis_coe_eq_append_snoc_of_broken h B hp hr hq op or oq hk₁ hk₂ hρ hB
    hy₀ hz₀ hyn hy hT hyz τ₀ hτ₀ τ hτ he₀ hy₀e hF hFτ₀ hFτ jC hjC hC u hu hκK hκ hγS he hz₀e v hv
    hγ'S hγ' hw hwf hγgS hγg
    (mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hy₀)
    hκmK (by rwa [hw₀]) (Eventually.of_forall hγmS)] with n ⟨bn, hbn, hbno⟩
  -- Project the basis of `W^u(p) ∩ W^s(q)` at `yₙ` onto the level slice.
  simp only [hvn] at hbn
  exact exists_basis_level_of_coe_eq_append_snoc h hp hq op oq (by omega) (hyn n) bn hbno hbn
    (mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
      (ne_of_manifoldMorseIndex_eq_add_one_add (E := E) (f := f) (p := p) (q := q)
        (k := m₁ + m₂ + 1) (by omega)) (hyn n))

end IsMorseSmaleGradient

end SymplecticGeometry

end
