/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.End
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Setup
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Direction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.TwoBlocks
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Vectors
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.UnstableTrivialization
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# The sign of the derivative of the time to the level near a once-broken trajectory

Let the negative gradient of `f` for `g` be Morse–Smale, and `p`, `r`, `q` nondegenerate critical
points with `ind p = ind r + 1` and `ind r = ind q + 1`, oriented by `op`, `or`, `oq`. Near a
trajectory from `p` to `q` broken once at `r`, the level slices of `W^u(p) ∩ W^s(r)` and of
`W^u(r) ∩ W^s(q)` are points, and the level slices of `W^u(p) ∩ W^s(q)` are lines. The
orientations `unstableSetInterStableSetLevelOrientation` of the two pieces are `εᵤ` and `εᵥ`
times the positive orientation of a zero space, for signs `εᵤ`, `εᵥ`. This file shows that, along
unbroken trajectories `yₙ` tending to the broken one, the derivative of the time to the level
`f z₀` (`Flow.levelCrossingTime`) along a positive vector of the level slice of
`W^u(p) ∩ W^s(q)` at `yₙ` has the sign `εᵤ εᵥ`.

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken`: eventually, for every basis
  `(x)` of the tangent space of the level slice of `W^u(p) ∩ W^s(q)` at `yₙ` positive for
  `unstableSetInterStableSetLevelOrientation`, `εᵤ εᵥ dt_{yₙ} x > 0`.
* `eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken_of_contMDiff`: the same for a
  `C³` function, with only the trajectories, the orientations and the signs as hypotheses.
* `eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace`: the
  same for unbroken records `w n` tending to a once-broken trajectory `w₀` in the space of broken
  trajectories, with `ind p = ind q + 2`, at the points of `w n` on a level `a` above the break and
  for the time to a level `b` below it; the data of the second theorem come from
  `tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime`
  (`Orientation/Broken/End.lean`).

The proof combines two results on the projected gluing vector `πₙ γₙ` with `m₁ = m₂ = 0`:
its orientation is `-1` times `unstableSetInterStableSetLevelOrientation`
(`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`, in
`Orientation/Broken/Level.lean`), and the derivative of the time to the level along it is
negative (`eventually_mvfderiv_levelCrossingTime_lt_zero_of_broken`, in
`Orientation/Broken/Direction.lean`). The first asks for positive bases of the two pieces, which
are empty bases: it is applied to the orientations `εᵤ • or` and `(εᵤ εᵥ) • oq`, for which the
orientations of the pieces are positive
(`unstableSetInterStableSetLevelOrientation_units_smul_left` and `_units_smul_right`). In the
line, the vector of a basis `b` is `bn.det b` times that of a basis `bn`
(`Module.Basis.det_unique_smul`), so their orientations compare the signs along them.

The second theorem builds the data of the first: the box chart at `r`
(`exists_negGradientBoxChart_readsInvariantSets`), the oriented trivialization of the tangent
spaces of `W^u(p)` near `y₀` (`exists_trivialization_span_mtangentConeAt_unstableSet`), a
complement `C` of the vectors at `y₀` that are mapped into the tangent space of `W^s(r)`, and the
gluing vectors for the one vector `-∇f(z₀)`
(`IsMorseSmaleGradient.exists_tendsto_mfderiv_negGradientFlow_of_broken`).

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

/-- **Near a once-broken trajectory, the time to the level changes with the sign `εᵤ εᵥ`.** Take
the setting of
`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken` with
`m₁ = m₂ = 0`, that is `ind p = ind r + 1` and `ind r = ind q + 1`: the box chart `B` at `r`,
`yₙ ∈ W^u(p) ∩ W^s(q)` tending to `y₀ ∈ W^u(p) ∩ W^s(r)` and `zₙ = φ_{Tₙ} yₙ` tending to
`z₀ ∈ W^u(r) ∩ W^s(q)` with `Tₙ → ∞`, the identifications `τ₀`, `τ n` read in the chart `e₀` at
`y₀` through `F`, the complement `jC`, and gluing vectors `γg n ∈ C` with
`Dφ_{Tₙ} (τ n (jC (γg n)))` eventually tangent to `W^s(q)` and tending, read in the chart `e` at
`z₀`, to a tangent vector `w` of `W^u(r) ∩ W^s(q)` with `df_{z₀} w < 0`. Assume that every `zₙ`
lies on the level `f z₀`.

The level slices of `W^u(p) ∩ W^s(r)` at `y₀` and of `W^u(r) ∩ W^s(q)` at `z₀` are zero spaces;
let `εᵤ`, `εᵥ` be units with `unstableSetInterStableSetLevelOrientation` of `p`, `r` at `y₀` equal
to `εᵤ • positiveOrientation`, and that of `r`, `q` at `z₀` equal to `εᵥ • positiveOrientation`.
Then eventually, for every basis `b` of the line tangent to the level slice of `W^u(p) ∩ W^s(q)`
at `yₙ` whose orientation is `unstableSetInterStableSetLevelOrientation` of `p`, `q`, the
derivative of `Flow.levelCrossingTime φ f (f z₀)` at `yₙ` along `b 0` is nonzero, with the sign
of `εᵤ εᵥ`. -/
theorem eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken
    (h : IsMorseSmaleGradient g f) {p r q : M} (B : NegGradientBoxChart g hf r)
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    {y : ℕ → M} {T : ℕ → ℝ}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    (hTf : ∀ n, f (negGradientFlow g hf (T n) (y n)) = f z₀)
    (τ₀ : unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀))
    (hτ₀ : Orientation.map _ τ₀ op = unstableSetOrientation g hf hp op hy₀.1)
    (τ : ∀ n, unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)))
    (hτ : ∀ᶠ n in atTop,
      Orientation.map _ (τ n) op = unstableSetOrientation g hf hp op (hyn n).1)
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {F : M → (unstableTangent g hf p →L[ℝ] E)} (hF : ContinuousAt F y₀)
    (hFτ₀ : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ (τ₀ v : E) = F y₀ v)
    (hFτ : ∀ᶠ n in atTop, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) (τ n v : E) = F (y n) v)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (jC : C →ₗ[ℝ] unstableTangent g hf p)
    (hjC : Function.Injective jC)
    (hC : IsCompl (LinearMap.ker
      (((Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap)) (LinearMap.range jC))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {w : TangentSpace 𝓘(ℝ, E) z₀}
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
    {εu εv : ℝˣ}
    (hεu : h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ ⟨hy₀, rfl⟩ =
      εu • positiveOrientation)
    (hεv : h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ ⟨hz₀, rfl⟩ =
      εv • positiveOrientation) :
    ∀ᶠ n in atTop, ∀ b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f (y n)}) (y n))),
      b.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
        (by omega) ⟨hyn n, rfl⟩ →
      0 < ((εu * εv : ℝˣ) : ℝ) *
        mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
          (b 0).val := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The orientations `εᵤ • or` and `(εᵤ εᵥ) • oq` make both pieces positive.
  set or' := εu • or with hor'
  set oq' := (εu * εv) • oq with hoq'
  have hu : h.unstableSetInterStableSetLevelOrientation hf hp hr op or' hk₁ ⟨hy₀, rfl⟩ =
      positiveOrientation := by
    rw [hor', unstableSetInterStableSetLevelOrientation_units_smul_right (hz := ⟨hy₀, rfl⟩), hεu,
      smul_smul, Module.Ray.units_smul_of_pos _ (by simp)]
  have hv : h.unstableSetInterStableSetLevelOrientation hf hr hq or' oq' hk₂ ⟨hz₀, rfl⟩ =
      positiveOrientation := by
    rw [hor', hoq',
      unstableSetInterStableSetLevelOrientation_units_smul_right (hz := ⟨hz₀, rfl⟩),
      unstableSetInterStableSetLevelOrientation_units_smul_left (hz := ⟨hz₀, rfl⟩), hεv,
      smul_smul, smul_smul, Module.Ray.units_smul_of_pos _ (by
        have := mul_self_pos.2 εu.ne_zero
        have := mul_self_pos.2 εv.ne_zero
        push_cast
        nlinarith)]
  have hpq (n : ℕ) :
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1) (by omega)
        ⟨hyn n, rfl⟩ = (εu * εv) • h.unstableSetInterStableSetLevelOrientation hf hp hq op oq'
          (k := 1) (by omega) ⟨hyn n, rfl⟩ := by
    rw [hoq', unstableSetInterStableSetLevelOrientation_units_smul_right (hz := ⟨hyn n, rfl⟩),
      smul_smul, Module.Ray.units_smul_of_pos _ (by simp)]
  -- The empty positive bases of the two pieces.
  have hu₀ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hr hk₁
    (⟨hy₀, rfl⟩ : y₀ ∈ _ ∩ _ ∩ f ⁻¹' {f y₀})
  have hv₀ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hr hq hk₂
    (⟨hz₀, rfl⟩ : z₀ ∈ _ ∩ _ ∩ f ⁻¹' {f z₀})
  set u := Module.finBasisOfFinrankEq ℝ _ hu₀
  set v := Module.finBasisOfFinrankEq ℝ _ hv₀
  have hL := h.eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken
    B hp hr hq op or' oq' hk₁ hk₂ hρ hB hy₀ hz₀ hyn hy hT hyz τ₀ hτ₀ τ hτ he₀ hy₀e hF hFτ₀ hFτ jC
    hjC hC u (by rw [hu, u.orientation_isEmpty]) (κ := fun _ ↦ Fin.elim0)
    (fun _ i ↦ i.elim0) (tendsto_pi_nhds.2 fun i ↦ i.elim0) (γ := fun _ ↦ Fin.elim0)
    (Eventually.of_forall fun _ i ↦ i.elim0) he hz₀e v (by rw [hv, v.orientation_isEmpty])
    (γ' := fun _ ↦ Fin.elim0) (Eventually.of_forall fun _ j ↦ j.elim0)
    (tendsto_pi_nhds.2 fun j ↦ j.elim0) hw hwf hγgS hγg
  have hD := h.eventually_mvfderiv_levelCrossingTime_lt_zero_of_broken B hp hr hk₁ hk₂ hρ hB hy₀
    hz₀ hyn hy hT hyz hTf τ₀ τ he₀ hy₀e hF hFτ₀ hFτ jC hjC hC he hz₀e hwf hγg
  filter_upwards [hL, hD] with n ⟨bn, hbn, hbno⟩ hdn b hb
  -- `bn` is the projected gluing vector, of orientation `-1` times that of `p`, `q'`.
  have hbn0 := hbn 0
  rw [Fin.cons_zero] at hbn0
  rw [← hbn0] at hdn
  -- In the line, `b 0` is `bn.det b` times `bn 0`.
  have hb0 : b 0 = bn.det b • bn 0 := (Module.Basis.det_unique_smul (ι := Fin 1) bn b).symm
  have hdt : mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
      (b 0).val = bn.det b *
        mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
          (bn 0).val := by
    rw [hb0, Submodule.coe_smul]
    exact ContinuousLinearMap.map_smul _ _ _
  rw [hpq n] at hb
  rw [hdt]
  rw [pow_one, Module.Ray.units_smul_of_neg _ (by simp)] at hbno
  rcases lt_or_gt_of_ne (εu * εv).ne_zero with hs | hs
  · -- `b` and `bn` have the same orientation.
    rw [Module.Ray.units_smul_of_neg _ hs] at hb
    have := (bn.orientation_eq_iff_det_pos b).1 (hbno.trans hb.symm)
    exact mul_pos_of_neg_of_neg hs (mul_neg_of_pos_of_neg this hdn)
  · -- `b` and `bn` have opposite orientations.
    rw [Module.Ray.units_smul_of_pos _ hs] at hb
    have := (bn.orientation_eq_neg_iff_det_neg b).1 (by rw [hbno, hb])
    exact mul_pos hs (mul_pos_of_neg_of_neg this hdn)

/-- **Near a once-broken trajectory, the time to the level changes with the sign `εᵤ εᵥ`, from
the trajectories alone.** Let the negative gradient of a `C³` function `f` for `g` be
Morse–Smale, and `p`, `r`, `q` nondegenerate critical points with `ind p = ind r + 1` and
`ind r = ind q + 1`, oriented by `op`, `or`, `oq`. Let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to
`y₀ ∈ W^u(p) ∩ W^s(r)`, and let `zₙ = φ_{Tₙ} yₙ`, with `Tₙ → ∞`, lie on the level `f z₀` and tend
to `z₀ ∈ W^u(r) ∩ W^s(q)`. Let `εᵤ`, `εᵥ` be units with
`unstableSetInterStableSetLevelOrientation` of `p`, `r` at `y₀` equal to
`εᵤ • positiveOrientation`, and that of `r`, `q` at `z₀` equal to `εᵥ • positiveOrientation`.
Then eventually, for every basis `b` of the line tangent to the level slice of
`W^u(p) ∩ W^s(q)` at `yₙ` whose orientation is `unstableSetInterStableSetLevelOrientation` of `p`,
`q`, the derivative of `Flow.levelCrossingTime φ f (f z₀)` at `yₙ` along `b 0` is nonzero, with
the sign of `εᵤ εᵥ`.

This is `eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken` with its auxiliary data
built: a box chart at `r`, oriented trivializations of the tangent spaces of `W^u(p)` near `y₀`,
a complement of the vectors at `y₀` mapped into the tangent space of `W^s(r)`, and gluing vectors
that tend to `-∇f(z₀)`. -/
theorem eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken_of_contMDiff
    (h : IsMorseSmaleGradient g f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p r q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    {y : ℕ → M} {T : ℕ → ℝ}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    (hTf : ∀ n, f (negGradientFlow g hf (T n) (y n)) = f z₀) {εu εv : ℝˣ}
    (hεu : h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ ⟨hy₀, rfl⟩ =
      εu • positiveOrientation)
    (hεv : h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ ⟨hz₀, rfl⟩ =
      εv • positiveOrientation) :
    ∀ᶠ n in atTop, ∀ b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f (y n)}) (y n))),
      b.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
        (by omega) ⟨hyn n, rfl⟩ →
      0 < ((εu * εv : ℝˣ) : ℝ) *
        mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
          (b 0).val := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The box chart at `r`.
  obtain ⟨B, ρ, hρ, hB⟩ := exists_negGradientBoxChart_readsInvariantSets g hf hf₃ hr
  -- The oriented trivialization of the tangent spaces of `W^u(p)` near `y₀`, extended to the
  -- finitely many `yₙ` outside its domain by any isomorphism.
  obtain ⟨U, hU, τ', hτ'o, hτ'F⟩ :=
    exists_trivialization_span_mtangentConeAt_unstableSet hp op hy₀.1
  have hy₀U : y₀ ∈ U ∩ (negGradientFlow g hf).unstableSet p := ⟨mem_of_mem_nhds hU, hy₀.1⟩
  have hex (n : ℕ) : Nonempty (unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))) := by
    obtain ⟨U', hU', τ'', -⟩ :=
      exists_trivialization_span_mtangentConeAt_unstableSet hp op (hyn n).1
    exact ⟨τ'' (y n) ⟨mem_of_mem_nhds hU', (hyn n).1⟩⟩
  classical
  let τ (n : ℕ) : unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)) :=
    if hn : y n ∈ U then τ' (y n) ⟨hn, (hyn n).1⟩ else (hex n).some
  have hτU : ∀ᶠ n in atTop, ∃ hn : y n ∈ U, τ n = τ' (y n) ⟨hn, (hyn n).1⟩ := by
    filter_upwards [hy.eventually hU] with n hn
    exact ⟨hn, dite_eq_left hn⟩
  have hτ : ∀ᶠ n in atTop,
      Orientation.map _ (τ n) op = unstableSetOrientation g hf hp op (hyn n).1 := by
    filter_upwards [hτU] with n ⟨hn, hτn⟩
    rw [hτn]
    exact hτ'o _ _
  -- Its reading in a chart at `y₀`.
  obtain ⟨F, hF, hFτ'⟩ := hτ'F (chartAt E y₀) (IsManifold.chart_mem_maximalAtlas y₀)
    (mem_chart_source E y₀)
  have hFτ : ∀ᶠ n in atTop, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y₀) (y n) (τ n v : E) =
      F (y n) v := by
    filter_upwards [hτU, hy.eventually ((chartAt E y₀).open_source.mem_nhds
      (mem_chart_source E y₀))] with n ⟨hn, hτn⟩ hne
    rw [hτn]
    exact hFτ' _ _ hne
  -- A complement of the vectors at `y₀` mapped into the tangent space of `W^s(r)`.
  set τ₀ := τ' y₀ hy₀U
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.ker
      (((Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap))
  -- Coordinates on the complement give it a norm.
  let jC : (Fin (Module.finrank ℝ C') → ℝ) →ₗ[ℝ] unstableTangent g hf p :=
    C'.subtype ∘ₗ (Module.finBasis ℝ C').equivFun.symm.toLinearMap
  have hjC : Function.Injective jC :=
    C'.subtype_injective.comp (Module.finBasis ℝ C').equivFun.symm.injective
  have hCr : IsCompl (LinearMap.ker
      (((Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap)) (LinearMap.range jC) := by
    rwa [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  -- The gluing vectors, tending to `-∇f(z₀)` in a chart at `z₀`.
  have hrq : r ≠ q := ne_of_manifoldMorseIndex_eq_add_one_add hk₂
  have hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r := by omega
  have hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E := by
    have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := p)
    omega
  have hι₀ := h.bijective_mkQ_comp_subtype_unstableSet_comp_of_isCompl
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints) hy₀ τ₀ jC
    hjC hCr
  rw [← LinearMap.coe_toContinuousLinearMap ((Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype ∘ₗ
      τ₀.toLinearMap ∘ₗ jC)] at hι₀
  obtain ⟨c, hcS, hc⟩ := h.exists_tendsto_mfderiv_negGradientFlow_of_broken B hr hind hind' hρ hB
    hq hy₀.2 hz₀ (fun n ↦ (hyn n).2) hy hT hyz _ hι₀ (IsManifold.chart_mem_maximalAtlas y₀)
    (mem_chart_source E y₀) (tendsto_mfderiv_chart_comp_unstableSet_comp hy hF
      (fun v ↦ hFτ' y₀ hy₀U (mem_chart_source E y₀) v) hFτ jC)
    (IsManifold.chart_mem_maximalAtlas z₀) (mem_chart_source E z₀) (κ := Unit)
    (fun _ ↦ ⟨_, neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz₀⟩)
  exact h.eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken B hp hr hq op or oq hk₁
    hk₂ hρ hB hy₀ hz₀ hyn hy hT hyz hTf τ₀ (hτ'o y₀ hy₀U) τ hτ
    (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source E y₀) hF
    (fun v ↦ hFτ' y₀ hy₀U (mem_chart_source E y₀) v) hFτ jC hjC hCr
    (IsManifold.chart_mem_maximalAtlas z₀) (mem_chart_source E z₀)
    (neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz₀)
    (mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hrq hz₀) (γg := fun n ↦ c n ())
    (hcS.mono fun n hn ↦ hn ()) (tendsto_pi_nhds.1 hc ()) hεu hεv

/-- **Near a once-broken trajectory in the space of broken trajectories, the transit time changes
with the sign `εᵤ εᵥ`.** Let the negative gradient of a `C³` function `f` for `g` be Morse–Smale,
with isolated critical points, and `p`, `r`, `q` nondegenerate critical points with
`ind p = ind q + 2`, oriented by `op`, `or`, `oq`. Let `w₀` be in the space of broken
trajectories from `p` to `q` on levels `c` dense between `f q` and `f p`, broken once, at `r`, as
in `tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime`, and let `b < f r < a`
be levels strictly between `f q` and `f p`. Write `yₙ`, `y₀`, `z₀` for the points of `w n` and
`w₀` on the levels `a` and `b`; then `y₀ ∈ W^u(p) ∩ W^s(r)` and `z₀ ∈ W^u(r) ∩ W^s(q)`, so that
`ind r = ind q + 1`. Let `εᵤ`, `εᵥ` be units with `unstableSetInterStableSetLevelOrientation` of
`p`, `r` at `y₀` equal to `εᵤ • positiveOrientation`, and that of `r`, `q` at `z₀` equal to
`εᵥ • positiveOrientation`; the hypotheses `hεu`, `hεv` quantify over the proofs of the index
relations and of the memberships, which hold and are unique.

If records `w n` of unbroken trajectories from `p` to `q` tend to `w₀`, then eventually
`yₙ ∈ W^u(p) ∩ W^s(q)`, and for every basis `b'` of the line tangent to the level slice of
`W^u(p) ∩ W^s(q)` at `yₙ` whose orientation is `unstableSetInterStableSetLevelOrientation` of
`p`, `q`, the derivative of `Flow.levelCrossingTime φ f b` at `yₙ` along `b' 0` is nonzero, with
the sign of `εᵤ εᵥ`. At the level points of unbroken records, `Flow.levelCrossingTime φ f b` is
the transit time `Flow.brokenTrajectoryTransitTime` from `a` to `b`
(`levelCrossingTime_negGradientFlow_eq`).

The statement is along sequences rather than on a neighbourhood of `w₀` within the unbroken
records: the result it rests on,
`eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken_of_contMDiff`, takes sequences, and
the space of broken trajectories carries the product topology over the index type `ι` of the
levels, which need not be first countable when `ι` is uncountable, so that a conclusion for every
sequence need not give one on a neighbourhood. -/
theorem eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace
    (h : IsMorseSmaleGradient g f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {ι : Type*}
    {c : ι → ℝ} {p r q : M} {a b : ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {w₀ : c ⁻¹' Ioo (f q) (f p) → M}
    (hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 s, y ∈ criticalPoints 𝓘(ℝ, E) f → y = s)
    (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r))
    {w : ℕ → c ⁻¹' Ioo (f q) (f p) → M} (hw : Tendsto w atTop (𝓝 w₀))
    (hwR : ∀ᶠ n in atTop, w n ∈ (negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)) {εu εv : ℝˣ}
    (hεu : ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
      (hy₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a)}),
      h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ hy₀ =
        εu • positiveOrientation)
    (hεv : ∀ (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
      (hz₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b)}),
      h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ hz₀ =
        εv • positiveOrientation) :
    ∀ᶠ n in atTop, ∃ hyn : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a ∈
          (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q,
      ∀ b' : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)})
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a))),
      b'.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
        (by omega) ⟨hyn, rfl⟩ →
      0 < ((εu * εv : ℝˣ) : ℝ) *
        mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f b)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) (b' 0).val := by
  obtain ⟨hy₀, hz₀, -, hy, hz, hT, hev⟩ :=
    tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime g hf hisol hdense hw₀ hr₀
      hr.mem_criticalPoints honce ha hb hw hwR
  set L := (c ⁻¹' Ioo (f q) (f p)).domRestrict c
  -- The Morse index of `r` lies strictly between those of `q` and `p`.
  have hpr : p ≠ r := fun h ↦ (ha.1.trans ha.2).ne (by rw [h])
  have hrq : r ≠ q := fun h ↦ (hb.1.trans hb.2).ne (by rw [h])
  have hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r := by
    have := h.manifoldMorseIndex_lt hf hp hr hpr hy₀
    have := h.manifoldMorseIndex_lt hf hr hq hrq hz₀
    omega
  have hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q := by
    have := h.manifoldMorseIndex_lt hf hr hq hrq hz₀
    omega
  have hpq : p ≠ q := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have hb' : b ∈ Icc (f q) (f p) := ⟨hb.1.le, (hb.2.trans (ha.1.trans ha.2)).le⟩
  have hfz₀ : f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q L w₀ b) = b :=
    apply_brokenTrajectoryLevelPoint_negGradientFlow g hf hw₀ hb'
  -- From some index `N` on, the records are unbroken and the flow carries `yₙ` to `zₙ`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hwR.and hev)
  have hTf (k : ℕ) : f (negGradientFlow g hf
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q L (w (k + N)) a b).toReal
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q L (w (k + N)) a)) =
      f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q L w₀ b) := by
    rw [(hN (k + N) (by omega)).2.2.2, hfz₀]
    exact apply_brokenTrajectoryLevelPoint_negGradientFlow g hf
      (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hpq
        (hN (k + N) (by omega)).1) hb'
  have hshift := tendsto_add_atTop_nat N
  have hyz : Tendsto (fun k ↦ negGradientFlow g hf
      ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q L (w (k + N)) a b).toReal
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q L (w (k + N)) a)) atTop
      (𝓝 ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q L w₀ b)) :=
    (hz.comp hshift).congr fun k ↦ ((hN (k + N) (by omega)).2.2.2).symm
  have hS := h.eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_broken_of_contMDiff hf₃ hp
    hr hq op or oq hk₁ hk₂ hy₀ hz₀ (fun k ↦ (hN (k + N) (by omega)).2.1) (hy.comp hshift)
    (hT.comp hshift) hyz hTf (hεu hk₁ _) (hεv hk₂ _)
  rw [hfz₀] at hS
  obtain ⟨K, hK⟩ := eventually_atTop.1 hS
  filter_upwards [eventually_ge_atTop (K + N)] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  exact ⟨(hN (k + N) (by omega)).2.1, hK k (by omega)⟩

end IsMorseSmaleGradient

end SymplecticGeometry

end
