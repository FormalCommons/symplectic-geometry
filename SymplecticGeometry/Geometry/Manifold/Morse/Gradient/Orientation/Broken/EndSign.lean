/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.Direction
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.LinearAlgebra.Ray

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

* `eventually_pos_units_mul_mvfderiv_levelCrossingTime_of_broken`: eventually, for every basis
  `(x)` of the tangent space of the level slice of `W^u(p) ∩ W^s(q)` at `yₙ` positive for
  `unstableSetInterStableSetLevelOrientation`, `εᵤ εᵥ dt_{yₙ} x > 0`.

The proof combines two results on the projected gluing vector `πₙ γₙ` with `m₁ = m₂ = 0`:
its orientation is `-1` times `unstableSetInterStableSetLevelOrientation`
(`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`, in
`Orientation/Broken/Level.lean`), and the derivative of the time to the level along it is
negative (`eventually_mvfderiv_levelCrossingTime_lt_zero_of_broken`, in
`Orientation/Broken/Direction.lean`). The first asks for positive bases of the two pieces, which
are empty bases: it is applied to the orientations `εᵤ • or` and `(εᵤ εᵥ) • oq`, for which the
orientations of the pieces are positive (`Module.Ray.units_smul_of_map_neg`, with
`unstableSetInterStableSetLevelOrientation_neg_left` and `_neg_right`).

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
of `εᵤ εᵥ`: the constant sign in front of `εᵤ εᵥ` is `1`. -/
theorem eventually_pos_units_mul_mvfderiv_levelCrossingTime_of_broken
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
  set or' := εu • or
  set oq' := (εu * εv) • oq
  have hu : h.unstableSetInterStableSetLevelOrientation hf hp hr op or' hk₁ ⟨hy₀, rfl⟩ =
      positiveOrientation := by
    rw [Module.Ray.units_smul_of_map_neg (F := fun o ↦
        h.unstableSetInterStableSetLevelOrientation hf hp hr op o hk₁ ⟨hy₀, rfl⟩)
      (fun o ↦ unstableSetInterStableSetLevelOrientation_neg_right ..), hεu, smul_smul,
      Module.Ray.units_smul_of_pos _ (by simp)]
  have hv : h.unstableSetInterStableSetLevelOrientation hf hr hq or' oq' hk₂ ⟨hz₀, rfl⟩ =
      positiveOrientation := by
    rw [Module.Ray.units_smul_of_map_neg (F := fun o ↦
        h.unstableSetInterStableSetLevelOrientation hf hr hq or' o hk₂ ⟨hz₀, rfl⟩)
      (fun o ↦ unstableSetInterStableSetLevelOrientation_neg_right ..),
      Module.Ray.units_smul_of_map_neg (F := fun o ↦
        h.unstableSetInterStableSetLevelOrientation hf hr hq o oq hk₂ ⟨hz₀, rfl⟩)
      (fun o ↦ unstableSetInterStableSetLevelOrientation_neg_left ..), hεv, smul_smul,
      smul_smul, Module.Ray.units_smul_of_pos _ (by
        have := mul_self_pos.2 εu.ne_zero
        have := mul_self_pos.2 εv.ne_zero
        push_cast
        nlinarith)]
  have hpq (n : ℕ) :
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1) (by omega)
        ⟨hyn n, rfl⟩ = (εu * εv) • h.unstableSetInterStableSetLevelOrientation hf hp hq op oq'
          (k := 1) (by omega) ⟨hyn n, rfl⟩ := by
    rw [Module.Ray.units_smul_of_map_neg (F := fun o ↦
        h.unstableSetInterStableSetLevelOrientation hf hp hq op o (k := 1) (by omega)
          ⟨hyn n, rfl⟩)
      (fun o ↦ unstableSetInterStableSetLevelOrientation_neg_right ..), smul_smul,
      Module.Ray.units_smul_of_pos _ (by simp)]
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
  have hb0 : b 0 = bn.det b • bn 0 := by
    rw [bn.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
    conv_lhs => rw [← bn.sum_repr (b 0)]
    simp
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

end IsMorseSmaleGradient

end SymplecticGeometry

end
