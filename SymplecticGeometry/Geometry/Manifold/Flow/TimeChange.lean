/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import SymplecticGeometry.Dynamics.Flow.TimeChange
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Time changes along a complete flow

Let `φ` be the flow of a complete `C¹` vector field `v` on a Hausdorff boundaryless manifold
`M`, and `τ : M → ℝ` a bounded differentiable function with `1 + dτ(v) > 0` everywhere. This
file shows that the time change `Ψ x = φ (τ x) x`, which moves each point along its own orbit for
the time `τ x`, is a diffeomorphism.

Along the orbit of `x`, `Ψ (φ t x) = φ (t + τ (φ t x)) x`, and the reparametrization
`t ↦ t + τ (φ t x)` has derivative `1 + dτ(v)` at `φ t x`. So it is strictly increasing, and it
is onto `ℝ` because `τ` is bounded. This makes `Ψ` bijective: if `Ψ a = Ψ b`, then
`b = φ s a` with `s = τ a - τ b`, and the reparametrization along the orbit of `a` takes the same
value `τ a` at `s` and at `0`. The differential of `Ψ` is `dφ_{τ x} ∘ (id + dτ ⊗ v)`, since the
time-`t` map preserves `v`, and `id + dτ ⊗ v` is injective where `1 + dτ(v) ≠ 0`. So in finite
dimension `Ψ` is a local diffeomorphism by Tau Ceti's inverse function theorem
(`TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv`), hence a diffeomorphism.

The hypothesis holds for every multiple `c • τ` with `c ∈ [0, 1]`, since `1 + c dτ(v)` is a convex
combination of `1` and `1 + dτ(v)`; so each `c • τ` gives a time change that is a diffeomorphism
too, joining the identity (`c = 0`) to `Ψ` (`c = 1`). A continuous `τ` with compact support is
bounded, so all of this applies to it. This time change varies the time from point to point;
it differs from Tau Ceti's `Flow.timeChange`, which multiplies the time by a constant.

The two topological steps, that each reparametrization is onto `ℝ` and that the time change is
then bijective, hold for any flow of `ℝ` on a topological space: they are
`Flow.surjective_add_apply` and `Flow.bijective_apply_self`, in
`SymplecticGeometry/Dynamics/Flow/TimeChange.lean`.

The same holds for a time `τ` that is only `C^n` on an open set `U`, with `1 + dτ(v) > 0` on
`U`, such as a time that tends to infinity at the frontier of `U`. Boundedness is then replaced
by two conditions on each orbit: the times `s` with `φ s x ∈ U` form an interval, and
`s ↦ s + τ (φ s x)` maps it onto `ℝ`. On that interval the reparametrization is strictly
increasing, so `Flow.bijOn_apply_self` makes the time change a bijection from `U` onto `M`; it is
a local diffeomorphism on the open submanifold `U` by the same argument as above, hence a
diffeomorphism from `U` onto `M`.

## Main results

* `TauCeti.hasDerivAt_add_apply_globalFlow`: the derivative of `t ↦ t + τ (φ t x)`.
* `TauCeti.strictMono_add_apply_globalFlow`: the reparametrization is strictly increasing.
* `TauCeti.bijective_globalFlow_timeChange`: the time change is bijective.
* `TauCeti.injective_mfderiv_globalFlow_timeChange`: its differential is injective, and
  `TauCeti.isLocalDiffeomorph_globalFlow_timeChange`: it is a local diffeomorphism.
* `TauCeti.globalFlowTimeChangeDiffeomorph`: the time change of a complete `C^n` field (`1 ≤ n`)
  for a `C^n` time `τ`, as a `C^n` diffeomorphism; `TauCeti.globalFlowTimeChangeDiffeomorph_apply`
  gives its value.
* `TauCeti.mfderiv_flowOf_timeChange_apply` and
  `TauCeti.mfderiv_flowOf_timeChange_apply_eq_mfderiv_flowOf_apply`: the differential of the time
  change of the maximal flow at a point, in two forms, and
  `TauCeti.mfderiv_flowOf_timeChange_apply_self`: its value on `v x`.
* `TauCeti.mpullback_flowOf_timeChange_apply`: at a point, the time change of the maximal flow
  pulls a one-form that vanishes on `v` back as the fixed-time map does.
* `TauCeti.one_add_mvfderiv_const_smul_pos`: the hypothesis `1 + dτ(v) > 0` passes to `c • τ` for
  `c ∈ [0, 1]`.
* `TauCeti.strictMonoOn_add_apply_globalFlow`, `TauCeti.bijOn_globalFlow_timeChange`,
  `TauCeti.isLocalDiffeomorph_globalFlow_timeChange_opens` and
  `TauCeti.globalFlowTimeChangeOpensDiffeomorph`: the same for a time `τ` that is `C^n` on an
  open set `U`, giving a diffeomorphism from the open submanifold `U` onto `M`
  (`TauCeti.globalFlowTimeChangeOpensDiffeomorph_apply`).

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Theorem 3.1 (moving sublevels along the flow of a rescaled gradient field).
-/

public section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v) {τ : M → ℝ}

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- If `1 + dτ(v) > 0` at `y`, then `1 + d(c • τ)(v) > 0` at `y` for every `c ∈ [0, 1]`, since
it is a convex combination of `1` and `1 + dτ(v)`. -/
theorem one_add_mvfderiv_const_smul_pos {y : M} {c : ℝ} (hc : c ∈ Icc 0 1)
    (hpos : 0 < 1 + mvfderiv I τ y (v y)) : 0 < 1 + mvfderiv I (c • τ) y (v y) := by
  rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  rcases hc.2.lt_or_eq with hc1 | rfl
  · nlinarith [hc.1]
  · rwa [one_mul]

section MaximalFlow

include hv

/-- **The differential of a time change.** If `τ` is differentiable at `x` and `φ_{τ x} x` is
defined, the differential at `x` of the time change `z ↦ φ (τ z) z` sends `w` to
`dτ(w) • v (φ_{τ x} x) + dφ_{τ x}(w)`. -/
theorem mfderiv_flowOf_timeChange_apply {x : M} (hτ : MDifferentiableAt I 𝓘(ℝ) τ x)
    (hx : (τ x, x) ∈ flowDomain v) (w : TangentSpace I x) :
    mfderiv I I (fun z ↦ flowOf v (τ z) z) x w =
      mvfderiv I τ x w • v (flowOf v (τ x) x) + mfderiv I I (flowOf v (τ x)) x w := by
  have h := mfderiv_flowOf_comp_prodMk_apply (f := id) hv hτ mdifferentiableAt_id hx w
  -- `id z` reduces to `z`, so `h` is then the goal.
  rwa [mfderiv_id, ContinuousLinearMap.id_apply] at h

/-- If `τ` is differentiable at `x` and `φ_{τ x} x` is defined, the differential at `x` of the
time change `z ↦ φ (τ z) z` sends `w` to `dφ_{τ x}(dτ(w) • v x + w)`, since `dφ_{τ x}` carries
`v x` to `v (φ_{τ x} x)`. -/
theorem mfderiv_flowOf_timeChange_apply_eq_mfderiv_flowOf_apply {x : M}
    (hτ : MDifferentiableAt I 𝓘(ℝ) τ x) (hx : (τ x, x) ∈ flowDomain v) (w : TangentSpace I x) :
    mfderiv I I (fun z ↦ flowOf v (τ z) z) x w =
      mfderiv I I (flowOf v (τ x)) x (mvfderiv I τ x w • v x + w) := by
  have h := mfderiv_flowOf_comp_prodMk_apply_eq_mfderiv_flowOf_apply (g := id) hv hτ
    mdifferentiableAt_id hx w
  -- `id z` reduces to `z`, so `h` is then the goal.
  rwa [mfderiv_id, ContinuousLinearMap.id_apply] at h

/-- If `τ` is differentiable at `x` and `φ_{τ x} x` is defined, the differential at `x` of the
time change `z ↦ φ (τ z) z` sends `v x` to `(1 + dτ(v x)) • v (φ_{τ x} x)`. -/
theorem mfderiv_flowOf_timeChange_apply_self {x : M} (hτ : MDifferentiableAt I 𝓘(ℝ) τ x)
    (hx : (τ x, x) ∈ flowDomain v) :
    mfderiv I I (fun z ↦ flowOf v (τ z) z) x (v x) =
      (1 + mvfderiv I τ x (v x)) • v (flowOf v (τ x) x) := by
  rw [mfderiv_flowOf_timeChange_apply_eq_mfderiv_flowOf_apply hv hτ hx,
    show mvfderiv I τ x (v x) • v x + v x = (1 + mvfderiv I τ x (v x)) • v x by module,
    map_smul, mfderiv_flowOf_apply_self hv hx]

/-- **The pullback by a time change.** Let `φ` be the maximal flow of a `C¹` vector field `v`,
`τ` differentiable at `x` with `φ_{τ x} x` defined, and `α` a one-form vanishing on `v` at the
point `φ_{τ x} x`. Then the time change `z ↦ φ (τ z) z` and the time-`τ x` map `φ_{τ x}` pull `α`
back to the same covector at `x`. -/
theorem mpullback_flowOf_timeChange_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : RoughForm I M F 1} {x : M} (hτ : MDifferentiableAt I 𝓘(ℝ) τ x)
    (hx : (τ x, x) ∈ flowDomain v) (hαv : α (flowOf v (τ x) x) ![v (flowOf v (τ x) x)] = 0) :
    mpullback I I (fun z ↦ flowOf v (τ z) z) α x = mpullback I I (flowOf v (τ x)) α x := by
  ext u
  obtain ⟨w, rfl⟩ : ∃ w, u = ![w] := ⟨u 0, funext fun i ↦ by fin_cases i; simp⟩
  have hd := mfderiv_flowOf_timeChange_apply hv hτ hx w
  simp only [mpullback_apply, Matrix.cons_val_fin_one]
  -- The `dτ(w) v` part of the differential contributes nothing, as `α` vanishes on `v`.
  rw [show (fun _ : Fin 1 ↦ mfderiv I I (fun z ↦ flowOf v (τ z) z) x w) =
      ![mvfderiv I τ x w • v (flowOf v (τ x) x) + mfderiv I I (flowOf v (τ x)) x w] from
      funext fun i ↦ by fin_cases i; simpa using hd,
    ← (α _).coe_toAlternatingMap, AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, hαv, smul_zero, zero_add]
  congr 1
  exact funext fun i ↦ by fin_cases i; simp

end MaximalFlow

include hv hcomplete

/-- The reparametrization `t ↦ t + τ (φ t x)` of the orbit of `x` has derivative `1 + dτ(v)` at
`φ t x`. -/
theorem hasDerivAt_add_apply_globalFlow {t : ℝ} {x : M}
    (hτ : MDifferentiableAt I 𝓘(ℝ) τ (globalFlow v hv hcomplete t x)) :
    HasDerivAt (fun s ↦ s + τ (globalFlow v hv hcomplete s x))
      (1 + mvfderiv I τ (globalFlow v hv hcomplete t x) (v (globalFlow v hv hcomplete t x))) t := by
  rw [← flowOf_eq_globalFlow hv hcomplete]
  exact (hasDerivAt_id t).add
    (hasDerivAt_comp_flowOf hv (hcomplete.mem_flowDomain t x) (by rwa [flowOf_eq_globalFlow]))

/-- If `1 + dτ(v) > 0` everywhere, the reparametrization `t ↦ t + τ (φ t x)` of each orbit is
strictly increasing. -/
theorem strictMono_add_apply_globalFlow (hτ : MDifferentiable I 𝓘(ℝ) τ)
    (hpos : ∀ y, 0 < 1 + mvfderiv I τ y (v y)) (x : M) :
    StrictMono (fun s ↦ s + τ (globalFlow v hv hcomplete s x)) :=
  strictMono_of_hasDerivAt_pos (fun _ ↦ hasDerivAt_add_apply_globalFlow hv hcomplete (hτ _))
    fun _ ↦ hpos _

/-- **The time change along a complete flow is bijective.** If `τ` is differentiable and bounded
and `1 + dτ(v) > 0` everywhere, then `x ↦ φ (τ x) x` is a bijection of `M`. -/
theorem bijective_globalFlow_timeChange (hτ : MDifferentiable I 𝓘(ℝ) τ)
    (hτb : Bornology.IsBounded (range τ)) (hpos : ∀ y, 0 < 1 + mvfderiv I τ y (v y)) :
    Bijective (fun x ↦ globalFlow v hv hcomplete (τ x) x) :=
  (globalFlow v hv hcomplete).bijective_apply_self
    (fun x ↦ (strictMono_add_apply_globalFlow hv hcomplete hτ hpos x).injective)
    ((globalFlow v hv hcomplete).surjective_add_apply hτ.continuous hτb)

/-- **The differential of a time change.** If `τ` is differentiable at `x` and
`1 + dτ(v) ≠ 0` at `x`, the differential at `x` of the time change `z ↦ φ (τ z) z` is
injective. -/
theorem injective_mfderiv_globalFlow_timeChange {x : M}
    (hτ : MDifferentiableAt I 𝓘(ℝ) τ x) (hx : 1 + mvfderiv I τ x (v x) ≠ 0) :
    Injective (mfderiv I I (fun z ↦ globalFlow v hv hcomplete (τ z) z) x) := by
  rw [← flowOf_eq_globalFlow hv hcomplete]
  -- The differential is `dφ_{τ x} ∘ (id + dτ ⊗ v)`.
  have hd := mfderiv_flowOf_timeChange_apply_eq_mfderiv_flowOf_apply hv hτ
    (hcomplete.mem_flowDomain (τ x) x)
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have h0 : mvfderiv I τ x w • v x + w = 0 :=
    (bijective_mfderiv_flowOf hv (hcomplete.mem_flowDomain (τ x) x)).1
      (by rw [← hd, map_zero]; exact hw)
  -- Applying `dτ` gives `dτ(w) (1 + dτ(v)) = 0`, so `dτ(w) = 0`, and then `w = 0`.
  have h1 : mvfderiv I τ x w * (1 + mvfderiv I τ x (v x)) = 0 := by
    have := congrArg (mvfderiv I τ x) h0
    rw [map_add, map_smul, map_zero, smul_eq_mul] at this
    linarith
  have h2 : mvfderiv I τ x w = 0 := (mul_eq_zero.1 h1).resolve_right hx
  simpa [h2] using h0

omit hv in
/-- **A time change is a local diffeomorphism on an open set.** Let `v` be a complete `C^n`
vector field, `1 ≤ n`, on a finite-dimensional Hausdorff boundaryless manifold, with flow `φ`,
and `U` an open set on which `τ` is `C^n` with `1 + dτ(v) ≠ 0`. Then `x ↦ φ (τ x) x` is a `C^n`
local diffeomorphism at each point of `U`. -/
theorem isLocalDiffeomorphOn_globalFlow_timeChange [FiniteDimensional ℝ E] {n : ℕ∞}
    (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hτ : ContMDiffOn I 𝓘(ℝ) n τ U)
    (hne : ∀ y ∈ U, 1 + mvfderiv I τ y (v y) ≠ 0) :
    IsLocalDiffeomorphOn I I n
      (fun x ↦ globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (τ x) x) U := fun x ↦
  isLocalDiffeomorphAt_of_injective_mfderiv
    ((contMDiff_globalFlow_uncurry hcomplete hn hvn).comp_contMDiffOn
      (hτ.prodMk contMDiffOn_id))
    hU x.property BoundarylessManifold.isInteriorPoint (by exact_mod_cast hn)
    (injective_mfderiv_globalFlow_timeChange _ hcomplete
      ((hτ.contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt
        (by exact_mod_cast (zero_lt_one.trans_le hn).ne'))
      (hne x x.property)) rfl

omit hv in
/-- **A time change along a complete flow is a local diffeomorphism.** Let `v` be a complete
`C^n` vector field, `1 ≤ n`, on a finite-dimensional Hausdorff boundaryless manifold, with flow
`φ`, and `τ` a `C^n` function with `1 + dτ(v) ≠ 0` everywhere. Then `x ↦ φ (τ x) x` is a `C^n`
local diffeomorphism. -/
theorem isLocalDiffeomorph_globalFlow_timeChange [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hτ : ContMDiff I 𝓘(ℝ) n τ) (hne : ∀ y, 1 + mvfderiv I τ y (v y) ≠ 0) :
    IsLocalDiffeomorph I I n
      (fun x ↦ globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (τ x) x) := fun x ↦
  isLocalDiffeomorphOn_globalFlow_timeChange hcomplete hn hvn isOpen_univ hτ.contMDiffOn
    (fun y _ ↦ hne y) ⟨x, mem_univ x⟩

omit hv in
/-- **A time change along a complete flow is a diffeomorphism.** Let `v` be a complete `C^n`
vector field, `1 ≤ n`, on a finite-dimensional Hausdorff boundaryless manifold, with flow `φ`, and
`τ` a bounded `C^n` function with `1 + dτ(v) > 0` everywhere. Then `x ↦ φ (τ x) x` is a `C^n`
diffeomorphism of `M` (`globalFlowTimeChangeDiffeomorph_apply`). -/
noncomputable def globalFlowTimeChangeDiffeomorph [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hτ : ContMDiff I 𝓘(ℝ) n τ) (hτb : Bornology.IsBounded (range τ))
    (hpos : ∀ y, 0 < 1 + mvfderiv I τ y (v y)) : M ≃ₘ^n⟮I, I⟯ M :=
  (isLocalDiffeomorph_globalFlow_timeChange hcomplete hn hvn hτ fun y ↦ (hpos y).ne')
    |>.diffeomorphOfBijective <| bijective_globalFlow_timeChange _ hcomplete
      (hτ.mdifferentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')) hτb hpos

omit hv in
/-- The diffeomorphism `globalFlowTimeChangeDiffeomorph` moves `x` along the flow for time
`τ x`. -/
@[simp]
theorem globalFlowTimeChangeDiffeomorph_apply [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hτ : ContMDiff I 𝓘(ℝ) n τ) (hτb : Bornology.IsBounded (range τ))
    (hpos : ∀ y, 0 < 1 + mvfderiv I τ y (v y)) (x : M) :
    globalFlowTimeChangeDiffeomorph hcomplete hn hvn hτ hτb hpos x =
      globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (τ x) x := by
  rw [globalFlowTimeChangeDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]

/-! ### A time defined on an open set -/

omit hv in
/-- Let `U` be an open set on which `τ` is `C^n`, `1 ≤ n`, with `1 + dτ(v) ≠ 0` on `U`. Then the
time change `x ↦ φ (τ x) x` of a complete `C^n` field `v`, with `M` Hausdorff, boundaryless and
modelled on a finite-dimensional space, is a `C^n` local diffeomorphism on the open submanifold
`U`. -/
theorem isLocalDiffeomorph_globalFlow_timeChange_opens [FiniteDimensional ℝ E] {n : ℕ∞}
    (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : TopologicalSpace.Opens M} (hτ : ContMDiffOn I 𝓘(ℝ) n τ U)
    (hne : ∀ y ∈ U, 1 + mvfderiv I τ y (v y) ≠ 0) :
    IsLocalDiffeomorph I I n
      (fun x : U ↦ globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (τ x) x) := fun x ↦
  (isLocalDiffeomorph_subtype_val x).comp
    (hg := isLocalDiffeomorphOn_globalFlow_timeChange hcomplete hn hvn U.isOpen hτ hne x)

/-- If `τ` is differentiable on a set `U`, with `1 + dτ(v) > 0` there, then on each orbit the
reparametrization `t ↦ t + τ (φ t x)` is strictly increasing on the times `t` with `φ t x ∈ U`,
provided that these times form an interval. -/
theorem strictMonoOn_add_apply_globalFlow {U : Set M}
    (hτ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) τ y) (hpos : ∀ y ∈ U, 0 < 1 + mvfderiv I τ y (v y))
    {x : M} (hx : {s | globalFlow v hv hcomplete s x ∈ U}.OrdConnected) :
    StrictMonoOn (fun s ↦ s + τ (globalFlow v hv hcomplete s x))
      {s | globalFlow v hv hcomplete s x ∈ U} :=
  strictMonoOn_of_deriv_pos hx.convex
    (fun t ht ↦ (hasDerivAt_add_apply_globalFlow hv hcomplete (hτ _ ht)).continuousAt
      |>.continuousWithinAt)
    fun t ht ↦ by
      have ht : t ∈ {s | globalFlow v hv hcomplete s x ∈ U} := interior_subset ht
      rw [(hasDerivAt_add_apply_globalFlow hv hcomplete (hτ _ ht)).deriv]
      exact hpos _ ht

/-- **The time change by a time defined on a set is bijective onto `M`.** If `τ` is
differentiable on `U` with `1 + dτ(v) > 0` there, and along each orbit the times `s` with
`φ s x ∈ U` form an interval that `s ↦ s + τ (φ s x)` maps onto `ℝ`, then `x ↦ φ (τ x) x` maps
`U` bijectively onto `M`. -/
theorem bijOn_globalFlow_timeChange {U : Set M} (hτ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) τ y)
    (hpos : ∀ y ∈ U, 0 < 1 + mvfderiv I τ y (v y))
    (hconn : ∀ x, {s | globalFlow v hv hcomplete s x ∈ U}.OrdConnected)
    (hsurj : ∀ x, SurjOn (fun s ↦ s + τ (globalFlow v hv hcomplete s x))
      {s | globalFlow v hv hcomplete s x ∈ U} univ) :
    BijOn (fun x ↦ globalFlow v hv hcomplete (τ x) x) U univ :=
  (globalFlow v hv hcomplete).bijOn_apply_self
    (fun x ↦ (strictMonoOn_add_apply_globalFlow hv hcomplete hτ hpos (hconn x)).injOn) hsurj

omit hv in
/-- **A time change by a time defined on an open set.** Let `v` be a complete `C^n` vector
field, `1 ≤ n`, on a finite-dimensional Hausdorff boundaryless manifold, with flow `φ`, and `U`
an open set on which `τ` is `C^n` with `1 + dτ(v) > 0`. Suppose that along each orbit the times
`s` with `φ s x ∈ U` form an interval, which `s ↦ s + τ (φ s x)` maps onto `ℝ`. Then
`x ↦ φ (τ x) x` is a `C^n` diffeomorphism from the open submanifold `U` onto `M`
(`globalFlowTimeChangeOpensDiffeomorph_apply`). -/
noncomputable def globalFlowTimeChangeOpensDiffeomorph [FiniteDimensional ℝ E] {n : ℕ∞}
    (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : TopologicalSpace.Opens M} (hτ : ContMDiffOn I 𝓘(ℝ) n τ U)
    (hpos : ∀ y ∈ U, 0 < 1 + mvfderiv I τ y (v y))
    (hconn : ∀ x,
      {s | globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x ∈ U}.OrdConnected)
    (hsurj : ∀ x,
      SurjOn (fun s ↦ s + τ (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x))
        {s | globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x ∈ U} univ) :
    U ≃ₘ^n⟮I, I⟯ M :=
  (isLocalDiffeomorph_globalFlow_timeChange_opens hcomplete hn hvn hτ fun y hy ↦ (hpos y hy).ne')
    |>.diffeomorphOfBijective <| by
      have h := bijOn_globalFlow_timeChange _ hcomplete (fun y hy ↦
        (hτ.contMDiffAt (U.isOpen.mem_nhds hy)).mdifferentiableAt
          (by exact_mod_cast (zero_lt_one.trans_le hn).ne')) hpos hconn hsurj
      exact ⟨injOn_iff_injective.1 h.injOn, surjOn_iff_surjective.1 h.surjOn⟩

omit hv in
/-- The diffeomorphism `globalFlowTimeChangeOpensDiffeomorph` moves `x` along the flow for time
`τ x`. -/
@[simp]
theorem globalFlowTimeChangeOpensDiffeomorph_apply [FiniteDimensional ℝ E] {n : ℕ∞}
    (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {U : TopologicalSpace.Opens M} (hτ : ContMDiffOn I 𝓘(ℝ) n τ U)
    (hpos : ∀ y ∈ U, 0 < 1 + mvfderiv I τ y (v y))
    (hconn : ∀ x,
      {s | globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x ∈ U}.OrdConnected)
    (hsurj : ∀ x,
      SurjOn (fun s ↦ s + τ (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x))
        {s | globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete s x ∈ U} univ) (x : U) :
    globalFlowTimeChangeOpensDiffeomorph hcomplete hn hvn hτ hpos hconn hsurj x =
      globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete (τ x) x :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) x

end TauCeti

end
