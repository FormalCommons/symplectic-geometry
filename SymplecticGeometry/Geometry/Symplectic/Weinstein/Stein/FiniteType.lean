/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Stage
import Mathlib.Data.Set.Card
import SymplecticGeometry.Analysis.Calculus.ConvexBlowUp
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Moser.Stability
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Rescale
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.End
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.CriticalValue
import SymplecticGeometry.Topology.Maps.Proper

/-!
# A Stein structure after finitely many critical levels

Let `S` be a stage (`SymplecticGeometry.SteinStage`) of the induction over sublevels that starts
from the data `(ω₀, X₀, f₀)`, which need not be a Weinstein structure, and suppose that the
critical points of `f₀` above the level `c''` of the stage are nondegenerate, lie below a level
`c'`, and have pairwise distinct values. Then finitely many steps out of stages, one for each of
these critical points, glued one after the other, give a Weinstein homotopy from the structure
of `S` that ends as a Stein structure around a sublevel holding every critical point, and that
above a level `c₁ < c` only scales the form by a smooth positive factor `κ t`.

## Main declarations

* `SymplecticGeometry.SteinSublevelHomotopy`: a Weinstein homotopy that ends as a Stein structure
  around a sublevel holding every critical point, that above a level `c₁` only scales the form by
  a factor `κ t`, and whose barriers are the regular values outside `Ioc a c₁`.
* `SymplecticGeometry.SteinStage.nonempty_steinSublevelHomotopy_of_injOn`: the homotopy above,
  for the stage `S`.
* `SymplecticGeometry.SteinScalingHomotopy`: a Weinstein homotopy from `(ω, X, f)` that ends as a
  Stein structure around a sublevel holding every critical point and that above a level `c₁` of
  `f` only scales the form by a factor `κ t`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset`:
  for a Weinstein structure `(ω, X, f)` all of whose critical points lie below a level `c`, such
  a homotopy with `c₁ < c`.
* `IsWeinsteinStructure.exists_isSteinStructureOn_top_smul`: for a Weinstein structure
  `(ω, X, f)` that is Stein on an open set holding `{f < l}` and every critical point, and a
  constant `a > 0`, a Stein structure on all of `M` with the form `a • ω` and the field `X`,
  whose function is a Weinstein function for `(a • ω, X)` with the critical points of `f`.
* `SymplecticGeometry.IsWeinsteinHomotopy.exists_diffeotopy_mpullback_inv_smul_eq`: for a
  Weinstein homotopy from `(ω, X)` that, above a level `c₁` of a proper function `f` bounded
  below, keeps the field and multiplies the form by `κ t`, a diffeotopy fixing `{f > c₁}` that
  pulls `(κ t)⁻¹ • ωt t` back to `ω`.
* `SymplecticGeometry.FixedFormSteinStructure`: a Stein structure on all of `M` with the form
  `ω`, together with the homotopy, the Stein structure at its end and Moser's diffeotopy from
  which it is built.
* `IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`: for a Weinstein
  structure `(ω, X, f)` all of whose critical points lie below a level `c`, a Stein structure on
  all of `M` with the form `ω` itself, whose field is `X` above a level `c₁ < c` and whose
  critical points lie below `c₁`, finitely many if `f` has finitely many, as a
  `SymplecticGeometry.FixedFormSteinStructure`.

The proof of `SymplecticGeometry.SteinStage.nonempty_steinSublevelHomotopy_of_injOn` is an
induction on the number of critical points of `f₀` above `c''`, which is finite since they lie
in a compact band
(`SymplecticGeometry.SteinStage.finite_criticalPoints_inter_preimage_Ioc`).
Each step crosses the lowest one, `p`, up to a level `b` below the next critical value (or below
`c` after the last), by `SymplecticGeometry.SteinStage.exists_steinSublevelStep`; the stage after
it, `SymplecticGeometry.SteinStage.next`, has one critical point fewer above its level `c''`.

With no critical point left, the homotopy is constant, by
`SymplecticGeometry.SteinStage.nonempty_steinSublevelHomotopy_of_eq_empty`.
Otherwise the step and the homotopy of the induction hypothesis are glued, in
`SteinStage.nonempty_steinSublevelHomotopy_of_steinSublevelStep`, by
`IsWeinsteinHomotopy.trans_of_isRegularValue`, whose barriers are
`SymplecticGeometry.SteinSublevelStep.isRegularValue_ft`. The factor `κ` is built along the
induction: the concatenation of `t ↦ exp (μ t)`, for the rate `μ` of the step, with `exp μ`
times the factor of the remaining steps, so that it is smooth by `ContMDiff.collaredConcat`.

For a Weinstein structure `(ω, X, f)` with its critical points in `{f < c}`, these lie below
some `c' < c`, since `f` is a closed map and its critical set is closed
(`TauCeti.exists_lt_criticalPoints_subset_preimage_Iio`).
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints`, with `a = c'`,
makes `f` Morse with distinct critical values without changing it on `{f ≥ c'}`; the induction
then runs from `SymplecticGeometry.SteinStage.init`, whose Stein open set is empty, at a
level below every value of the function.

For the Stein structure on all of `M`, the end function
`SymplecticGeometry.IsWeinsteinStructure.endFunction`, for a reparametrization from
`SymplecticGeometry.exists_contDiffOn_Iio_tendsto_atTop` that is the identity up to a level above
every critical value, given by
`TauCeti.exists_lt_criticalPoints_subset_preimage_Iio`, and blows
up at `l`, gives the case `a = 1`, as in
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_top`.
Rescaling by the constant function `a` then multiplies the form by `a` and keeps the field
(`SymplecticGeometry.rescaledForm_smul`, `SymplecticGeometry.rescaledForm_one`), and
composing the function with `s ↦ a * s` keeps the structure Stein
(`SymplecticGeometry.IsSteinStructureOn.rescale_comp`) and Weinstein
(`SymplecticGeometry.IsWeinsteinStructure.rescale`,
`SymplecticGeometry.IsWeinsteinStructure.comp_of_tendsto_atTop`). The critical points of each
function are the zeros of `X`, for which it is gradient-like.

This is the deduction of Theorem 13.9 of [CieliebakEliashberg2012] from the one-level step, for a
point as the parameter space, stopped after finitely many critical levels; the library uses it
for Theorem 17 of [Giroux2017], the case of a Weinstein domain. The scaling by a constant is
the constant case of Lemma 19 of [Giroux2017].

The diffeotopy of
`SymplecticGeometry.IsWeinsteinHomotopy.exists_diffeotopy_mpullback_inv_smul_eq` comes from
Moser's argument. The forms `σ t = (κ t)⁻¹ • ωt t` are symplectic and start at
`ω`; the one-forms `(κ t)⁻¹ • ι_{Xt t} ωt t - ι_X ω` are primitives of `σ t - ω`, form a smooth
family (`SymplecticGeometry.IsSmoothFamily.interiorₗ`), and vanish on `{f > c₁}`, so off a
compact sublevel. `TauCeti.SmoothTwoForm.exists_diffeotopy_mpullback_eq_of_isSmoothFamily` then
gives the diffeotopy.

`IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset` puts the others
together. The homotopy of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset`
ends in a structure that is Stein around its critical points and, above `c₀`, has the form
`κ 1 • ω` and the field `X`; `IsWeinsteinStructure.exists_isSteinStructureOn_top_smul`, for
`a = (κ 1)⁻¹`, makes it Stein on all of `M` with the form `(κ 1)⁻¹ • ωt 1`, and
`SymplecticGeometry.IsWeinsteinHomotopy.exists_diffeotopy_mpullback_inv_smul_eq` gives a
diffeomorphism `ψ`, the identity on `{f > c₀}`, that pulls this form back to `ω`.
Pulling the structure back along `ψ`
(`SymplecticGeometry.IsSteinStructureOn.pullback`,
`SymplecticGeometry.IsWeinsteinStructure.pullback`) gives the Stein structure for `ω`. Its
field is `X` wherever `ψ` is the identity nearby
(`VectorField.mpullback_apply_eq_self_of_eventuallyEq_id`), and its critical points are the
preimages under `ψ` of those of `ft 1` (`IsLocalDiffeomorph.criticalPoints_comp`), which lie
in `{f ≤ c₀}` since `ψ` fixes every point above `c₀`. The final level `c₁` is taken strictly
between `c₀` and `c`, as `ψ` is only known to be the identity on the open set `{f > c₀}`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section C
-/

public section

open scoped Manifold Topology

namespace SymplecticGeometry

open Set TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

/-- **A Weinstein homotopy ending Stein below a level.** For a function `f₀`, a two-form `σ`, a
vector field `X`, a function `f` and levels `a`, `c''`, `c'`, `c` on `M`, this bundles a Weinstein
homotopy `t ↦ (ωt t, Xt t, ft t)` starting at `(σ, X, f)` (the parent
`SymplecticGeometry.WeinsteinHomotopyFrom σ X f`), a factor `κ : [0, 1] → ℝ`, levels `c₁` and
`l₁`, an almost complex structure `J'` and an open set `O'` of `M`, such that:
* `max c' c'' ≤ c₁ < c`;
* `κ` is smooth and positive, with `κ 0 = 1`;
* on `{f₀ ≥ c₁}`, the form at time `t` is `κ t • σ`, and the field and the function are `X` and
  `f`;
* every critical point of every `ft t` is a critical point of `f`;
* every regular value of `f` outside `Ioc a c₁` is a regular value of every `ft t`;
* `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in `O'`, and
  `(J', ωt 1, Xt 1, ft 1)` is a Stein structure on `O'`.

This is what the induction over critical levels gives a stage
(`SymplecticGeometry.SteinStage.nonempty_steinSublevelHomotopy_of_injOn`). -/
@[ext]
structure SteinSublevelHomotopy (f₀ : M → ℝ) (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (a c'' c' c : ℝ)
    extends WeinsteinHomotopyFrom σ X f where
  /-- The factor by which the form is scaled above `c₁`. -/
  κ : unitInterval → ℝ
  /-- The level above which the homotopy only scales the form. -/
  c₁ : ℝ
  /-- The level `c₁` lies above `c'` and `c''`. -/
  max_le_c₁ : max c' c'' ≤ c₁
  /-- The level `c₁` lies below `c`. -/
  c₁_lt : c₁ < c
  /-- The factor is smooth. -/
  contMDiff_κ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ
  /-- The factor is `1` at time `0`. -/
  κ_zero : κ 0 = 1
  /-- The factor is positive. -/
  κ_pos (t : unitInterval) : 0 < κ t
  /-- Above `c₁` the form at time `t` is `σ` scaled by `κ t`. -/
  ωt_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f₀ x) : (ωt t).val x = κ t • σ.val x
  /-- The fields are fixed above `c₁`. -/
  Xt_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f₀ x) : Xt t x = X x
  /-- The functions are fixed above `c₁`. -/
  ft_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f₀ x) : ft t x = f x
  /-- No critical point is created. -/
  criticalPoints_subset (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f
  /-- Every regular value of `f` outside `Ioc a c₁` stays a regular value. -/
  isRegularValue_ft {v : ℝ} (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f v) (hva : v ∉ Ioc a c₁)
    (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) v
  /-- The level below which the end is Stein. -/
  l₁ : ℝ
  /-- The almost complex structure of the end. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the end is Stein. -/
  O' : Opens M
  /-- The level `l₁` lies below `c₁`. -/
  l₁_lt : l₁ < c₁
  /-- The open sublevel `{ft 1 < l₁}` lies in `O'`. -/
  preimage_Iio_subset : ft 1 ⁻¹' Iio l₁ ⊆ O'
  /-- Every critical point of the end lies in `{ft 1 < l₁}`. -/
  criticalPoints_subset_preimage_Iio : criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁
  /-- The end is a Stein structure on `O'`. -/
  isSteinStructureOn : IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) O'

namespace SteinStage

variable {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₀ : M → ℝ}

/-- **No critical level left.** Let `S` be a stage and `c' < c` with `S.c'' < c`. If `f₀` has no
critical point in `{f₀ > S.c''}`, then the constant homotopy at `(S.σ, S.X, S.f)`, with `κ = 1`,
is a `SymplecticGeometry.SteinSublevelHomotopy` with the levels `S.a`, `S.c''`, `c'` and `c`. -/
theorem nonempty_steinSublevelHomotopy_of_eq_empty
    (S : SteinStage ω₀ X₀ f₀) {c' c : ℝ} (hc' : c' < c) (hSc : S.c'' < c)
    (h0 : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' = ∅) :
    Nonempty (SteinSublevelHomotopy f₀ S.σ S.X S.f S.a S.c'' c' c) := by
  have hc₁ : S.c'' < (S.c'' + c) / 2 := by linarith
  exact ⟨{
    toWeinsteinHomotopyFrom := .refl S.isWeinsteinStructure
    κ := fun _ ↦ 1
    c₁ := max c' ((S.c'' + c) / 2)
    max_le_c₁ := max_le_max le_rfl hc₁.le
    c₁_lt := max_lt hc' (by linarith)
    contMDiff_κ := contMDiff_const
    κ_zero := rfl
    κ_pos := fun _ ↦ one_pos
    ωt_apply_of_le := fun _ _ _ ↦ by rw [WeinsteinHomotopyFrom.refl_ωt, one_smul]
    Xt_apply_of_le := fun _ _ _ ↦ by rw [WeinsteinHomotopyFrom.refl_Xt]
    ft_apply_of_le := fun _ _ _ ↦ by rw [WeinsteinHomotopyFrom.refl_ft]
    criticalPoints_subset := fun _ ↦ by rw [WeinsteinHomotopyFrom.refl_ft]
    isRegularValue_ft := fun hv _ _ ↦ by rwa [WeinsteinHomotopyFrom.refl_ft]
    l₁ := S.l
    J' := S.J
    O' := S.O
    l₁_lt := S.l_le_c''.trans_lt (hc₁.trans_le (le_max_right _ _))
    preimage_Iio_subset := fun x hx ↦
      S.preimage_Iic_l_subset (le_of_lt (by rwa [WeinsteinHomotopyFrom.refl_ft] at hx))
    criticalPoints_subset_preimage_Iio := by
      simpa only [WeinsteinHomotopyFrom.refl_ft] using S.criticalPoints_subset_preimage_Iio_l h0
    isSteinStructureOn := by
      simpa only [WeinsteinHomotopyFrom.refl_ωt, WeinsteinHomotopyFrom.refl_Xt,
        WeinsteinHomotopyFrom.refl_ft] using S.isSteinStructureOn }⟩

/-- **Gluing a step to the homotopy of the remaining steps.** Let `S` be a stage, `p` a point
with `S.c'' < f₀ p`, `s` a step across `p` out of `S`, and `c'`, `c` levels. A
`SymplecticGeometry.SteinSublevelHomotopy` from the end `(s.ωt 1, s.Xt 1, s.ft 1)` of the step,
with the levels `S.a` and `s.c''`, gives one from `(S.σ, S.X, S.f)`, with the levels `S.a` and
`S.c''` and the same `c₁`: the step followed by that homotopy, with factor the concatenation of
`t ↦ exp (s.μ * t)` with `t ↦ exp s.μ * κ t`. -/
theorem nonempty_steinSublevelHomotopy_of_steinSublevelStep
    (S : SteinStage ω₀ X₀ f₀) {p : M} (hpc : S.c'' < f₀ p) {b : ℝ}
    (s : SteinSublevelStep S.J S.σ S.X S.f S.a b p) {c' c : ℝ}
    (H : SteinSublevelHomotopy f₀ (s.ωt 1) (s.Xt 1) (s.ft 1) S.a s.c'' c' c) :
    Nonempty (SteinSublevelHomotopy f₀ S.σ S.X S.f S.a S.c'' c' c) := by
  have hpc'' := S.apply_lt_c''_of_steinSublevelStep hpc s
  have hc''c₁ : s.c'' ≤ H.c₁ := (le_max_right _ _).trans H.max_le_c₁
  -- Above `c₁`, the step is fixed but for the factor `exp (μ t)` of the form.
  have hx'' {x : M} (hx : H.c₁ ≤ f₀ x) : s.c'' ≤ S.f x := by
    rw [S.f_apply_of_le (hpc.trans hpc'' |>.le.trans (hc''c₁.trans hx))]
    exact hc''c₁.trans hx
  have hbar (v : ℝ) (hv : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) S.f v) (hvS : v ∉ Ioc S.a H.c₁)
      (t : unitInterval) : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (s.ft t) v :=
    s.isRegularValue_ft hv (fun h ↦ hvS ⟨h.1, h.2.trans hc''c₁⟩) t
  obtain ⟨hG, hGreg⟩ := s.isWeinsteinHomotopy.trans_of_isRegularValue H.isWeinsteinHomotopy
    H.ωt_zero.symm H.Xt_zero.symm H.ft_zero.symm S.isWeinsteinStructure.isGeneralizedMorse
    S.isWeinsteinStructure.isProperMap bddAbove_Ioc hbar
    fun v hv hvS ↦ H.isRegularValue_ft (hbar v hv hvS 1) hvS
  have hexp : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ Real.exp (s.μ * t) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul contMDiff_subtypeVal_Icc)
  refine ⟨{
    ωt := collaredConcat s.ωt H.ωt
    Xt := collaredConcat s.Xt H.Xt
    ft := collaredConcat s.ft H.ft
    isWeinsteinHomotopy := hG
    ωt_zero := by rw [collaredConcat_zero, s.ωt_zero]
    Xt_zero := by rw [collaredConcat_zero, s.Xt_zero]
    ft_zero := by rw [collaredConcat_zero, s.ft_zero]
    κ := collaredConcat (fun t ↦ Real.exp (s.μ * t)) fun t ↦ Real.exp s.μ * H.κ t
    c₁ := H.c₁
    max_le_c₁ := max_le (le_max_left _ _ |>.trans H.max_le_c₁)
      ((hpc.trans hpc'').le.trans hc''c₁)
    c₁_lt := H.c₁_lt
    contMDiff_κ := hexp.collaredConcat (contMDiff_const.mul H.contMDiff_κ) (by simp [H.κ_zero])
      (by simp)
    κ_zero := by simp
    κ_pos := collaredConcat_mem (s := Ioi 0) (fun _ ↦ Real.exp_pos _)
      fun t ↦ mul_pos (Real.exp_pos _) (H.κ_pos t)
    ωt_apply_of_le := fun t x hx ↦ ?_
    Xt_apply_of_le := fun t x hx ↦
      collaredConcat_mem (s := {Y : (y : M) → TangentSpace 𝓘(ℝ, E) y | Y x = S.X x})
        (fun r ↦ s.Xt_apply_of_le r (hx'' hx))
        (fun r ↦ (H.Xt_apply_of_le r hx).trans (s.Xt_apply_of_le 1 (hx'' hx))) t
    ft_apply_of_le := fun t x hx ↦ collaredConcat_mem (s := {g : M → ℝ | g x = S.f x})
      (fun r ↦ s.ft_apply_of_le r (hx'' hx))
      (fun r ↦ (H.ft_apply_of_le r hx).trans (s.ft_apply_of_le 1 (hx'' hx))) t
    criticalPoints_subset :=
      collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) S.f})
        s.criticalPoints_subset fun t ↦ (H.criticalPoints_subset t).trans
          (s.criticalPoints_subset 1)
    isRegularValue_ft := fun hv hva ↦ hGreg _ hv hva
    l₁ := H.l₁
    J' := H.J'
    O' := H.O'
    l₁_lt := H.l₁_lt
    preimage_Iio_subset := by rw [collaredConcat_one]; exact H.preimage_Iio_subset
    criticalPoints_subset_preimage_Iio := by
      rw [collaredConcat_one]; exact H.criticalPoints_subset_preimage_Iio
    isSteinStructureOn := by
      rw [collaredConcat_one, collaredConcat_one, collaredConcat_one]
      exact H.isSteinStructureOn }⟩
  -- Above `c₁`, the step scales the form by `exp (μ t)`, then the rest by `κ t`.
  simp only [collaredConcat_def]
  split_ifs
  · exact s.ωt_apply_of_le _ (hx'' hx)
  · rw [H.ωt_apply_of_le _ hx, s.ωt_apply_of_le 1 (hx'' hx), smul_smul, Set.Icc.coe_one,
      mul_one, mul_comm]

/-- **A Stein structure after finitely many critical levels.** Let `S` be a stage, on a Hausdorff
manifold, of the induction over sublevels from the data `(ω₀, X₀, f₀)`, which need not be a
Weinstein structure, and let `c' < c` with `S.c'' < c`. Suppose that the critical points of `f₀`
in `{f₀ > S.c''}` are nondegenerate, lie in `{f₀ < c'}`, and have pairwise distinct values. Then
`S` has a `SymplecticGeometry.SteinSublevelHomotopy f₀ S.σ S.X S.f S.a S.c'' c' c`: a Weinstein
homotopy `t ↦ (ωt t, Xt t, ft t)` from `(S.σ, S.X, S.f)`, a smooth positive `κ : [0, 1] → ℝ` with
`κ 0 = 1`, and a level `c₁` with `max c' S.c'' ≤ c₁ < c` such that:
* on `{f₀ ≥ c₁}`, the form at time `t` is `κ t • S.σ`, and the field and the function are `S.X`
  and `S.f`;
* every critical point of every `ft t` is a critical point of `S.f`;
* every regular value of `S.f` outside `Ioc S.a c₁` is a regular value of every `ft t`;
* for a level `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in an
  open set `O'` on which `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for some almost
  complex structure `J'`. -/
theorem nonempty_steinSublevelHomotopy_of_injOn [T2Space M]
    (S : SteinStage ω₀ X₀ f₀) {c' c : ℝ} (hc' : c' < c) (hSc : S.c'' < c)
    (hnd : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'',
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₀ x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' ⊆ f₀ ⁻¹' Iio c')
    (hinj : InjOn f₀ (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'')) :
    Nonempty (SteinSublevelHomotopy f₀ S.σ S.X S.f S.a S.c'' c' c) := by
  obtain ⟨n, hn⟩ : ∃ n, (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  -- The critical points above `c''` lie below `c'`, so are finitely many.
  have hfin : (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').Finite :=
    (S.finite_criticalPoints_inter_preimage_Ioc c').subset
      fun x hx ↦ ⟨hx.1, hx.2, le_of_lt (hcrit hx)⟩
  rcases (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'').eq_empty_or_nonempty with h0 | hne
  · exact S.nonempty_steinSublevelHomotopy_of_eq_empty hc' hSc h0
  -- The lowest critical point `p` above `c''`, and a regular level `b` just above it.
  obtain ⟨p, hp, b, hbc, hbreg, hcritb⟩ :=
    exists_isRegularValue_criticalPoints_inter_preimage_Ioc_eq_singleton hfin hne
      (fun x hx ↦ (hcrit hx).out.trans hc') hinj
  obtain ⟨s, δ, hδ, hδc, hnext⟩ := S.exists_steinSublevelStep (hnd p hp) hp.2 hbreg hcritb
  have hρ := s.apply_lt_ρ 1
  have hpc'' := S.apply_lt_c''_of_steinSublevelStep hp.2 s
  have hcp : S.c'' < f₀ p := hp.2
  have hSf : S.f p = f₀ p := S.f_apply_of_le hcp.le
  have hal : S.a < s.ρ 1 + δ / 2 := by
    linarith [S.a_lt_l, S.l_le_c'']
  obtain ⟨hl'O, hl'reg, hl'crit⟩ := hnext (s.ρ 1 + δ / 2) ⟨by linarith, by linarith⟩
  set S' := S.next hp.2 s hal (by linarith) hl'O hl'reg hl'crit
  have hS'c : S'.c'' = s.c'' := next_c'' ..
  -- The critical points above the level `c''` of the next stage are those above `c''`, but `p`.
  have hsub : criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S'.c'' ⊆
      criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S.c'' :=
    fun x hx ↦ ⟨hx.1, hp.2.out.trans (hpc''.trans (hS'c ▸ hx.2))⟩
  have hlt : (criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioi S'.c'').ncard < n := by
    rw [← hn]
    exact ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
      ⟨p, hp, fun h ↦ (lt_irrefl _) (hpc''.trans (hS'c ▸ h.2))⟩) hfin
  obtain ⟨H⟩ := ih _ hlt S' (hS'c ▸ s.c''_lt.trans hbc) (fun x hx ↦ hnd x (hsub hx))
    (hsub.trans hcrit) (hinj.mono hsub) rfl
  rw [show S'.σ = s.ωt 1 from next_σ .., show S'.X = s.Xt 1 from next_X ..,
    show S'.f = s.ft 1 from next_f .., show S'.a = S.a from next_a .., hS'c] at H
  exact S.nonempty_steinSublevelHomotopy_of_steinSublevelStep hp.2 s H

end SteinStage

/-- **A Weinstein homotopy ending Stein around its critical points.** For a two-form `ω`, a vector
field `X` and a function `f` on `M`, this bundles a Weinstein homotopy `t ↦ (ωt t, Xt t, ft t)`
starting at `(ω, X, f)` (the parent `SymplecticGeometry.WeinsteinHomotopyFrom ω X f`), a factor
`κ : [0, 1] → ℝ`, levels `c₁` and `l₁`, an almost complex structure `J'` and an open set `O'` of
`M`, such that:
* `κ` is smooth and positive, with `κ 0 = 1`;
* on `{f ≥ c₁}`, the form at time `t` is `κ t • ω`, and the field and the function are `X` and
  `f`;
* every critical point of every `ft t` is a critical point of `f`;
* `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in `O'`, and
  `(J', ωt 1, Xt 1, ft 1)` is a Stein structure on `O'`.

It is what
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset`
gives. Unlike `SymplecticGeometry.SteinSublevelHomotopy`, it measures its levels with the function
`f` at which it starts and records no barrier of regular values. -/
@[ext]
structure SteinScalingHomotopy (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ)
    extends WeinsteinHomotopyFrom ω X f where
  /-- The factor by which the form is scaled above `c₁`. -/
  κ : unitInterval → ℝ
  /-- The level above which the homotopy only scales the form. -/
  c₁ : ℝ
  /-- The factor is smooth. -/
  contMDiff_κ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ
  /-- The factor is `1` at time `0`. -/
  κ_zero : κ 0 = 1
  /-- The factor is positive. -/
  κ_pos (t : unitInterval) : 0 < κ t
  /-- Above `c₁` the form at time `t` is `ω` scaled by `κ t`. -/
  ωt_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f x) : (ωt t).val x = κ t • ω.val x
  /-- The fields are fixed above `c₁`. -/
  Xt_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f x) : Xt t x = X x
  /-- The functions are fixed above `c₁`. -/
  ft_apply_of_le (t : unitInterval) {x : M} (hx : c₁ ≤ f x) : ft t x = f x
  /-- No critical point is created. -/
  criticalPoints_subset (t : unitInterval) :
    criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f
  /-- The level below which the end is Stein. -/
  l₁ : ℝ
  /-- The almost complex structure of the end. -/
  J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The open set on which the end is Stein. -/
  O' : Opens M
  /-- The level `l₁` lies below `c₁`. -/
  l₁_lt : l₁ < c₁
  /-- The open sublevel `{ft 1 < l₁}` lies in `O'`. -/
  preimage_Iio_subset : ft 1 ⁻¹' Iio l₁ ⊆ O'
  /-- Every critical point of the end lies in `{ft 1 < l₁}`. -/
  criticalPoints_subset_preimage_Iio : criticalPoints 𝓘(ℝ, E) (ft 1) ⊆ ft 1 ⁻¹' Iio l₁
  /-- The end is a Stein structure on `O'`. -/
  isSteinStructureOn : IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) O'

namespace IsWeinsteinStructure

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **A Stein structure around every critical point.** Let `(ω, X, f)` be a Weinstein structure
on a Hausdorff manifold all of whose critical points lie in `{f < c}`. Then there is a
`SymplecticGeometry.SteinScalingHomotopy` from `(ω, X, f)` whose level `c₁` lies below `c`: a
Weinstein homotopy `t ↦ (ωt t, Xt t, ft t)` from `(ω, X, f)` and a smooth positive
`κ : [0, 1] → ℝ` with `κ 0 = 1` such that:
* on `{f ≥ c₁}`, the form at time `t` is `κ t • ω`, and the field and the function are `X` and
  `f`;
* every critical point of every `ft t` is a critical point of `f`;
* for a level `l₁ < c₁`, every critical point of `ft 1` lies in `{ft 1 < l₁}`, which lies in an
  open set `O'` on which `(ωt 1, Xt 1, ft 1)` is the Stein structure of `ft 1` for some almost
  complex structure `J'`. -/
theorem exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset
    [T2Space M] (hW : IsWeinsteinStructure ω X f) {c : ℝ}
    (hc : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio c) :
    ∃ H : SteinScalingHomotopy ω X f, H.c₁ < c := by
  have := hW.isProperMap.sigmaCompactSpace
  -- A level `c' < c` above every critical value.
  obtain ⟨c', hc'c, hc'⟩ := exists_lt_criticalPoints_subset_preimage_Iio
    (hW.isGeneralizedMorse.contMDiff.of_le (by simp)) hW.isProperMap.isClosedMap hc
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, c' + ε < c := ⟨(c - c') / 2, by linarith, by linarith⟩
  -- A Morse function with distinct critical values, equal to `f` on `{f ≥ c'}`.
  obtain ⟨X₁, F, hH₁, hX₁0, hF0, habove₁, hFε, hcrit₁, hreg₁, hmorse, hinj⟩ :=
    hW.exists_isWeinsteinHomotopy_isMorse_injOn_criticalPoints hc' hε
  have hW₁ : IsWeinsteinStructure ω (X₁ 1) (F 1) := hH₁.isWeinsteinStructure 1
  have hcritF : criticalPoints 𝓘(ℝ, E) (F 1) ⊆ F 1 ⁻¹' Iio (c' + ε) := fun x hx ↦ by
    have : f x < c' := hc' (hcrit₁ 1 hx)
    exact show F 1 x < c' + ε by linarith [(abs_sub_lt_iff.1 (hFε 1 x)).1]
  -- The finite induction from the first stage, Stein on the empty open set below every value.
  obtain ⟨J, -⟩ := hW.isSymplectic.isNondegenerate.exists_compatible
  obtain ⟨B₁, hB₁⟩ := hW₁.bddBelow
  have hl (x : M) : min B₁ c - 1 < F 1 x := by
    linarith [min_le_left B₁ c, hB₁ ⟨x, rfl⟩]
  have hlc : min B₁ c - 1 < c := by linarith [min_le_right B₁ c]
  obtain ⟨H⟩ := (SteinStage.init hW₁ J (by linarith : min B₁ c - 1 - 1 < min B₁ c - 1)
    hl).nonempty_steinSublevelHomotopy_of_injOn hεc (by simpa using hlc)
    (fun x hx ↦ hmorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx.1))
    (fun x hx ↦ hcritF hx.1) (hinj.mono inter_subset_left)
  simp only [SteinStage.init_σ, SteinStage.init_X, SteinStage.init_f, SteinStage.init_a,
    SteinStage.init_c''] at H
  have hc''c₁ : c' + ε ≤ H.c₁ := (le_max_left _ _).trans H.max_le_c₁
  obtain ⟨hG, -⟩ := hH₁.trans_of_isRegularValue H.isWeinsteinHomotopy H.ωt_zero.symm
    H.Xt_zero.symm H.ft_zero.symm hW.isGeneralizedMorse hW.isProperMap (bddAbove_Iic (a := H.c₁))
    (fun v hv hvc ↦ hreg₁ v hv (hc''c₁.trans_lt (not_le.1 hvc)))
    fun v hv hvc ↦ H.isRegularValue_ft (hreg₁ v hv (hc''c₁.trans_lt (not_le.1 hvc)) 1)
      fun h ↦ hvc h.2
  -- Above `c₁`, the first homotopy fixes everything, and the induction scales the form.
  have habove (t : unitInterval) {x : M} (hx : H.c₁ ≤ f x) :
      (collaredConcat (fun _ ↦ ω) H.ωt t).val x =
          collaredConcat (fun _ ↦ (1 : ℝ)) H.κ t • ω.val x ∧
        collaredConcat X₁ H.Xt t x = X x ∧ collaredConcat F H.ft t x = f x := by
    have hx' : c' ≤ f x := by linarith
    obtain ⟨hX₁x, hFx⟩ := habove₁ 1 x hx'
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · simp only [collaredConcat_of_le ht]
      exact ⟨(one_smul _ _).symm, habove₁ _ x hx'⟩
    · simp only [collaredConcat_of_lt ht]
      have hx₁ : H.c₁ ≤ F 1 x := hFx ▸ hx
      exact ⟨H.ωt_apply_of_le _ hx₁, (H.Xt_apply_of_le _ hx₁).trans hX₁x,
        (H.ft_apply_of_le _ hx₁).trans hFx⟩
  exact ⟨{
    ωt := collaredConcat (fun _ ↦ ω) H.ωt
    Xt := collaredConcat X₁ H.Xt
    ft := collaredConcat F H.ft
    isWeinsteinHomotopy := hG
    ωt_zero := by simp
    Xt_zero := by simp [hX₁0]
    ft_zero := by simp [hF0]
    κ := collaredConcat (fun _ ↦ 1) H.κ
    c₁ := H.c₁
    contMDiff_κ := contMDiff_const.collaredConcat H.contMDiff_κ (by simp [H.κ_zero]) (by simp)
    κ_zero := by simp
    κ_pos := fun t ↦ mem_Ioi.1 (collaredConcat_mem (s := Ioi (0 : ℝ))
      (fun _ ↦ mem_Ioi.2 one_pos) (fun t ↦ mem_Ioi.2 (H.κ_pos t)) t)
    ωt_apply_of_le := fun t _ hx ↦ (habove t hx).1
    Xt_apply_of_le := fun t _ hx ↦ (habove t hx).2.1
    ft_apply_of_le := fun t _ hx ↦ (habove t hx).2.2
    criticalPoints_subset :=
      collaredConcat_mem (s := {g | criticalPoints 𝓘(ℝ, E) g ⊆ criticalPoints 𝓘(ℝ, E) f})
        hcrit₁ fun t ↦ (H.criticalPoints_subset t).trans (hcrit₁ 1)
    l₁ := H.l₁
    J' := H.J'
    O' := H.O'
    l₁_lt := H.l₁_lt
    preimage_Iio_subset := by rw [collaredConcat_one]; exact H.preimage_Iio_subset
    criticalPoints_subset_preimage_Iio := by
      rw [collaredConcat_one]; exact H.criticalPoints_subset_preimage_Iio
    isSteinStructureOn := by simpa only [collaredConcat_one] using H.isSteinStructureOn }, H.c₁_lt⟩

/-- **A Stein structure on all of `M`, with the form scaled by a constant.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold that is a Stein structure for `J` on an open set `O`,
and let `l` be a level with `{f < l} ⊆ O` such that every critical point of `f` lies in
`{f < l}`. Then for every constant `a > 0` there are an almost complex structure `J'` and a
function `g` such that `(J', a • ω, X, g)` is a Stein structure on all of `M`, `(a • ω, X, g)` is
a Weinstein structure, and `g` has the same critical points as `f`. -/
theorem exists_isSteinStructureOn_top_smul [T2Space M] (hW : IsWeinsteinStructure ω X f)
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : Opens M}
    (hS : IsSteinStructureOn J ω X f O) {l : ℝ} (hlO : f ⁻¹' Iio l ⊆ O)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l) {a : ℝ} (ha : 0 < a) :
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (g : M → ℝ),
      IsSteinStructureOn J' (a • ω) X g ⊤ ∧ IsWeinsteinStructure (a • ω) X g ∧
      criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f := by
  -- The end function, for a reparametrization that is the identity up to a level `l' < l` above
  -- every critical value and blows up at `l`, gives the case `a = 1`.
  obtain ⟨l', hl'l, hcrit'⟩ := exists_lt_criticalPoints_subset_preimage_Iio
    (hW.isGeneralizedMorse.contMDiff.of_le (by simp)) hW.isProperMap.isClosedMap hcrit
  obtain ⟨κ, hκ, hκl, -, -, hmono, -, hκt, hκc⟩ := exists_contDiffOn_Iio_tendsto_atTop hl'l
  have hgS := hW.isSteinStructureOn_top_endFunction hκ hκl hmono hκc hcrit' hS hlO
  have hgW := hW.isWeinsteinStructure_endFunction hκ hκl hmono hκc hcrit' hκt
  -- Rescaling by the constant `a` multiplies the form by `a` and keeps the field `X`.
  obtain ⟨Y, rfl⟩ : ∃ Y : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯, ⇑Y = X :=
    ⟨hW.fieldSection, hW.coe_fieldSection⟩
  set h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯ := a • 1
  have hh : ⇑h = fun _ ↦ a := funext fun x ↦ by simp [h]
  have hdh (x : M) : mvfderiv 𝓘(ℝ, E) h x = 0 := by rw [hh, mvfderiv_const]
  have hform : rescaledForm ω Y h = a • ω := by
    rw [rescaledForm_smul, rescaledForm_one hW.isSymplectic.isClosed hW.isLiouvilleVectorField]
  have hfield : rescaledField Y h = Y := by rw [hh, rescaledField_const Y ha.ne']
  have hderiv (t : ℝ) : deriv (fun s ↦ a * s) t = a := by simp
  have hWa := (hgW.rescale (h := h) (fun x ↦ by simp [hh, ha]) fun x ↦ by simp [hdh])
    |>.comp_of_tendsto_atTop (h := fun s ↦ a * s) (contDiff_const.mul contDiff_id)
      (fun t ↦ (hderiv t).symm ▸ ha) (Filter.tendsto_id.const_mul_atTop ha)
  rw [hform, hfield] at hWa
  have hSa := hgS.rescale_comp (κ := fun s ↦ a * s) isOpen_univ (mapsTo_univ _ _)
    (contDiff_const.mul contDiff_id).contDiffOn (fun t _ ↦ (hderiv t).symm ▸ ha)
    (fun t _ ↦ by simp [iteratedDeriv_succ]) (h := h) fun x _ ↦ by rw [hh, hderiv]
  rw [hform, hfield] at hSa
  -- The critical points of both functions are the zeros of the field.
  refine ⟨_, _, hSa, hWa, Set.ext fun x ↦ ?_⟩
  rw [← hWa.isGradientLike.eq_zero_iff, hW.isGradientLike.eq_zero_iff]

end IsWeinsteinStructure

namespace IsWeinsteinHomotopy

variable [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
  {Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {ft : unitInterval → M → ℝ}

/-- **Moser's step for a homotopy that only scales the form above a level.** Let
`t ↦ (ωt t, Xt t, ft t)` be a Weinstein homotopy from `(ω, X)` on a Hausdorff manifold, `f` a
proper function bounded below, `c₁` a level, and `κ : [0, 1] → ℝ` smooth and positive with
`κ 0 = 1`, such that on `{f > c₁}` the form at time `t` is `κ t • ω` and the field is `X`. Then
there is a diffeotopy `Φ` of `M`, fixing at all times every point of `{f > c₁}`, with
`Φ_t^* ((κ t)⁻¹ • ωt t) = ω` for every `t`. -/
theorem exists_diffeotopy_mpullback_inv_smul_eq (hH : IsWeinsteinHomotopy ωt Xt ft)
    (hω : ωt 0 = ω) (hX : Xt 0 = X) {f : M → ℝ} (hf : IsProperMap f) (hfb : BddBelow (range f))
    (c₁ : ℝ) {κ : unitInterval → ℝ} (hκ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) κ) (hκ0 : κ 0 = 1)
    (hκpos : ∀ t, 0 < κ t) (hωt : ∀ t x, c₁ < f x → (ωt t).val x = κ t • ω.val x)
    (hXt : ∀ t x, c₁ < f x → Xt t x = X x) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M, (∀ t x, c₁ < f x → Φ (t, x) = x) ∧
      ∀ t, SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff
        ((κ t)⁻¹ • ωt t) = ω := by
  subst hω hX
  -- The fields as smooth sections `Y t`, and the primitives
  -- `β t = (κ t)⁻¹ • ι_{Xt t} ωt t - ι_X ω`.
  set Y := hH.fieldSection with hY
  set β : unitInterval → SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
    fun t ↦ (κ t)⁻¹ • (ωt t).interiorₗ (Y t) - (ωt 0).interiorₗ (Y 0) with hβ
  have hβs : IsSmoothFamily (𝓡∂ 1) β :=
    ((hH.isSmoothFamily.interiorₗ hH.contMDiff_fieldSection).fun_smul
      (hκ.inv₀ fun t ↦ (hκpos t).ne')).sub (isSmoothFamily_const _)
  have hd (t : unitInterval) : mextDerivₗ 𝓘(ℝ, E) 1 ((ωt t).interiorₗ (Y t)) = ωt t :=
    hH.mextDerivₗ_interiorₗ_fieldSection t
  have hdβ (t : unitInterval) : mextDeriv (β t).val = ((κ t)⁻¹ • ωt t - (κ 0)⁻¹ • ωt 0).val := by
    rw [← SmoothForm.mextDerivₗ_eq_iff, map_sub, map_smul, hd, hd, hκ0, inv_one, one_smul]
  -- The primitives vanish on `{f > c₁}`, so off the compact sublevel `{f ≤ c₁}`.
  have hK : IsCompact (f ⁻¹' Iic c₁) := hf.isCompact_preimage_Iic hfb c₁
  have hβK (t : unitInterval) (x : M) (hx : x ∉ f ⁻¹' Iic c₁) : (β t).val x = 0 := by
    have hx : c₁ < f x := by simpa using hx
    ext v
    rw [hβ, hY]
    simp [RoughForm.interior_apply, hωt t x hx, hXt t x hx, (hκpos t).ne']
  obtain ⟨Φ, hΦK, hΦ⟩ := SmoothTwoForm.exists_diffeotopy_mpullback_eq_of_isSmoothFamily
    (τ := fun t ↦ (κ t)⁻¹ • ωt t)
    (fun t ↦ (hH.isWeinsteinStructure t).isSymplectic.smul _ (inv_ne_zero (hκpos t).ne')) hβs
    hdβ hK hβK
  refine ⟨Φ, fun t x hx ↦ hΦK t x (by simpa using hx), fun t ↦ ?_⟩
  rw [hΦ t, hκ0, inv_one, one_smul]

end IsWeinsteinHomotopy

/-- **A Stein structure with the form fixed, with how it is built.** For a two-form `ω`, a vector
field `X` and a function `f` on `M`, this bundles:
* a `SymplecticGeometry.SteinScalingHomotopy` `t ↦ (ωt t, Xt t, ft t)` from `(ω, X, f)`, with
  factor `κ` and level `c₀` (its field `c₁`);
* an almost complex structure `J₁` and a function `g` such that `(J₁, (κ 1)⁻¹ • ωt 1, Xt 1, g)` is
  a Stein structure on all of `M`, `((κ 1)⁻¹ • ωt 1, Xt 1, g)` is a Weinstein structure, and `g`
  has the critical points of `ft 1`;
* a diffeotopy `Φ` fixing at all times every point of `{f > c₀}`, with
  `Φ_t^* ((κ t)⁻¹ • ωt t) = ω` for every `t`;
* an almost complex structure `J`, a vector field `X'`, a function `φ` and a level `c₁ > c₀` such
  that `(J, ω, X', φ)` is a Stein structure on all of `M`, `(ω, X', φ)` is a Weinstein structure,
  `X' = X` on `{f ≥ c₁}`, every critical point of `φ` lies in `{f < c₁}`, `φ` has finitely many
  critical points if `f` does, and `X'` and `φ` are the pullbacks of `Xt 1` and `g` by `Φ_1`.

It is what
`SymplecticGeometry.IsWeinsteinStructure.exists_isSteinStructureOn_top_of_criticalPoints_subset`
gives. -/
@[ext]
structure FixedFormSteinStructure (ω : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) where
  /-- The homotopy to a structure that is Stein around its critical points. -/
  homotopy : SteinScalingHomotopy ω X f
  /-- The almost complex structure of the Stein structure at the end, with the form divided. -/
  J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The function of the Stein structure at the end, with the form divided. -/
  g : M → ℝ
  /-- The end, with the form divided by `κ 1` and the function `g`, is Stein on all of `M`. -/
  isSteinStructureOn_end :
    IsSteinStructureOn J₁ ((homotopy.κ 1)⁻¹ • homotopy.ωt 1) (homotopy.Xt 1) g ⊤
  /-- The end, with the form divided by `κ 1` and the function `g`, is a Weinstein structure. -/
  isWeinsteinStructure_end :
    IsWeinsteinStructure ((homotopy.κ 1)⁻¹ • homotopy.ωt 1) (homotopy.Xt 1) g
  /-- The function `g` has the critical points of the end. -/
  criticalPoints_g : criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) (homotopy.ft 1)
  /-- Moser's diffeotopy. -/
  Φ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M
  /-- The diffeotopy fixes every point above the level of the homotopy. -/
  Φ_apply_of_lt (t : unitInterval) {x : M} (hx : homotopy.c₁ < f x) : Φ (t, x) = x
  /-- The diffeotopy pulls the divided forms back to `ω`. -/
  mpullback_timeSlice (t : unitInterval) :
    SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff
      ((homotopy.κ t)⁻¹ • homotopy.ωt t) = ω
  /-- The almost complex structure of the Stein structure with the form `ω`. -/
  J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M
  /-- The field of the Stein structure with the form `ω`. -/
  X' : (x : M) → TangentSpace 𝓘(ℝ, E) x
  /-- The function of the Stein structure with the form `ω`. -/
  φ : M → ℝ
  /-- The level above which the field is `X`. -/
  c₁ : ℝ
  /-- The level of the homotopy lies below `c₁`. -/
  homotopy_c₁_lt : homotopy.c₁ < c₁
  /-- `(J, ω, X', φ)` is a Stein structure on all of `M`. -/
  isSteinStructureOn : IsSteinStructureOn J ω X' φ ⊤
  /-- `(ω, X', φ)` is a Weinstein structure. -/
  isWeinsteinStructure : IsWeinsteinStructure ω X' φ
  /-- The field is `X` above `c₁`. -/
  X'_apply_of_le {x : M} (hx : c₁ ≤ f x) : X' x = X x
  /-- Every critical point of `φ` lies below `c₁`. -/
  criticalPoints_subset : criticalPoints 𝓘(ℝ, E) φ ⊆ f ⁻¹' Iio c₁
  /-- The function `φ` has finitely many critical points if `f` does. -/
  finite_criticalPoints :
    (criticalPoints 𝓘(ℝ, E) f).Finite → (criticalPoints 𝓘(ℝ, E) φ).Finite
  /-- The field is the pullback of the field at the end of the homotopy by `Φ_1`. -/
  X'_eq : X' = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice 1) (homotopy.Xt 1)
  /-- The function is the pullback of `g` by `Φ_1`. -/
  φ_eq : φ = g ∘ Φ.timeSlice 1

namespace IsWeinsteinStructure

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **A Stein structure on all of `M` with the form fixed.** Let `(ω, X, f)` be a Weinstein
structure on a Hausdorff manifold all of whose critical points lie in `{f < c}`. Then there are an
almost complex structure `J`, a vector field `X'`, a function `φ` and a level `c₁ < c` such that
`(J, ω, X', φ)` is a Stein structure on all of `M`, `(ω, X', φ)` is a Weinstein structure,
`X' = X` on `{f ≥ c₁}`, every critical point of `φ` lies in `{f < c₁}`, and `φ` has finitely many
critical points if `f` does.

The statement bundles these, with how they are built, as a
`SymplecticGeometry.FixedFormSteinStructure` whose level `c₁` lies below `c`: the homotopy of
`exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset` with a level `c₀ < c₁`,
the Stein structure `(J₁, (κ 1)⁻¹ • ωt 1, Xt 1, g)` at its end, and Moser's diffeotopy `Φ`, fixing
`{f > c₀}`, such that `X'` and `φ` are the pullbacks of `Xt 1` and `g` by `Φ_1`. -/
theorem exists_isSteinStructureOn_top_of_criticalPoints_subset
    [T2Space M] (hW : IsWeinsteinStructure ω X f) {c : ℝ}
    (hc : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio c) :
    ∃ S : FixedFormSteinStructure ω X f, S.c₁ < c := by
  -- A homotopy to a structure that is Stein around its critical points, scaling `ω` above `c₀`.
  obtain ⟨H, hc₀c⟩ := hW.exists_isWeinsteinHomotopy_isSteinStructureOn_of_criticalPoints_subset hc
  -- Its end, with the form divided by `κ 1`, is Stein on all of `M`.
  obtain ⟨J₁, g, hgS, hgW, hgcrit⟩ := (H.isWeinsteinStructure 1).exists_isSteinStructureOn_top_smul
    H.isSteinStructureOn H.preimage_Iio_subset H.criticalPoints_subset_preimage_Iio
    (inv_pos.2 (H.κ_pos 1))
  -- Moser's diffeotopy, fixing `{f > c₀}`, brings that form back to `ω`.
  obtain ⟨Φ, hΦfix, hΦ⟩ := H.isWeinsteinHomotopy.exists_diffeotopy_mpullback_inv_smul_eq
    H.ωt_zero H.Xt_zero hW.isProperMap hW.bddBelow H.c₁ H.contMDiff_κ H.κ_zero H.κ_pos
    (fun t _ hx ↦ H.ωt_apply_of_le t hx.le) fun t _ hx ↦ H.Xt_apply_of_le t hx.le
  set ψ := Φ.timeSlice 1
  have hSψ := hgS.pullback ψ.isLocalDiffeomorph
  rw [map_top] at hSψ
  have hWψ := hgW.pullback ψ
  rw [hΦ 1] at hSψ hWψ
  have hfix (x : M) (hx : H.c₁ < f x) : ψ =ᶠ[𝓝 x] id :=
    (hW.isProperMap.continuous.continuousAt.eventually_const_lt hx).mono
      fun y hy ↦ (Φ.timeSlice_apply 1 y).trans (hΦfix 1 y hy)
  -- The critical points of `g ∘ ψ` are the preimages of those of `ft 1`, which lie below `l₁`.
  have hcritψ : criticalPoints 𝓘(ℝ, E) (g ∘ ψ) = ψ ⁻¹' criticalPoints 𝓘(ℝ, E) (H.ft 1) := by
    rw [ψ.isLocalDiffeomorph.criticalPoints_comp (by simp), hgcrit]
  have hcritc₀ : criticalPoints 𝓘(ℝ, E) (g ∘ ψ) ⊆ f ⁻¹' Iic H.c₁ := fun x hx ↦ by
    by_contra h
    have h : H.c₁ < f x := not_le.1 h
    rw [hcritψ, mem_preimage, (hfix x h).eq_of_nhds] at hx
    have hl := H.criticalPoints_subset_preimage_Iio hx
    rw [mem_preimage, id_eq, H.ft_apply_of_le 1 h.le] at hl
    exact (H.l₁_lt.trans h).not_gt (mem_Iio.1 hl)
  have hc₁c : (H.c₁ + c) / 2 < c := by linarith
  refine ⟨{
    homotopy := H
    J₁ := J₁
    g := g
    isSteinStructureOn_end := hgS
    isWeinsteinStructure_end := hgW
    criticalPoints_g := hgcrit
    Φ := Φ
    Φ_apply_of_lt := fun t x hx ↦ hΦfix t x hx
    mpullback_timeSlice := hΦ
    J := _
    X' := _
    φ := _
    c₁ := (H.c₁ + c) / 2
    homotopy_c₁_lt := by linarith
    isSteinStructureOn := hSψ
    isWeinsteinStructure := hWψ
    X'_apply_of_le := fun {x} hx ↦ ?_
    criticalPoints_subset := fun x hx ↦ ?_
    finite_criticalPoints := fun hfin ↦ ?_
    X'_eq := rfl
    φ_eq := rfl }, hc₁c⟩
  · rw [VectorField.mpullback_apply_eq_self_of_eventuallyEq_id (hfix x (by linarith)),
      H.Xt_apply_of_le 1 (by linarith)]
  · have := mem_Iic.1 (hcritc₀ hx)
    exact mem_Iio.2 (by linarith)
  · rw [hcritψ]
    exact (hfin.subset (H.criticalPoints_subset 1)).preimage ψ.injective.injOn

end IsWeinsteinStructure

end SymplecticGeometry

end
