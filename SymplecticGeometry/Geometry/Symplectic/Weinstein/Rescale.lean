/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Rescale
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import SymplecticGeometry.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Rescaling the Liouville form of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure and `h` a smooth positive function with `dh(X) ≥ 0`.
Replacing the primitive `λ = ι_X ω` by `h λ` gives the form `d(h λ)`
(`SymplecticGeometry.rescaledForm`) with the Liouville field `(h / (h + dh(X))) X`
(`SymplecticGeometry.rescaledField`). This file shows that, with the same function `f`, they form
a Weinstein structure again, joined to `(ω, X, f)` by a Weinstein homotopy that keeps `f` fixed.

The file also moves the function with the form and the field fixed: for a smooth `κ : ℝ → ℝ`
with positive derivative that tends to infinity at infinity, the functions
`(1 - s) • f + s • (κ ∘ f)` join `f` to `κ ∘ f` by a Weinstein homotopy. Together with a
rescaling by `exp ∘ f`, which gives the form and the field of the Stein structure of `exp ∘ f`
when `f` is a Stein function, this lets a construction end at the function `exp ∘ f`.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.rescale`: `(d(h λ), (h / (h + dh(X))) X, f)` is a
  Weinstein structure.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_rescale`: rescaling by
  `1 - t + t h`, `t ∈ [0, 1]`, is a Weinstein homotopy with the function `f` at every time. Its
  forms are `(1 - t) ω + t d(h λ)`; it starts at `(ω, X, f)` and ends at the rescaled structure.
* `SymplecticGeometry.IsWeinsteinStructure.areWeinsteinHomotopic_rescale`: the two structures are
  Weinstein homotopic.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp_of_tendsto`: the homotopy
  from `f` to `κ ∘ f`, with the form and the field fixed, for an unbounded `κ`; the moved levels
  `(1 - s) v k + s κ (v k)` of regular values `v k` of `f` are a regular barrier of it.

## Implementation notes

The rescaled field is `X` times the smooth function `h / (h + dh(X))`, which takes values in
`(0, 1]` when `h > 0` and `dh(X) ≥ 0`. So it is complete by
`TauCeti.IsCompleteVectorField.smul_of_pos_of_le`, and gradient-like for `f` by
`IsGradientLike.smul`. The rescaled form is symplectic and the rescaled field is
Liouville for it by `SymplecticGeometry.isSymplectic_rescaledForm` and
`SymplecticGeometry.isLiouvilleVectorField_rescaledField`. The field and the function `h` are
bundled smooth objects, as `SymplecticGeometry.rescaledForm` asks; a Weinstein structure whose
field is smooth gives such a bundled field.

In the homotopy, the function at time `t` is `(1 - t) • 1 + t • h`, whose derivative is
`t • dh`; it is positive with nonnegative derivative along `X`, so each member is a rescaled
structure. The forms are affine in `t` by
`SymplecticGeometry.rescaledForm_one_sub_smul_one_add_smul`, hence a smooth family. The function
is `f` at every time, so every regular barrier of the constant family `fun _ ↦ f`, such as the one
that `SymplecticGeometry.IsWeinsteinHomotopy.refl` provides, is a regular barrier of the
homotopy, and homotopies of this kind glue by `SymplecticGeometry.IsWeinsteinHomotopy.trans` at
any such barrier.

For the reparametrization, each `h s = (1 - s) • id + s • κ` is smooth with positive derivative
(`deriv_mul_add_one_sub_mul_pos`) and lies above `min id κ`, so it tends to infinity, and
`h s ∘ f` is proper (`IsProperMap.comp_of_tendsto_atTop`) and bounded below; so
`SymplecticGeometry.IsWeinsteinStructure.comp` makes `(ω, X, h s ∘ f)` a Weinstein structure.
The levels `h s (v k)` increase strictly with `k`, tend to infinity uniformly in `s`, and are
regular values of `h s ∘ f` (`TauCeti.IsRegularValue.scalar_comp`). The case of a `κ` equal to
the identity off a bounded interval, with the function fixed off a compact set, is
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp`, whose homotopy is taken from
here. Both the homotopy `(1 - s) u + s eᵘ`, a convex combination of the identity and a
reparametrization, and its use at the end of the construction of a Stein structure, moving the
function from `φ` to `exp ∘ φ`, follow the maintainer's addendum to the proposal on issue #14209
of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.1 (i), Remark 12.2 (a) and Corollary 12.3 (i): rescaling the Liouville form of a
  Weinstein structure by a positive function that does not decrease along the Liouville field.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16: the exponential reparametrization of a Stein function.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]


namespace IsWeinsteinStructure

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯}
  {f : M → ℝ} {h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯}

/-- **Rescaling the Liouville form of a Weinstein structure.** If `(ω, X, f)` is a Weinstein
structure and `h` is a smooth positive function with `dh(X) ≥ 0`, then the form `d(h ι_X ω)` and
the field `(h / (h + dh(X))) X` form a Weinstein structure with the same function `f`. -/
theorem rescale [T2Space M] (hW : IsWeinsteinStructure ω X f) (hpos : ∀ x, 0 < h x)
    (hX : ∀ x, 0 ≤ mvfderiv 𝓘(ℝ, E) h x (X x)) :
    IsWeinsteinStructure (rescaledForm ω X h) (rescaledField X h) f := by
  have hden (x : M) : 0 < h x + mvfderiv 𝓘(ℝ, E) h x (X x) := by
    linarith [hpos x, hX x]
  have hne (x : M) : h x + mvfderiv 𝓘(ℝ, E) h x (X x) ≠ 0 := (hden x).ne'
  -- The factor `a = h / (h + dh(X))` is smooth, with values in `(0, 1]`.
  have ha : Continuous fun x ↦ h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) :=
    (contMDiff_div_self_add_mvfderiv hne).continuous
  have ha₀ (x : M) : 0 < h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) := div_pos (hpos x) (hden x)
  have ha₁ (x : M) : h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) ≤ 1 :=
    (div_le_one (hden x)).2 (by linarith [hX x])
  have hY : rescaledField X h = fun x ↦ (h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x))) • X x :=
    rescaledField_def X h
  exact
    { isSymplectic := isSymplectic_rescaledForm hW.isSymplectic hW.isLiouvilleVectorField
        (fun x ↦ (hpos x).ne') hne
      contMDiff_field := contMDiff_rescaledField hne
      isLiouvilleVectorField := isLiouvilleVectorField_rescaledField hW.isSymplectic.isClosed
        hW.isLiouvilleVectorField hne
      isCompleteVectorField := hY ▸ hW.isCompleteVectorField.smul_of_pos_of_le
        (hW.contMDiff_field.of_le (by simp)) ha ha₀ ha₁
      isProperMap := hW.isProperMap
      bddBelow := hW.bddBelow
      isGeneralizedMorse := hW.isGeneralizedMorse
      isGradientLike := hY ▸ hW.isGradientLike.smul ha ha₀ }

/-- **Rescaling the Liouville form is a Weinstein homotopy.** If `(ω, X, f)` is a Weinstein
structure and `h` is a smooth positive function with `dh(X) ≥ 0`, then rescaling by
`(1 - t) • 1 + t • h` gives a Weinstein homotopy, with forms `(1 - t) • ω + t • d(h ι_X ω)` and
the function `f` at every time `t ∈ [0, 1]`. It starts at `(ω, X, f)`
(`SymplecticGeometry.rescaledField_one`) and ends at the structure of
`SymplecticGeometry.IsWeinsteinStructure.rescale`. -/
theorem isWeinsteinHomotopy_rescale [T2Space M] (hW : IsWeinsteinStructure ω X f)
    (hpos : ∀ x, 0 < h x) (hX : ∀ x, 0 ≤ mvfderiv 𝓘(ℝ, E) h x (X x)) :
    IsWeinsteinHomotopy (fun t ↦ (1 - (t : ℝ)) • ω + (t : ℝ) • rescaledForm ω X h)
      (fun t ↦ rescaledField X ((1 - (t : ℝ)) • 1 + (t : ℝ) • h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯))
      (fun _ ↦ f) := by
  -- The interpolating function at time `t`, its values and its derivative along `X`.
  let g (t : ℝ) : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯ := (1 - t) • 1 + t • h
  have hgx (t : ℝ) (x : M) : g t x = 1 - t + t * h x := by simp [g]
  have hdg (t : ℝ) (x : M) :
      mvfderiv 𝓘(ℝ, E) (g t) x (X x) = t * mvfderiv 𝓘(ℝ, E) h x (X x) := by
    -- The derivative is linear on smooth functions, and vanishes on constants.
    rw [← ContMDiffMap.mvfderivCLM_apply (n := (⊤ : ℕ∞)) (by simp), map_add, map_smul, map_smul,
      ContMDiffMap.mvfderivCLM_apply, ContMDiffMap.mvfderivCLM_apply, ContMDiffMap.coe_one,
      Pi.one_def, mvfderiv_const, smul_zero, zero_add,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hgpos (t : unitInterval) (x : M) : 0 < g t x := by
    rw [hgx]
    rcases eq_or_lt_of_le (unitInterval.le_one t) with ht | ht
    · rw [ht]; linarith [hpos x]
    · nlinarith [hpos x, (unitInterval.nonneg t)]
  have hdgX (t : unitInterval) (x : M) : 0 ≤ mvfderiv 𝓘(ℝ, E) (g t) x (X x) := by
    rw [hdg]; exact mul_nonneg (unitInterval.nonneg t) (hX x)
  have hT : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ (t : ℝ) :=
    contMDiff_subtypeVal_Icc
  -- The field at `(t, x)` is `X x` times a smooth function of `(t, x)`.
  have hmul : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
      (1 - (p.1 : ℝ) + p.1 * h p.2) /
        (1 - (p.1 : ℝ) + p.1 * h p.2 + p.1 * mvfderiv 𝓘(ℝ, E) h p.2 (X p.2)) := by
    have h₁ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
        (p.1 : ℝ) := hT.comp contMDiff_fst
    have h₂ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
        h p.2 := h.contMDiff.comp contMDiff_snd
    have h₃ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
        mvfderiv 𝓘(ℝ, E) h p.2 (X p.2) :=
      ((h.contMDiff.contMDiff_mvfderiv_apply (by simp)).comp X.contMDiff).comp contMDiff_snd
    refine (contMDiff_const.sub h₁ |>.add (h₁.mul h₂)).div₀
      ((contMDiff_const.sub h₁ |>.add (h₁.mul h₂)).add (h₁.mul h₃)) fun p ↦ ?_
    have h₄ := hgpos p.1 p.2
    have h₅ := hdgX p.1 p.2
    rw [hgx] at h₄
    rw [hdg] at h₅
    exact (add_pos_of_pos_of_nonneg h₄ h₅).ne'
  refine ⟨((isSmoothFamily_const ω).fun_smul (contMDiff_const.sub hT)).add
      ((isSmoothFamily_const _).fun_smul hT), ?_,
    hW.isGeneralizedMorse.contMDiff.comp contMDiff_snd, fun t ↦ ?_,
    (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier⟩
  · refine (hmul.smul_totalSpace (hW.contMDiff_field.comp contMDiff_snd)).congr fun p ↦ ?_
    -- Both sides are `X p.2` times the factor, written through `g` on the left.
    rw [rescaledField_apply, ← hgx, ← hdg]
    rfl
  · rw [← rescaledForm_one_sub_smul_one_add_smul hW.isSymplectic.isClosed
      hW.isLiouvilleVectorField]
    exact hW.rescale (hgpos t) (hdgX t)

/-- A Weinstein structure `(ω, X, f)` is Weinstein homotopic to its rescaling
`(d(h ι_X ω), (h / (h + dh(X))) X, f)` by a smooth positive function `h` with `dh(X) ≥ 0`. -/
theorem areWeinsteinHomotopic_rescale [T2Space M] (hW : IsWeinsteinStructure ω X f)
    (hpos : ∀ x, 0 < h x) (hX : ∀ x, 0 ≤ mvfderiv 𝓘(ℝ, E) h x (X x)) :
    AreWeinsteinHomotopic ω X f (rescaledForm ω X h) (rescaledField X h) f := by
  have := (hW.isWeinsteinHomotopy_rescale hpos hX).areWeinsteinHomotopic
  simpa using this


section Reparametrize

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **Reparametrizing the function of a Weinstein structure by an unbounded map.** Let
`(ω, X, f)` be a Weinstein structure and `κ : ℝ → ℝ` smooth with positive derivative and
`κ y → ∞` as `y → ∞`. Then the functions `F s = (1 - s) • f + s • (κ ∘ f)`, `s ∈ [0, 1]`, which
join `f` to `κ ∘ f`, form a Weinstein homotopy `(ω, X, F s)` with the form and the field fixed.
Moreover, for every strictly increasing sequence `v` of regular values of `f` that tends to
infinity, the moved levels `(1 - s) v k + s κ (v k)` form a regular barrier of `F`. -/
theorem isWeinsteinHomotopy_comp_of_tendsto (hW : IsWeinsteinStructure ω X f) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκ' : ∀ y, 0 < deriv κ y)
    (hκt : Tendsto κ atTop atTop) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X)
        (fun (s : unitInterval) x ↦ (1 - s) * f x + s * κ (f x)) ∧
      ∀ v : ℕ → ℝ, StrictMono v → Tendsto v atTop atTop →
        (∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (v k)) →
        IsRegularBarrier E (fun (s : unitInterval) x ↦ (1 - s) * f x + s * κ (f x))
          fun k s ↦ (1 - s) * v k + s * κ (v k) := by
  have hf := hW.isGeneralizedMorse.contMDiff
  -- The reparametrizations `h s = (1 - s) • id + s • κ`, smooth with positive derivative.
  set h : unitInterval → ℝ → ℝ := fun s y ↦ (1 - s) * y + s * κ y with hh
  have hhs (s : unitInterval) : ContDiff ℝ (⊤ : ℕ∞) (h s) :=
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hκ)
  have hderiv (s : unitInterval) (y : ℝ) : 0 < deriv (h s) y := by
    have : h s = fun y ↦ s * κ y + (1 - s) * y := funext fun y ↦ by simp only [hh]; ring
    rw [this]
    exact deriv_mul_add_one_sub_mul_pos (hκ' y) (by simp) (unitInterval.nonneg s)
      (unitInterval.le_one s)
  have hmono (s : unitInterval) : StrictMono (h s) := strictMono_of_deriv_pos (hderiv s)
  -- `h s` lies above `min id κ`, so it tends to infinity, uniformly in `s`.
  have hmin (s : unitInterval) (y : ℝ) : min y (κ y) ≤ h s y := by
    have := unitInterval.nonneg s
    have := unitInterval.le_one s
    simp only [hh]
    nlinarith [min_le_left y (κ y), min_le_right y (κ y)]
  have htmin : Tendsto (fun y ↦ min y (κ y)) atTop atTop := tendsto_atTop.2 fun b ↦
    ((eventually_ge_atTop b).and (hκt.eventually_ge_atTop b)).mono fun _ hy ↦ le_min hy.1 hy.2
  have hWs (s : unitInterval) : IsWeinsteinStructure ω X (h s ∘ f) :=
    hW.comp (hhs s) (fun x ↦ hderiv s (f x))
      (hW.isProperMap.comp_of_tendsto_atTop hW.bddBelow (hhs s).continuous
        (tendsto_atTop_mono (hmin s) htmin))
      (hW.bddBelow.range_comp_left (hmono s).monotone)
  have hT : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ (t : ℝ) :=
    contMDiff_subtypeVal_Icc
  have hFs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ h q.1 (f q.2)) := by
    have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun q : unitInterval × M ↦ (q.1 : ℝ) :=
      hT.comp contMDiff_fst
    have hfx : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun q : unitInterval × M ↦ f q.2 :=
      hf.comp contMDiff_snd
    exact ((contMDiff_const.sub ht).mul hfx).add (ht.mul (hκ.contMDiff.comp hfx))
  -- The moved levels `h s (v k)` of regular values `v k` of `f` are a regular barrier.
  have hbar (v : ℕ → ℝ) (hv : StrictMono v) (hvt : Tendsto v atTop atTop)
      (hvr : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (v k)) :
      IsRegularBarrier E (fun s ↦ h s ∘ f) fun k s ↦ h s (v k) :=
    { contMDiff := fun _ ↦
        ((contMDiff_const.sub hT).mul contMDiff_const).add (hT.mul contMDiff_const)
      strictMono := fun s ↦ (hmono s).comp hv
      eventually_le := fun C ↦ by
        filter_upwards [(htmin.comp hvt).eventually_ge_atTop C] with k hk s
        exact hk.trans (hmin s (v k))
      isRegularValue := fun k s ↦
        (hvr k).scalar_comp (hf.mdifferentiable (by simp)) (hmono s).injective
          fun x ↦ (hderiv s (f x)).ne' }
  obtain ⟨v, hv, hvt, -, hvr⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_gt hW.isProperMap 0
  exact ⟨⟨isSmoothFamily_const ω, hW.contMDiff_field.comp contMDiff_snd, hFs, hWs,
    ⟨_, hbar v hv hvt hvr⟩⟩, hbar⟩

end Reparametrize

end IsWeinsteinStructure

end SymplecticGeometry

end
