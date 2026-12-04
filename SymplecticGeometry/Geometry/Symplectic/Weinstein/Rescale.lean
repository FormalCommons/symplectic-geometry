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
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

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
In the same way it joins two functions `f` and `g` of Weinstein structures with the same form and
field by the straight line `(1 - s) • f + s • g`, when they agree on a sublevel `{f ≤ l}` and
every critical point of `f` lies in `{f < l}`.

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
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_one_sub_mul_add_mul`: the
  straight-line homotopy from `f` to `g`, with the form and the field fixed, when `f = g` on
  `{f ≤ l}` and `f` has no critical point outside `{f < l}`; every strictly increasing sequence
  tending to infinity whose terms exceed `l` is a time-independent regular barrier of it.
  `SymplecticGeometry.exists_mem_nhdsSet_forall_one_sub_mul_add_mul_eq` and
  `SymplecticGeometry.mapsTo_one_sub_mul_add_mul_preimage_Ioi` say that its functions equal `f`
  near `{f ≤ a}` for `a < l`, and map `{f > a}` into `(a, ∞)` when `g > l` wherever `f > l`.
* `SymplecticGeometry.isWeinsteinStructure_rescale_of_isCompleteVectorField`: the rescaling of a
  triple with every property of a Weinstein structure but completeness, when the rescaled field is
  complete; both results below and `rescale` are cases of it.
* `SymplecticGeometry.IsWeinsteinStructure.of_rescale_exp_comp`: for such a triple `(ω, X, f)`,
  rescaling by `exp ∘ f` gives a Weinstein structure, with no completeness of `X` assumed.
* `SymplecticGeometry.IsWeinsteinHomotopy.rescale_exp_comp`: rescaling each member of a Weinstein
  homotopy by `exp ∘ f_t` gives a Weinstein homotopy with the same functions, hence the same
  regular barriers.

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
`SymplecticGeometry.IsWeinsteinStructure.comp_of_tendsto_atTop` makes `(ω, X, h s ∘ f)` a
Weinstein structure.
The levels `h s (v k)` increase strictly with `k`, tend to infinity uniformly in `s`, and are
regular values of `h s ∘ f` (`TauCeti.IsRegularValue.scalar_comp`). The case of a `κ` equal to
the identity off a bounded interval, with the function fixed off a compact set, is
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_comp`, whose homotopy is taken from
here. Both the homotopy `(1 - s) u + s eᵘ`, a convex combination of the identity and a
reparametrization, and its use at the end of the construction of a Stein structure, moving the
function from `φ` to `exp ∘ φ`, follow the maintainer's addendum to the proposal on issue #14209
of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.

For the straight line from `f` to `g`, `X` is gradient-like for each member by
`SymplecticGeometry.IsGradientLike.one_sub_smul_add_smul`, so every member has the critical points
of `f`, the zeros of `X` (`SymplecticGeometry.IsGradientLike.eq_zero_iff`). These lie in the open
set `{f < l}`, where every member equals `f`, so each member is generalized Morse by
`SymplecticGeometry.IsGeneralizedMorse.of_forall_eventuallyEq`, and takes no value above `l` at a
critical point. Each member lies above `min f g` (`Convex.min_le_combo`), which is proper
(`IsProperMap.min`), hence is bounded below and proper (`IsProperMap.of_le`). The joint smoothness
in `(s, x)` is proved as for the reparametrization.

For `h = exp ∘ f` the rescaled field is `(1 + df(X))⁻¹ X`, complete by
`SymplecticGeometry.isCompleteVectorField_rescaledField_exp_comp` since `f` is proper. In a
homotopy, the factor `(1 + df_t(X_t))⁻¹` is jointly smooth by Tau Ceti's
`ContMDiff.contMDiff_totalSpaceMk_mvfderiv_uncurry`, and the forms are a smooth family since
contraction, multiplication by a jointly smooth function and the exterior derivative preserve
smooth families (`SymplecticGeometry.IsSmoothFamily.interiorₗ`,
`SymplecticGeometry.IsSmoothFamily.funSMul_family`, `SymplecticGeometry.IsSmoothFamily.mextDeriv`).
The plan of this rescaling follows the same addendum.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.1 (i), Remark 12.2 (a) and Corollary 12.3 (i): rescaling the Liouville form of a
  Weinstein structure by a positive function that does not decrease along the Liouville field.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16: the exponential reparametrization of a Stein function, which also makes the
  Liouville field complete.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]


variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯}
  {f : M → ℝ} {h : C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯}

/-- **Rescaling a Weinstein structure, given completeness of the rescaled field.** Let `ω` be
symplectic, `X` a Liouville field of `ω`, and `f` a proper generalized Morse function, bounded
below, for which `X` is gradient-like. Let `h` be a smooth positive function with `dh(X) ≥ 0`
such that the field `(h / (h + dh(X))) X` is complete. Then that field, the form `d(h ι_X ω)` and
`f` form a Weinstein structure. The field `X` itself need not be complete. -/
theorem isWeinsteinStructure_rescale_of_isCompleteVectorField [T2Space M] (hω : ω.IsSymplectic)
    (hL : IsLiouvilleVectorField ω.val X) (hp : IsProperMap f) (hb : BddBelow (Set.range f))
    (hm : IsGeneralizedMorse E f) (hg : IsGradientLike f X) (hpos : ∀ x, 0 < h x)
    (hX : ∀ x, 0 ≤ mvfderiv 𝓘(ℝ, E) h x (X x)) (hc : IsCompleteVectorField (rescaledField X h)) :
    IsWeinsteinStructure (rescaledForm ω X h) (rescaledField X h) f := by
  have hden (x : M) : 0 < h x + mvfderiv 𝓘(ℝ, E) h x (X x) := by
    linarith [hpos x, hX x]
  have hne (x : M) : h x + mvfderiv 𝓘(ℝ, E) h x (X x) ≠ 0 := (hden x).ne'
  -- The factor `a = h / (h + dh(X))` is continuous and positive.
  have ha : Continuous fun x ↦ h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) :=
    (contMDiff_div_self_add_mvfderiv hne).continuous
  have ha₀ (x : M) : 0 < h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) := div_pos (hpos x) (hden x)
  exact
    { isSymplectic := isSymplectic_rescaledForm hω hL (fun x ↦ (hpos x).ne') hne
      contMDiff_field := contMDiff_rescaledField hne
      isLiouvilleVectorField := isLiouvilleVectorField_rescaledField hω.isClosed hL hne
      isCompleteVectorField := hc
      isProperMap := hp
      bddBelow := hb
      isGeneralizedMorse := hm
      isGradientLike := rescaledField_def X h ▸ hg.smul ha ha₀ }

namespace IsWeinsteinStructure

/-- **Rescaling the Liouville form of a Weinstein structure.** If `(ω, X, f)` is a Weinstein
structure and `h` is a smooth positive function with `dh(X) ≥ 0`, then the form `d(h ι_X ω)` and
the field `(h / (h + dh(X))) X` form a Weinstein structure with the same function `f`. -/
theorem rescale [T2Space M] (hW : IsWeinsteinStructure ω X f) (hpos : ∀ x, 0 < h x)
    (hX : ∀ x, 0 ≤ mvfderiv 𝓘(ℝ, E) h x (X x)) :
    IsWeinsteinStructure (rescaledForm ω X h) (rescaledField X h) f := by
  have hden (x : M) : 0 < h x + mvfderiv 𝓘(ℝ, E) h x (X x) := by
    linarith [hpos x, hX x]
  -- The factor `a = h / (h + dh(X))` is smooth, with values in `(0, 1]`.
  have ha : Continuous fun x ↦ h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) :=
    (contMDiff_div_self_add_mvfderiv fun x ↦ (hden x).ne').continuous
  have ha₀ (x : M) : 0 < h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) := div_pos (hpos x) (hden x)
  have ha₁ (x : M) : h x / (h x + mvfderiv 𝓘(ℝ, E) h x (X x)) ≤ 1 :=
    (div_le_one (hden x)).2 (by linarith [hX x])
  exact isWeinsteinStructure_rescale_of_isCompleteVectorField hW.isSymplectic
    hW.isLiouvilleVectorField hW.isProperMap hW.bddBelow hW.isGeneralizedMorse hW.isGradientLike
    hpos hX (rescaledField_def X h ▸ hW.isCompleteVectorField.smul_of_pos_of_le
      (hW.contMDiff_field.of_le (by simp)) ha ha₀ ha₁)

/-- **Rescaling by `exp ∘ f` gives a Weinstein structure, without completeness.** Let `ω` be
symplectic, `X` a Liouville field of `ω`, and `f` a proper generalized Morse function, bounded
below, for which `X` is gradient-like. For `h = exp ∘ f`, the form `d(h ι_X ω)`, the field
`(1 + df(X))⁻¹ X` (`SymplecticGeometry.rescaledField_exp_comp_apply`) and `f` form a Weinstein
structure. The field `X` need not be complete. -/
theorem of_rescale_exp_comp [T2Space M] (hω : ω.IsSymplectic)
    (hL : IsLiouvilleVectorField ω.val X) (hp : IsProperMap f) (hb : BddBelow (Set.range f))
    (hm : IsGeneralizedMorse E f) (hg : IsGradientLike f X) (hh : ⇑h = Real.exp ∘ f) :
    IsWeinsteinStructure (rescaledForm ω X h) (rescaledField X (Real.exp ∘ f)) f := by
  rw [← hh]
  have hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f := hm.contMDiff.mdifferentiable (by simp)
  refine isWeinsteinStructure_rescale_of_isCompleteVectorField hω hL hp hb hm hg
    (fun x ↦ by rw [hh]; exact Real.exp_pos _) (fun x ↦ ?_) ?_
  · rw [hh, Function.comp_def, mvfderiv_exp (hfd x), smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (hg.mvfderiv_apply_nonneg x)
  · rw [hh]
    exact isCompleteVectorField_rescaledField_exp_comp X.contMDiff hm.contMDiff hp
      hg.mvfderiv_apply_nonneg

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
    hW.comp_of_tendsto_atTop (hhs s) (hderiv s) (tendsto_atTop_mono (hmin s) htmin)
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

/-- **The straight-line homotopy between two functions with the same form and field.** Let
`(ω, X, f)` and `(ω, X, g)` be Weinstein structures with `f = g` on `{f ≤ l}`, where every
critical point of `f` lies in `{f < l}`. Then the functions `F s = (1 - s) • f + s • g`,
`s ∈ [0, 1]`, form a Weinstein homotopy `(ω, X, F s)` with the form and the field fixed.
Moreover, every strictly increasing sequence `b` that tends to infinity with `l < b 0` is a
time-independent regular barrier of `F`. -/
theorem isWeinsteinHomotopy_one_sub_mul_add_mul [T2Space M] (hf : IsWeinsteinStructure ω X f)
    {g : M → ℝ} (hg : IsWeinsteinStructure ω X g) {l : ℝ} (hfg : EqOn f g (f ⁻¹' Iic l))
    (hcrit : criticalPoints 𝓘(ℝ, E) f ⊆ f ⁻¹' Iio l) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun _ ↦ X)
        (fun (s : unitInterval) x ↦ (1 - s) * f x + s * g x) ∧
      ∀ b : ℕ → ℝ, StrictMono b → Tendsto b atTop atTop → l < b 0 →
        IsRegularBarrier E (fun (s : unitInterval) x ↦ (1 - s) * f x + s * g x)
          fun k _ ↦ b k := by
  have := hf.isProperMap.sigmaCompactSpace
  set F : unitInterval → M → ℝ := fun s x ↦ (1 - s) * f x + s * g x with hF
  have hfs := hf.isGeneralizedMorse.contMDiff
  have hgs := hg.isGeneralizedMorse.contMDiff
  have hFf (s : unitInterval) : EqOn (F s) f (f ⁻¹' Iic l) := fun x hx ↦ by
    simp only [hF, ← hfg hx]
    ring
  -- `F s` lies above `min f g`.
  have hmin (s : unitInterval) (x : M) : min (f x) (g x) ≤ F s x := by
    simpa only [hF, smul_eq_mul] using
      Convex.min_le_combo (f x) (g x) (unitInterval.one_sub_nonneg s)
        (unitInterval.nonneg s) (sub_add_cancel 1 (s : ℝ))
  have hGs (s : unitInterval) : IsGradientLike (F s) X := by
    have : F s = (1 - (s : ℝ)) • f + (s : ℝ) • g := funext fun x ↦ by simp [hF]
    rw [this]
    exact hf.isGradientLike.one_sub_smul_add_smul hg.isGradientLike
      (hfs.mdifferentiable (by simp)) (hgs.mdifferentiable (by simp)) s.property
  -- Every `F s` has the critical points of `f`: both are the zeros of `X`.
  have hcF (s : unitInterval) : criticalPoints 𝓘(ℝ, E) (F s) ⊆ f ⁻¹' Iio l := fun x hx ↦
    hcrit (hf.isGradientLike.eq_zero_iff.1 ((hGs s).eq_zero_iff.2 hx))
  have hT : ContMDiff (𝓡∂ 1) 𝓘(ℝ) (⊤ : ℕ∞) fun t : unitInterval ↦ (t : ℝ) :=
    contMDiff_subtypeVal_Icc
  have hFj : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun q : unitInterval × M ↦ F q.1 q.2) := by
    have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun q : unitInterval × M ↦ (q.1 : ℝ) :=
      hT.comp contMDiff_fst
    exact ((contMDiff_const.sub ht).mul (hfs.comp contMDiff_snd)).add
      (ht.mul (hgs.comp contMDiff_snd))
  have hFs (s : unitInterval) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (F s) :=
    (contMDiff_const.mul hfs).add (contMDiff_const.mul hgs)
  have hWs (s : unitInterval) : IsWeinsteinStructure ω X (F s) := by
    obtain ⟨a, ha⟩ := hf.bddBelow
    obtain ⟨b, hb⟩ := hg.bddBelow
    have hab : BddBelow (range fun x ↦ min (f x) (g x)) := ⟨min a b, forall_mem_range.2 fun x ↦
      min_le_min (ha (mem_range_self x)) (hb (mem_range_self x))⟩
    refine
      { hf with
        isProperMap := (hf.isProperMap.min hg.isProperMap).of_le hab (hFs s).continuous (hmin s)
        bddBelow := ⟨min a b, forall_mem_range.2 fun x ↦
          (min_le_min (ha (mem_range_self x)) (hb (mem_range_self x))).trans (hmin s x)⟩
        isGeneralizedMorse := hf.isGeneralizedMorse.of_forall_eventuallyEq (s := ∅) (hFs s)
          (fun x _ hx ↦ eventuallyEq_of_mem
            ((isOpen_Iio.preimage hf.isProperMap.continuous).mem_nhds (hcF s hx))
            fun y hy ↦ hFf s (le_of_lt hy))
          fun x hx ↦ absurd hx (notMem_empty x)
        isGradientLike := hGs s }
  -- A value above `l` is not taken at a critical point of `F s`, where `F s = f < l`.
  have hbar (b : ℕ → ℝ) (hb : StrictMono b) (hbt : Tendsto b atTop atTop) (hlb : l < b 0) :
      IsRegularBarrier E F fun k _ ↦ b k :=
    isRegularBarrier_const hb hbt fun k s ↦
      isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, hx, hxk⟩ ↦ by
        have hxl := hcF s hx
        rw [hFf s (le_of_lt hxl)] at hxk
        have := hb.monotone k.zero_le
        simp only [mem_preimage, mem_Iio] at hxl
        linarith
  exact ⟨⟨isSmoothFamily_const ω, hf.contMDiff_field.comp contMDiff_snd, hFj, hWs,
    ⟨_, hbar (fun k : ℕ ↦ l + 1 + k)
      (strictMono_nat_of_lt_succ fun k ↦ by push_cast; linarith)
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop) (by simp)⟩⟩, hbar⟩

end Reparametrize

end IsWeinsteinStructure

section StraightLine

variable {f g : M → ℝ} {l : ℝ}

/-- If `f = g` on `{f ≤ l}` and `f` is continuous, then for `a < l` every combination
`(1 - s) * f + s * g` equals `f` on a neighbourhood of `{f ≤ a}` that does not depend on `s`. -/
theorem exists_mem_nhdsSet_forall_one_sub_mul_add_mul_eq (hf : Continuous f)
    (hfg : EqOn f g (f ⁻¹' Iic l)) {a : ℝ} (ha : a < l) :
    ∃ U ∈ 𝓝ˢ (f ⁻¹' Iic a), ∀ s : ℝ, ∀ x ∈ U, (1 - s) * f x + s * g x = f x :=
  ⟨f ⁻¹' Iio l, (isOpen_Iio.preimage hf).mem_nhdsSet.2 fun _ hx ↦ lt_of_le_of_lt hx ha,
    fun s x hx ↦ by rw [← hfg (le_of_lt hx)]; ring⟩

omit [TopologicalSpace M] in
/-- If `f = g` on `{f ≤ l}` and `g > l` wherever `f > l`, then for `a ≤ l` and `s ∈ [0, 1]` the
combination `(1 - s) * f + s * g` maps `{f > a}` into `(a, ∞)`. -/
theorem mapsTo_one_sub_mul_add_mul_preimage_Ioi (hfg : EqOn f g (f ⁻¹' Iic l))
    (hlt : ∀ x, l < f x → l < g x) {a : ℝ} (ha : a ≤ l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    MapsTo (fun x ↦ (1 - s) * f x + s * g x) (f ⁻¹' Ioi a) (Ioi a) := by
  intro x hx
  simp only [mem_preimage, mem_Ioi] at hx ⊢
  rcases le_or_gt (f x) l with h | h
  · rw [← hfg h]
    linarith
  · -- Both values exceed `l`, and the combination lies above the smaller one.
    have hm : l < min (f x) (g x) := lt_min h (hlt x h)
    exact ha.trans_lt (hm.trans_le
      (by simpa only [smul_eq_mul] using
        Convex.min_le_combo (f x) (g x) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)))

end StraightLine

/-- **Rescaling a Weinstein homotopy by `exp ∘ f_t`.** Let `(ω_t, X_t, f_t)` be a Weinstein
homotopy, and `h_t = exp ∘ f_t`. Rescaling each member by `h_t` gives a Weinstein homotopy, with
the forms `d(h_t ι_{X_t} ω_t)`, the fields `(1 + df_t(X_t))⁻¹ X_t`
(`SymplecticGeometry.rescaledField_exp_comp_apply`), and the same functions `f_t`, so the same
regular barriers. -/
theorem IsWeinsteinHomotopy.rescale_exp_comp [T2Space M]
    {ω : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
    {X : unitInterval → Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯}
    {f : unitInterval → M → ℝ} (hH : IsWeinsteinHomotopy ω (fun t ↦ X t) f)
    {h : unitInterval → C^(⊤ : ℕ∞)⟮𝓘(ℝ, E), M; ℝ⟯} (hh : ∀ t, ⇑(h t) = Real.exp ∘ f t) :
    IsWeinsteinHomotopy (fun t ↦ rescaledForm (ω t) (X t) (h t))
      (fun t ↦ rescaledField (X t) (Real.exp ∘ f t)) f := by
  have hF := hH.contMDiff_function
  -- The derivative of `f t` along `X t` is jointly smooth in `(t, x)`.
  have hd : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
      mvfderiv 𝓘(ℝ, E) (f p.1) p.2 (X p.1 p.2) := fun p ↦
    ((hF.of_le (by simp) : ContMDiff _ _ ((⊤ : ℕ∞) + 1) (Function.uncurry f)
      ).contMDiff_totalSpaceMk_mvfderiv_uncurry p).clm_bundle_apply_scalar (hH.contMDiff_field p)
  refine ⟨?_, ?_, hF, fun t ↦ ?_, hH.exists_isRegularBarrier⟩
  · have hhs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
        h p.1 p.2 :=
      (Real.contDiff_exp.contMDiff.comp hF).congr fun p ↦ by rw [hh]; rfl
    simp only [rescaledForm_def]
    exact ((hH.isSmoothFamily.interiorₗ hH.contMDiff_field).funSMul_family h hhs).mextDeriv
  · have hc : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞) fun p : unitInterval × M ↦
        (1 + mvfderiv 𝓘(ℝ, E) (f p.1) p.2 (X p.1 p.2))⁻¹ :=
      (contMDiff_const.add hd).inv₀ fun p ↦ (add_pos_of_pos_of_nonneg one_pos
        ((hH.isWeinsteinStructure p.1).isGradientLike.mvfderiv_apply_nonneg p.2)).ne'
    refine (hc.smul_totalSpace hH.contMDiff_field).congr fun p ↦ ?_
    rw [rescaledField_exp_comp_apply _ ((hH.isWeinsteinStructure p.1).isGeneralizedMorse.contMDiff
      |>.mdifferentiable (by simp) p.2)]
  · have hW := hH.isWeinsteinStructure t
    exact IsWeinsteinStructure.of_rescale_exp_comp hW.isSymplectic hW.isLiouvilleVectorField
      hW.isProperMap hW.bddBelow hW.isGeneralizedMorse hW.isGradientLike (hh t)

end SymplecticGeometry

end
