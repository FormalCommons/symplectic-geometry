/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import TauCeti.Geometry.Symplectic.Liouville.VectorField
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LiouvilleField
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Symplectic.Moser.Isotopy
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support

/-!
# The normal form of a Weinstein structure near a disc in a stable set

Let `(ω, X, f)` be a Weinstein structure on `M` and `Δ = ι '' closedBall 0 1` the closed unit disc
of a smooth embedding `ι`, contained in the stable set of a point `p` under the flow of `X`. Let
`(X', f')` be a local structure with the same form `ω`, on an open `U ⊇ Δ`: a smooth Liouville
field `X'` of `ω|U` and a function `f'` smooth on `U`, with `X'` gradient-like for `f'` near `Δ`,
which agrees with `(X, f)` at the points of `Δ` and on an open `N ∋ p`. This file proves that
there is a Weinstein homotopy `(ω, Xt t, ft t)` with fixed form from `(ω, X, f)`, fixed off a
compact subset of `U` and near any given compact subset of `N`, that ends equal to `(X', f')`
near `Δ`, and whose functions keep their values on that compact set in the `ε`-thickening of
`f '' Δ` and keep the regular values of `f` outside it.

This is the case of Proposition 12.14 of [CieliebakEliashberg2012] in which the local structure
already has the form `ω`, so that no Moser step is needed. For a local form `ω'` on `U`, the file
also gives that step: a diffeotopy `χ`, fixing `Δ` and a neighbourhood of `ι '' sphere 0 1` and
`p`, that pulls `ω'` back to `ω` near `Δ` and keeps the field equal to `X` along `Δ`. Finally,
it pulls a whole local structure `(ω', X', f')` back along that diffeotopy, to one with the form
`ω` near `Δ` that meets the hypotheses of the first result.

The last theorem puts these together into Proposition 12.14 itself, for a local structure
`(ω', X', f')` whose form is any closed two-form on `U` that agrees with `ω` near
`ι '' sphere 0 1 ∪ {p}`, has the same pullback along `ι` and stays nondegenerate along `Δ` on the
segment from `ω|U`: a Weinstein homotopy from `(ω, X, f)`, fixed off a compact subset of `U` and
near `ι '' sphere 0 1 ∪ {p}`, that ends equal to `(ω', X', f')` near `Δ`, with the same control
of the functions, and with fixed form when `ω' = ω|U`.

## Main results

In the namespace `SymplecticGeometry.IsWeinsteinStructure`:

* `exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet`: the Weinstein
  homotopy with fixed form near a disc in a stable set.
* `exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet`: the Moser step, a diffeotopy
  that changes the local form to `ω` near the disc.
* `exists_diffeotopy_isLiouvilleVectorField_mpullback_of_image_ball_subset_stableSet`: the local
  structure pulled back along that diffeotopy, in the form that the first result takes.
* `exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet`: the normal form near a disc in a
  stable set, Proposition 12.14 of the book.

## Implementation notes

The disc meets no critical point of `f` but `p`, since a critical point in the stable set of `p`
is `p` itself (`SymplecticGeometry.IsWeinsteinStructure.notMem_criticalPoints_of_mem_stableSet`).
So at the points of `Δ` off `N`, where `X' = X`, the derivative of `f` along `X'` is positive, and
`X'` is gradient-like for `f` there (`SymplecticGeometry.isGradientLikeAt_of_mvfderiv_apply_pos`);
on `N` it equals `X`. The proof then has two steps:

1. the field, with `f` fixed:
   `IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall`
   (the disc form of Lemma 12.9, step 1, of the book), applied on the part of `U` where `f` takes
   values in the thickening, so that the compact set it moves stays there;
2. the function, with the field of step 1 fixed:
   `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`
   (Proposition 9.23 of the book, along a disc), on the open set of step 1 intersected with `N`.

They are glued by `SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`, at barriers
of regular values of `f` above the thickening; it also keeps every regular value of `f` off the
thickening regular for each function of the glued family.

The Moser step applies `TauCeti.SmoothEmbedding.exists_diffeotopy_fix_eventually_mpullback_eq` on
the manifold `U`, with the disc as the compact set and `ι '' sphere 0 1 ∪ {p}` as the closed set
around which the forms agree, and extends the diffeotopy of `U` to `M` by the identity
(`TauCeti.Diffeotopy.exists_extend_of_isCompact`). Its time slices are the identity on the
disc, so they fix `X` along it
(`SymplecticGeometry.IsWeinsteinStructure.mpullback_apply_eq_of_forall_image_closedBall_eq`,
in `SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc`).

For the pullback of a local structure, `ι` on a ball of radius `r' > 1` is bundled as a smooth
embedding into `U` (`TauCeti.SmoothEmbedding.codRestrict`). The pulled-back field is compared on
`U` and on `M` through `TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`, and the
gradient-like property of `X'` for `f'` on `U` is pulled back along the time-one map and carried
to `M` by `SymplecticGeometry.IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt`.

The assembly splits on whether `ω' = ω|U`. If so, the first result applies directly, with the
field and the function of the local structure extended to `M` by `X` and `f`. If not, the
local structure is first pulled back along the Moser diffeotopy `χ`, the first result moves
`(ω, X, f)` to that pullback near `Δ`, and
`SymplecticGeometry.IsWeinsteinHomotopy.trans_pullback_diffeotopy` continues the homotopy by the
pullback of its end along `t ↦ χ_t⁻¹`. At time one this undoes the pullback along `χ_1` near
`Δ`, since `χ_1` fixes `Δ`. The functions continued this way take on the support of `χ` the
values that the earlier functions take there, so they stay in the thickening when `χ` moves only
points where `f` already takes values in it.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.14, Lemma 12.9, Proposition 9.23, Lemma 9.35 and Definition 11.10
-/

public section

open Bundle Filter Set Metric TopologicalSpace TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **The normal form near a disc in a stable set, with the form fixed.** Let `(ω, X, f)` be a
Weinstein structure on `M`, and `Δ = ι '' closedBall 0 1` the closed unit disc of a smooth
embedding `ι : F → M`, contained in the stable set of `p` under the flow of `X`. Let `U ⊇ Δ` be
open, `X'` a smooth Liouville field of `ω|U` on `U`, `Y'` a field on `M` equal to `X'` on `U`, and
`f'` a function smooth on `U`, with `Y'` gradient-like for `f'` near each point of `Δ`. Suppose
that `Y' = X` and `f' = f` at the points of `Δ` and at those of `U ∩ N`, for an open `N ∋ p`, and
let `L ⊆ N` be compact and `ε > 0`.

Then there are families `Xt t` and `ft t`, `t ∈ [0, 1]`, such that `t ↦ (ω, Xt t, ft t)` is a
Weinstein homotopy from `(ω, X, f)`, a compact `C ⊆ U` and an open `N'` with `L ⊆ N' ⊆ N`, such
that every `Xt t` and `ft t` equals `X` and `f` off `C` and on `N'`, `Xt 1 = Y'` and `ft 1 = f'`
near `Δ`, every `ft t` maps `C` into the `ε`-thickening of `f '' Δ`, and every regular value of
`f` outside that thickening is a regular value of every `ft t`. -/
theorem exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet
    (hW : IsWeinsteinStructure ω X f) {p : M} {U : Opens M}
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι)
    (hΔU : ι '' closedBall 0 1 ⊆ U) (hΔp : ι '' closedBall 0 1 ⊆ hW.flow.stableSet p)
    (hY'f' : ∀ x ∈ ι '' closedBall 0 1, IsGradientLikeAt f' Y' x)
    (hY'Δ : ∀ x ∈ ι '' closedBall 0 1, Y' x = X x) (hf'Δ : ∀ x ∈ ι '' closedBall 0 1, f' x = f x)
    {N : Set M} (hN : IsOpen N) (hpN : p ∈ N) (hY'N : ∀ x ∈ (U : Set M) ∩ N, Y' x = X x)
    (hf'N : ∀ x ∈ (U : Set M) ∩ N, f' x = f x) {L : Set M} (hL : IsCompact L) (hLN : L ⊆ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ U ∧ (∀ t, EqOn (Xt t) X Cᶜ ∧ EqOn (ft t) f Cᶜ) ∧
      ∃ N' : Set M, IsOpen N' ∧ L ⊆ N' ∧ N' ⊆ N ∧ (∀ t, EqOn (Xt t) X N' ∧ EqOn (ft t) f N') ∧
      (∀ᶠ x in 𝓝ˢ (ι '' closedBall 0 1), Xt 1 x = Y' x ∧ ft 1 x = f' x) ∧
      (∀ t, ft t '' C ⊆ thickening ε (f '' (ι '' closedBall 0 1))) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ thickening ε (f '' (ι '' closedBall 0 1)) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  have := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  set Δ := ι '' closedBall (0 : F) 1
  set S := f '' Δ
  have hΔc : IsCompact Δ := (isCompact_closedBall 0 1).image hι.isEmbedding.continuous
  -- The part `U₀` of `U` on which `f` takes values in the thickening, and `X'` restricted to it.
  let U₀ : Opens M := U ⊓ ⟨f ⁻¹' thickening ε S, isOpen_thickening.preimage hf.continuous⟩
  have hU₀ : U₀ ≤ U := inf_le_left
  have hU₀S {x : M} (hx : x ∈ U₀) : f x ∈ thickening ε S := hx.2
  have hΔU₀ : Δ ⊆ U₀ := fun x hx ↦ ⟨hΔU hx, self_subset_thickening hε S ⟨x, hx, rfl⟩⟩
  let X'₀ : (x : U₀) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ X' (Opens.inclusion hU₀ x)
  have hX'₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'₀) :=
    contMDiff_tangentBundle_comp_inclusion hU₀ hX'
  have hX'₀ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal ω).val X'₀ :=
    hX'ω.mpullback_inclusion hU₀ (hX'.of_le (by simp))
  -- `Y'` is smooth at the points of `U`.
  have hY's (x : M) (hx : x ∈ U) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
        (fun y ↦ (⟨y, Y' y⟩ : TangentBundle 𝓘(ℝ, E) M)) x := by
    rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)]
    refine (contMDiffAt_tangentBundle_opens_iff.1 (hX' ⟨x, hx⟩)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    simp only [hY'X' q q.property]
  -- The disc meets no critical point of `f` outside `N`.
  have hcrit (x : M) (hx : x ∈ Δ) (hxN : x ∉ N) : x ∉ criticalPoints 𝓘(ℝ, E) f :=
    hW.notMem_criticalPoints_of_mem_stableSet (hΔp hx) fun h ↦ hxN (h ▸ hpN)
  -- `Y'` is gradient-like for `f` near each point of the disc.
  have hY'f (x : M) (hx : x ∈ Δ) : IsGradientLikeAt f Y' x := by
    by_cases hxN : x ∈ N
    · refine (hW.isGradientLike.isGradientLikeAt x).congr_field ?_
      filter_upwards [U.isOpen.inter hN |>.mem_nhds ⟨hΔU hx, hxN⟩] with y hy using hY'N y hy
    · refine isGradientLikeAt_of_mvfderiv_apply_pos ((hf x).of_le (by simp))
        ((hY's x (hΔU hx)).of_le (by simp)) ?_
      rw [hY'Δ x hx]
      exact hW.isGradientLike.mvfderiv_apply_pos (hcrit x hx hxN)
  -- Step 1: the field, with `f` fixed.
  obtain ⟨Y, hY, hY0, ⟨C₁, hC₁, hC₁U, hC₁X⟩, ⟨O', hO', hLO', hO'X⟩, hY1⟩ :=
    hW.exists_isWeinsteinHomotopy_field_eq_nhdsSet_image_closedBall hX'₀ hX'₀ω
      (fun x hx ↦ hY'X' x (hU₀ hx)) hι hΔU₀ hY'Δ hN
      (fun x hx ↦ hY'N x ⟨hU₀ hx.1, hx.2⟩) hY'f (fun x hx ↦ hcrit x hx.1 hx.2)
      (hL.union isCompact_singleton) (union_subset hLN (singleton_subset_iff.2 hpN))
  obtain ⟨V, hV, hΔV, hVY⟩ := mem_nhdsSet_iff_exists.1 hY1
  have hY1V {x : M} (hx : x ∈ V) : Y 1 x = Y' x := hVY hx
  have hpO' : p ∈ O' := hLO' (.inr rfl)
  -- Step 2: the function, with the field `Y 1` fixed.
  obtain ⟨G, hG, hG0, C₂, hC₂, hC₂U, hGC, hGO, hG1, himg, -, hreg⟩ :=
    (hY.isWeinsteinStructure 1).exists_isWeinsteinHomotopy_function_eq_nhdsSet
      (U₀.isOpen.inter hV) (hf'.mono fun x hx ↦ hU₀ hx.1) hΔc
      (fun x hx ↦ ⟨hΔU₀ hx, hΔV hx⟩) (hO'.inter hN)
      (fun x hx h0 ↦ by
        rw [hY1V (hΔV hx.1), hY'Δ x hx.1] at h0
        have hxp : x = p := by
          by_contra hxp
          exact hW.notMem_criticalPoints_of_mem_stableSet (hΔp hx.1) hxp
            (hW.isGradientLike.eq_zero_iff.1 h0)
        exact hx.2 (hxp ▸ ⟨hpO', hpN⟩))
      (fun x hx ↦ (hY'f' x hx).congr_field
        (Eventually.mono (hV.mem_nhds (hΔV hx)) fun y hy ↦ hY1V hy))
      hf'Δ (fun x hx ↦ hf'N x ⟨hU₀ hx.1.1, hx.2.2⟩) hε
  -- Glue the two steps at the barriers of `f` above the thickening, which is bounded above.
  obtain ⟨hH, hHreg⟩ := hY.trans_of_isRegularValue hG rfl rfl hG0.symm hW.isGeneralizedMorse
    hW.isProperMap ((hΔc.image hf.continuous).isBounded.thickening (δ := ε)).bddAbove
    (fun c hc _ _ ↦ hc) hreg
  rw [collaredConcat_const] at hH
  set Xt := collaredConcat Y fun _ ↦ Y 1
  set ft := collaredConcat (fun _ ↦ f) G
  -- Every `Xt t` is some `Y s`, and every `ft t` is `f` or some `G s`.
  have hXt (t : unitInterval) : ∃ s, Xt t = Y s :=
    (exists_collaredConcat_eq Y (fun _ ↦ Y 1) t).elim id fun ⟨_, h⟩ ↦ ⟨1, h⟩
  have hft (t : unitInterval) : ft t = f ∨ ∃ s, ft t = G s :=
    (exists_collaredConcat_eq (fun _ ↦ f) G t).imp (fun ⟨_, h⟩ ↦ h) id
  have hCU₀ : C₁ ∪ C₂ ⊆ U₀ := union_subset hC₁U fun x hx ↦ (hC₂U hx).1
  refine ⟨Xt, ft, hH, by simp [Xt, hY0], by simp [ft], C₁ ∪ C₂, hC₁.union hC₂,
    hCU₀.trans hU₀, fun t ↦ ?_, O' ∩ N, hO'.inter hN,
    fun x hx ↦ ⟨hLO' (.inl hx), hLN hx⟩, inter_subset_right, fun t ↦ ?_, ?_, fun t ↦ ?_,
    fun c hc hcε t ↦ ?_⟩
  · have hC₁' : (C₁ ∪ C₂)ᶜ ⊆ C₁ᶜ := compl_subset_compl.2 subset_union_left
    have hC₂' : (C₁ ∪ C₂)ᶜ ⊆ C₂ᶜ := compl_subset_compl.2 subset_union_right
    obtain ⟨s, hX⟩ := hXt t
    rw [hX]
    refine ⟨(hC₁X s).mono hC₁', ?_⟩
    rcases hft t with hf | ⟨s', hf⟩ <;> rw [hf]
    exacts [eqOn_refl _ _, (hGC s').mono hC₂']
  · obtain ⟨s, hX⟩ := hXt t
    rw [hX]
    refine ⟨(hO'X s).mono inter_subset_left, ?_⟩
    rcases hft t with hf | ⟨s', hf⟩ <;> rw [hf]
    exacts [eqOn_refl _ _, hGO s']
  · filter_upwards [hY1, hG1] with x hx hx'
    simp only [Xt, ft, collaredConcat_one]
    exact ⟨hx, hx'⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hft t with hf | ⟨s, hf⟩ <;> rw [hf]
    · exact hU₀S (hCU₀ hx)
    · by_cases hx₂ : x ∈ C₂
      · exact himg s ⟨x, hx₂, rfl⟩
      · rw [hGC s hx₂]
        exact hU₀S (hCU₀ hx)
  · exact hHreg c hc hcε t

/-- **The Moser step along a disc in a stable set.** Let `(ω, X, f)` be a Weinstein structure on
`M`, `p` a nondegenerate critical point of `f`, and `ι : F → M` a smooth embedding with
`finrank ℝ F` the Morse index of `p` and `ι '' ball 0 r ⊆ hW.flow.stableSet p` for some `1 < r`,
whose disc `Δ = ι '' closedBall 0 1` lies in an open set `U`. Let `ω'` be a closed two-form on `U`
with the same pullback as `ω|U` along a smooth embedding `g` into `U` whose image contains `Δ`
(in practice `ι` on a ball of radius greater than `1`), such that every form
`ω|U + s • (ω' - ω|U)`, `s ∈ [0, 1]`, is nondegenerate at the points of `Δ`, and such that
`ω' = ω|U` on an open set `N ⊆ U` containing `ι '' sphere 0 1` and `p`. Let `V ⊇ Δ` be open.

Then there are a diffeotopy `Ψ` of `U` and its extension `χ` to `M` (`χ_t` restricts to `Ψ_t` on
`U`), and an open `N' ⊆ N` containing `ι '' sphere 0 1` and `p`, such that `χ` fixes every point
outside a compact subset of `U ∩ V`, every point of `Δ` and every point of `N'` at all times,
`Ψ_1^* ω' = ω|U` near `Δ`, and for every field `Y'` equal to `X` at the points of `Δ` and every
time `t`, the pullback `χ_t^* Y'` equals `X` at the points of `Δ`. Since `χ_t` fixes `Δ`, a
function `f'` equal to `f` on `Δ` also has `f' ∘ χ_t = f` there. -/
theorem exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {U : Opens M} (hΔU : ι '' closedBall 0 1 ⊆ U)
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} (hω' : ω'.IsClosed)
    {E'' H'' Q : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} [J.Boundaryless]
    [TopologicalSpace Q] [ChartedSpace H'' Q] [IsManifold J (⊤ : ℕ∞) Q]
    (g : SmoothEmbedding J 𝓘(ℝ, E) (⊤ : ℕ∞) Q U)
    (hg : SmoothForm.mpullback g g.contMDiff ω' = SmoothForm.mpullback g g.contMDiff
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω))
    (hΔg : ι '' closedBall 0 1 ⊆ Subtype.val '' range g)
    (hnd : ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ((SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω +
        s • (ω' - SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω)).bilinFormAt
          x).Nondegenerate)
    {N : Set M} (hN : IsOpen N) (hNU : N ⊆ U)
    (hωN : ∀ x : U, (x : M) ∈ N →
      ω'.val x = (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x)
    (hSN : ι '' sphere 0 1 ⊆ N) (hpN : p ∈ N) {V : Set M} (hV : IsOpen V)
    (hΔV : ι '' closedBall 0 1 ⊆ V) :
    ∃ (Ψ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) U) (χ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M),
      (∀ t (x : U), χ (t, x) = Ψ (t, x)) ∧
      (∃ C ⊆ (U : Set M) ∩ V, IsCompact C ∧ ∀ t, ∀ x ∉ C, χ (t, x) = x) ∧
      (∀ t, ∀ x ∈ ι '' closedBall 0 1, χ (t, x) = x) ∧
      (∃ N' : Set M, IsOpen N' ∧ ι '' sphere 0 1 ⊆ N' ∧ p ∈ N' ∧ N' ⊆ N ∧
        ∀ t, ∀ x ∈ N', χ (t, x) = x) ∧
      (∀ᶠ x in 𝓝ˢ (Subtype.val ⁻¹' (ι '' closedBall 0 1) : Set U),
        (SmoothForm.mpullback (Ψ.timeSlice 1) (Ψ.timeSlice 1).contMDiff ω').val x =
          (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x) ∧
      ∀ t, ∀ Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x, (∀ x ∈ ι '' closedBall 0 1, Y' x = X x) →
        ∀ x ∈ ι '' closedBall 0 1,
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.timeSlice t) Y' x = X x := by
  have := hW.isProperMap.sigmaCompactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact E M
  set Δ := ι '' closedBall (0 : F) 1
  have hΔc : IsCompact Δ := (isCompact_closedBall 0 1).image hι.isEmbedding.continuous
  -- The disc `K`, the set `L` around which the forms agree, and `O = N`, all seen in `U`.
  set K : Set U := Subtype.val ⁻¹' Δ
  have hKΔ : Subtype.val '' K = Δ := image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have hK : IsCompact K := Subtype.isCompact_iff.2 (hKΔ ▸ hΔc)
  have hKg : K ⊆ range g := fun x hx ↦ by
    obtain ⟨y, ⟨q, hqy⟩, hyx⟩ := hΔg hx
    exact ⟨q, hqy.trans (Subtype.ext hyx)⟩
  set L : Set U := Subtype.val ⁻¹' (ι '' sphere 0 1 ∪ {p})
  have hL : IsClosed L :=
    (((isCompact_sphere (0 : F) 1).image hι.isEmbedding.continuous).union
      isCompact_singleton).isClosed.preimage continuous_subtypeVal
  have hLO : L ⊆ Subtype.val ⁻¹' N := by
    rintro x (hx | hx)
    exacts [hSN hx, show (x : M) ∈ N from (mem_singleton_iff.1 hx).symm ▸ hpN]
  -- The Moser diffeotopy on `U`, and its extension to `M`.
  obtain ⟨Ψ, O', hO', hLO', hO'N, ⟨C, hCV, hC, hΨC⟩, hΨK, hΨO', hΨω⟩ :=
    g.exists_diffeotopy_fix_eventually_mpullback_eq
      (hW.isSymplectic.isClosed.mpullback _ contMDiff_subtypeVal) hω' hg hK hKg
      (hV.preimage continuous_subtypeVal) (fun x hx ↦ hΔV hx) hnd
      (hN.preimage continuous_subtypeVal) hωN hL hLO
  obtain ⟨χ, hχΨ, hχC⟩ := Diffeotopy.exists_extend_of_isCompact isLocalDiffeomorph_subtype_val
    U.isOpen.isOpenEmbedding_subtypeVal Ψ hC hΨC
  have hχΔ (t : unitInterval) (x : M) (hx : x ∈ Δ) : χ (t, x) = x :=
    (hχΨ t ⟨x, hΔU hx⟩).trans (congrArg Subtype.val (hΨK t _ hx))
  set N' : Set M := Subtype.val '' O'
  have hN' : IsOpen N' := U.isOpen.isOpenMap_subtypeVal _ hO'
  have hχN' (t : unitInterval) (x : M) (hx : x ∈ N') : χ (t, x) = x := by
    obtain ⟨x, hx, rfl⟩ := hx
    rw [hχΨ, hΨO' t x hx]
  have hSN' : ι '' sphere 0 1 ⊆ N' := fun x hx ↦
    ⟨⟨x, hNU (hSN hx)⟩, hLO' (.inl hx), rfl⟩
  refine ⟨Ψ, χ, hχΨ, ⟨Subtype.val '' C, ?_, hC.image continuous_subtypeVal, hχC⟩, hχΔ,
    ⟨N', hN', hSN', ⟨⟨p, hNU hpN⟩, hLO' (.inr rfl), rfl⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ hO'N hx, hχN'⟩,
    hΨω.mono fun x hx ↦ ?_, fun t Y' hY' ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, hCV hx⟩
  · have h1 := hx 1
    rwa [Set.Icc.coe_one, one_smul, add_sub_cancel] at h1
  · exact hW.mpullback_apply_eq_of_forall_image_closedBall_eq hp hk hι hr hιp (χ.timeSlice t)
      (fun x hx ↦ by rw [Diffeotopy.timeSlice_apply, hχΔ t x hx]) hY'

/-- **The local structure pulled back along the Moser diffeotopy.** Let `(ω, X, f)`, `p`, `ι`,
`r` and `Δ = ι '' closedBall 0 1` be as in
`exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet`, and let `U` be an open set. Let
`(ω', X', f')` be a local structure on `U`: `ω'` a closed two-form on `U`, `X'` a smooth
Liouville field of `ω'` on `U`, gradient-like for `f'` on the manifold `U`, `f'` smooth on `U`
and `Y'` a field on `M` equal to `X'` on `U`. Suppose that `Y' = X` and `f' = f` at the points
of `Δ`, that `ω' = ω|U`, `Y' = X`
and `f' = f` on an open `N ⊆ U` containing `ι '' sphere 0 1` and `p`, that for some `1 < r'` with
`ι '' ball 0 r' ⊆ U` the pullbacks of `ω'` and `ω|U` along `ι` agree on `ball 0 r'`, and that
every form `ω|U + s • (ω' - ω|U)`, `s ∈ [0, 1]`, is nondegenerate at the points of `Δ`. Let
`V ⊇ Δ` be open.

Then there are a diffeotopy `Ψ` of `U` and its extension `χ` to `M`, fixing every point outside a
compact subset of `U ∩ V`, every point of `Δ` and every point of an open `N₁ ⊆ N` containing
`ι '' sphere 0 1` and `p`, and an open `U₁` with `Δ ⊆ U₁ ⊆ U`, such that `Ψ_1^* ω' = ω|U` on
`U₁`, and the pullbacks `Y₁ = χ_1^* Y'` and `f₁ = f' ∘ χ_1` satisfy: `Y₁` restricts on `U₁` to a
smooth Liouville field of `ω|U₁`; `f₁` is smooth on `U`; `Y₁` is gradient-like for `f₁` near each
point of `U`; and `Y₁ = X`, `f₁ = f` at the points of `Δ` and of `N₁`. -/
theorem exists_diffeotopy_isLiouvilleVectorField_mpullback_of_image_ball_subset_stableSet
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {U : Opens M}
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} (hω' : ω'.IsClosed)
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω' : IsLiouvilleVectorField ω'.val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    (hX'f' : IsGradientLike (fun x : U ↦ f' x) X')
    (hY'Δ : ∀ x ∈ ι '' closedBall 0 1, Y' x = X x) (hf'Δ : ∀ x ∈ ι '' closedBall 0 1, f' x = f x)
    {N : Set M} (hN : IsOpen N) (hNU : N ⊆ U) (hSN : ι '' sphere 0 1 ⊆ N) (hpN : p ∈ N)
    (hωN : ∀ x : U, (x : M) ∈ N →
      ω'.val x = (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x)
    (hY'N : ∀ x ∈ N, Y' x = X x) (hf'N : ∀ x ∈ N, f' x = f x)
    {r' : ℝ} (hr' : 1 < r') (hιU : ι '' ball 0 r' ⊆ U)
    (hωι : TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
        (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : Opens F) ↦
          (⟨ι z, hιU (mem_image_of_mem ι z.property)⟩ : U)) ω'.val =
      TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
        (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : Opens F) ↦
          (⟨ι z, hιU (mem_image_of_mem ι z.property)⟩ : U))
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val)
    (hnd : ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ((SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω +
        s • (ω' - SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω)).bilinFormAt
          x).Nondegenerate)
    {V : Set M} (hV : IsOpen V) (hΔV : ι '' closedBall 0 1 ⊆ V) :
    ∃ (Ψ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) U) (χ : Diffeotopy 𝓘(ℝ, E) (⊤ : ℕ∞) M),
      (∀ t (x : U), χ (t, x) = Ψ (t, x)) ∧
      (∃ C ⊆ (U : Set M) ∩ V, IsCompact C ∧ ∀ t, ∀ x ∉ C, χ (t, x) = x) ∧
      (∀ t, ∀ x ∈ ι '' closedBall 0 1, χ (t, x) = x) ∧
      ∃ N₁ : Set M, IsOpen N₁ ∧ ι '' sphere 0 1 ⊆ N₁ ∧ p ∈ N₁ ∧ N₁ ⊆ N ∧
        (∀ t, ∀ x ∈ N₁, χ (t, x) = x) ∧
      ∃ U₁ : Opens M, ι '' closedBall 0 1 ⊆ U₁ ∧ U₁ ≤ U ∧
        (∀ x : U, (x : M) ∈ U₁ →
          (SmoothForm.mpullback (Ψ.timeSlice 1) (Ψ.timeSlice 1).contMDiff ω').val x =
            (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x) ∧
      ∃ X₁ : (x : U₁) → TangentSpace 𝓘(ℝ, E) x,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X₁) ∧
        IsLiouvilleVectorField
          (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal ω).val X₁ ∧
        (∀ x (hx : x ∈ U₁),
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.timeSlice 1) Y' x = X₁ ⟨x, hx⟩) ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (f' ∘ χ.timeSlice 1) U ∧
        (∀ x ∈ U, IsGradientLikeAt (f' ∘ χ.timeSlice 1)
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.timeSlice 1) Y') x) ∧
        (∀ x ∈ ι '' closedBall 0 1,
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.timeSlice 1) Y' x = X x ∧
            f' (χ.timeSlice 1 x) = f x) ∧
        ∀ x ∈ N₁, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (χ.timeSlice 1) Y' x = X x ∧
          f' (χ.timeSlice 1 x) = f x := by
  have := hW.isProperMap.sigmaCompactSpace
  have hΔU : ι '' closedBall 0 1 ⊆ U := (image_mono (closedBall_subset_ball hr')).trans hιU
  set B : Opens F := ⟨ball (0 : F) r', isOpen_ball⟩
  -- `ι` on the ball of radius `r'`, as a smooth embedding into `U`.
  have hιB (z : B) : ι z ∈ U := hιU (mem_image_of_mem ι z.property)
  let g : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) B U :=
    ((SmoothEmbedding.ofIsSmoothEmbedding ι hι).compLocalDiffeomorph Subtype.val
      isLocalDiffeomorph_subtype_val Topology.IsEmbedding.subtypeVal).codRestrict U fun z ↦ by
        rw [SmoothEmbedding.compLocalDiffeomorph_apply, SmoothEmbedding.ofIsSmoothEmbedding_apply]
        exact hιB z
  have hg : ⇑g = fun z : B ↦ (⟨ι z, hιB z⟩ : U) := funext fun z ↦ Subtype.ext <| by
    rw [SmoothEmbedding.val_codRestrict_apply, SmoothEmbedding.compLocalDiffeomorph_apply,
      SmoothEmbedding.ofIsSmoothEmbedding_apply]
  have hgω : SmoothForm.mpullback g g.contMDiff ω' = SmoothForm.mpullback g g.contMDiff
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω) := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hg]
    exact hωι
  have hΔg : ι '' closedBall 0 1 ⊆ Subtype.val '' range g := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨g ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr')⟩,
      mem_range_self _, ?_⟩
    rw [hg]
  -- The Moser diffeotopy.
  obtain ⟨Ψ, χ, hχΨ, hC, hχΔ, ⟨N₁, hN₁, hSN₁, hpN₁, hN₁N, hχN₁⟩, hΨω, hχX⟩ :=
    hW.exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet hp hk hι hr hιp hΔU hω' g
      hgω hΔg hnd hN hNU hωN hSN hpN hV hΔV
  set Ψ₁ := Ψ.timeSlice 1
  set χ₁ := χ.timeSlice 1
  have hχΨ₁ : Subtype.val ∘ Ψ₁ = χ₁ ∘ (Subtype.val : U → M) := funext fun x ↦ by
    simp only [Function.comp_apply, Ψ₁, χ₁, Diffeotopy.timeSlice_apply, hχΨ]
  have hχ₁U (x : U) : χ₁ x = Ψ₁ x := (congr_fun hχΨ₁ x).symm
  -- The field `X'` pulled back along `Ψ₁`, on `U`, and its relation to `χ₁^* Y'`.
  set X₂ := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ₁ X'
  have hX₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X₂) :=
    hX'.mpullback_vectorField Ψ₁.contMDiff (fun _ ↦ Ψ₁.isInvertible_mfderiv (by simp)) le_rfl
  have hX₂ψ (y : U) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ₁ y (X₂ y) = X' (Ψ₁ y) :=
    VectorField.mfderiv_apply_mpullback (Ψ₁.isInvertible_mfderiv (by simp)) X'
  have hY₁ (y : U) : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) χ₁ Y' y =
      (X₂ y : TangentSpace 𝓘(ℝ, E) (y : M)) :=
    VectorField.mpullback_apply_eq_mpullback_of_subtypeVal_comp_eq hχΨ₁
      (hY'X' _ (Ψ₁ y).property)
  -- The open set `U₁` on which `Ψ₁^* ω' = ω|U`.
  obtain ⟨W, hWo, hKW, hWω⟩ := mem_nhdsSet_iff_exists.1 hΨω
  let U₁ : Opens M := Opens.imageVal ⟨W, hWo⟩
  have hU₁U : U₁ ≤ U := Opens.imageVal_le _
  have hU₁ω (x : U) (hx : (x : M) ∈ U₁) :
      (SmoothForm.mpullback Ψ₁ Ψ₁.contMDiff ω').val x =
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x :=
    hWω (Opens.mem_imageVal.1 hx).2
  -- `X₂` restricted to `U₁` is a smooth Liouville field of `ω|U₁`.
  set X₁ : (x : U₁) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ X₂ (Opens.inclusion hU₁U x)
  have hX₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X₁) :=
    contMDiff_tangentBundle_comp_inclusion hU₁U hX₂
  have hL₂ : IsLiouvilleVectorField (SmoothForm.mpullback Ψ₁ Ψ₁.contMDiff ω').val X₂ :=
    hX'ω'.mpullback Ψ₁.contMDiff (hX'.of_le (by simp)) (hX₂.mdifferentiable (by simp)) hX₂ψ
  have hL₁ := hL₂.mpullback (contMDiff_inclusion hU₁U) (hX₂.of_le (by simp)) (Y := X₁)
    (hX₁.mdifferentiable (by simp)) fun x ↦ mfderiv_inclusion_apply hU₁U x _
  rw [SmoothForm.mpullback_eq_of_forall_apply_eq _ fun x ↦ hU₁ω _ x.property,
    SmoothForm.mpullback_inclusion_mpullback_subtypeVal] at hL₁
  refine ⟨Ψ, χ, hχΨ, hC, hχΔ, N₁, hN₁, hSN₁, hpN₁, hN₁N, hχN₁, U₁,
    fun x hx ↦ Opens.mem_imageVal.2 ⟨hΔU hx, hKW hx⟩, hU₁U, hU₁ω, X₁, hX₁, hL₁,
    fun x hx ↦ hY₁ ⟨x, hU₁U hx⟩, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact hf'.comp χ₁.contMDiff.contMDiffOn fun x hx ↦ by
      rw [mem_preimage, hχ₁U ⟨x, hx⟩]
      exact (Ψ₁ _).property
  · -- Pull back the gradient-like property of `X'` for `f'` on `U`, through `Subtype.val`.
    have hG₂ : IsGradientLike ((fun x : U ↦ f' x) ∘ Ψ₁) X₂ :=
      hX'f'.mpullback Ψ₁.contMDiff fun x ↦ Ψ₁.isInvertible_mfderiv (by simp)
    refine hG₂.isGradientLikeAt_of_isLocalDiffeomorphAt (Φ := Subtype.val) (y := ⟨x, hx⟩)
      (isLocalDiffeomorph_subtype_val _) (.of_forall fun y ↦ congrArg f' (hχ₁U y))
      (.of_forall fun y ↦ ?_)
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]
    exact (hY₁ y).symm
  · refine ⟨hχX 1 Y' hY'Δ x hx, ?_⟩
    rw [Diffeotopy.timeSlice_apply, hχΔ 1 x hx, hf'Δ x hx]
  · have hid : χ₁ =ᶠ[𝓝 x] id := Diffeotopy.timeSlice_eventuallyEq_id hN₁ hχN₁ 1 hx
    refine ⟨?_, ?_⟩
    · rw [VectorField.mpullback_apply_eq_self_of_eventuallyEq_id hid, hY'N x (hN₁N hx)]
    · rw [Diffeotopy.timeSlice_apply, hχN₁ 1 x hx, hf'N x (hN₁N hx)]


/-- **The normal form of a Weinstein structure near a disc in a stable set.** Let `(ω, X, f)` be a
Weinstein structure on `M`, `p` a nondegenerate critical point of `f`, and `ι : F → M` a smooth
embedding with `finrank ℝ F` the Morse index of `p` and `ι '' ball 0 r ⊆ hW.flow.stableSet p` for
some `1 < r`; let `Δ = ι '' closedBall 0 1`. Let `(ω', X', f')` be a local structure on an open set
`U`: `ω'` a closed two-form on `U`, `X'` a smooth Liouville field of `ω'`, gradient-like for the
smooth function `f'` on the manifold `U`. Suppose that
* `X' = X` and `f' = f` at the points of `Δ`;
* `ω' = ω|U`, `X' = X` and `f' = f` on an open `N ⊆ U` containing `ι '' sphere 0 1` and `p`;
* for some `1 < r'` with `ι '' ball 0 r' ⊆ U`, the pullbacks of `ω'` and `ω|U` along `ι` agree on
  `ball 0 r'`, and every form `ω|U + s • (ω' - ω|U)`, `s ∈ [0, 1]`, is nondegenerate at the
  points of `Δ`.

Then for every `ε > 0` there are a Weinstein homotopy `t ↦ (ωt t, Xt t, ft t)` starting at
`(ω, X, f)`, a compact `C ⊆ U` and opens `N'` and `U'`, with `ι '' sphere 0 1 ⊆ N'`, `p ∈ N'`,
`N' ⊆ N` and `Δ ⊆ U' ⊆ U`, such that
* every `(ωt t, Xt t, ft t)` equals `(ω, X, f)` at the points off `C` and on `N'`;
* `(ωt 1, Xt 1, ft 1)` equals `(ω', X', f')` on `U'`;
* if `ω' = ω|U`, the form `ωt t` is `ω` at all times;
* every `ft t` maps `C` into the `ε`-thickening of `f '' Δ`, and every regular value of `f`
  outside that thickening is a regular value of every `ft t`.

This is Proposition 12.14 of [CieliebakEliashberg2012], in the form in which the proof of its
Proposition 13.12 uses it. -/
theorem exists_isWeinsteinHomotopy_eq_nhdsSet_of_subset_stableSet
    (hW : IsWeinsteinStructure ω X f) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {U : Opens M}
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} (hω' : ω'.IsClosed)
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω' : IsLiouvilleVectorField ω'.val X')
    {f' : U → ℝ} (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f') (hX'f' : IsGradientLike f' X')
    (hX'Δ : ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → X' x = X x)
    (hf'Δ : ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → f' x = f x)
    {N : Set M} (hN : IsOpen N) (hNU : N ⊆ U) (hSN : ι '' sphere 0 1 ⊆ N) (hpN : p ∈ N)
    (hωN : ∀ x : U, (x : M) ∈ N →
      ω'.val x = (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x)
    (hX'N : ∀ x : U, (x : M) ∈ N → X' x = X x) (hf'N : ∀ x : U, (x : M) ∈ N → f' x = f x)
    {r' : ℝ} (hr' : 1 < r') (hιU : ι '' ball 0 r' ⊆ U)
    (hωι : TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
        (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : Opens F) ↦
          (⟨ι z, hιU (mem_image_of_mem ι z.property)⟩ : U)) ω'.val =
      TauCeti.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
        (fun z : (⟨ball (0 : F) r', isOpen_ball⟩ : Opens F) ↦
          (⟨ι z, hιU (mem_image_of_mem ι z.property)⟩ : U))
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val)
    (hnd : ∀ x : U, (x : M) ∈ ι '' closedBall 0 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ((SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω +
        s • (ω' - SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω)).bilinFormAt
          x).Nondegenerate)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = ω ∧ Xt 0 = X ∧ ft 0 = f ∧
      ∃ C : Set M, IsCompact C ∧ C ⊆ U ∧
      ∃ N' : Set M, IsOpen N' ∧ ι '' sphere 0 1 ⊆ N' ∧ p ∈ N' ∧ N' ⊆ N ∧
      (∀ t, ∀ x ∈ Cᶜ ∪ N', (ωt t).val x = ω.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      ∃ U' : Set M, IsOpen U' ∧ ι '' closedBall 0 1 ⊆ U' ∧ U' ⊆ U ∧
      (∀ x : U, (x : M) ∈ U' → (ωt 1).val x = ω'.val x ∧ Xt 1 x = X' x ∧ ft 1 x = f' x) ∧
      (ω' = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω → ∀ t, ωt t = ω) ∧
      (∀ t, ft t '' C ⊆ thickening ε (f '' (ι '' closedBall 0 1))) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ thickening ε (f '' (ι '' closedBall 0 1)) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  classical
  have := hW.isProperMap.sigmaCompactSpace
  have hf := hW.isGeneralizedMorse.contMDiff
  set Δ := ι '' closedBall (0 : F) 1
  set S := f '' Δ
  have hΔU : Δ ⊆ U := (image_mono (closedBall_subset_ball hr')).trans hιU
  have hΔp : Δ ⊆ hW.flow.stableSet p := (image_mono (closedBall_subset_ball hr)).trans hιp
  -- The compact set around which everything stays fixed.
  set L := ι '' sphere (0 : F) 1 ∪ {p}
  have hL : IsCompact L :=
    ((isCompact_sphere (0 : F) 1).image hι.isEmbedding.continuous).union isCompact_singleton
  -- The field and the function of the local structure, extended to `M` by `X` and `f`.
  let Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ if hx : x ∈ U then X' ⟨x, hx⟩ else X x
  let g' : M → ℝ := fun x ↦ if hx : x ∈ U then f' ⟨x, hx⟩ else f x
  -- `simp` leaves the membership proof that `dite` passes to `X'`; `rfl` identifies it with `hx`.
  have hY'X' (x : M) (hx : x ∈ U) : Y' x = X' ⟨x, hx⟩ := by simp only [Y', hx, ↓reduceDIte]; rfl
  have hg'U (x : M) (hx : x ∈ U) : g' x = f' ⟨x, hx⟩ := by simp only [g', hx, ↓reduceDIte]
  have hg'f' : (fun x : U ↦ g' x) = f' := funext fun x ↦ hg'U x x.property
  have hg' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g' U := fun x hx ↦
    (contMDiffAt_subtype_iff (x := ⟨x, hx⟩).1 (hg'f' ▸ hf' ⟨x, hx⟩)).contMDiffWithinAt
  have hY'Δ (x : M) (hx : x ∈ Δ) : Y' x = X x := (hY'X' x (hΔU hx)).trans (hX'Δ _ hx)
  have hg'Δ (x : M) (hx : x ∈ Δ) : g' x = f x := (hg'U x (hΔU hx)).trans (hf'Δ _ hx)
  have hY'N (x : M) (hx : x ∈ N) : Y' x = X x := (hY'X' x (hNU hx)).trans (hX'N _ hx)
  have hg'N (x : M) (hx : x ∈ N) : g' x = f x := (hg'U x (hNU hx)).trans (hf'N _ hx)
  have hX'g' : IsGradientLike (fun x : U ↦ g' x) X' := hg'f' ▸ hX'f'
  by_cases hωω : ω' = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω
  · -- The form is already `ω` on `U`: the field and the function steps suffice.
    subst hωω
    have hY'f' (x : M) (hx : x ∈ Δ) : IsGradientLikeAt g' Y' x := by
      refine hX'g'.isGradientLikeAt_of_isLocalDiffeomorphAt (Φ := Subtype.val)
        (y := ⟨x, hΔU hx⟩) (isLocalDiffeomorph_subtype_val _) (.of_forall fun _ ↦ rfl)
        (.of_forall fun y ↦ ?_)
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]
      exact (hY'X' y y.property).symm
    obtain ⟨Xt, ft, hH, hX0, hf0, C, hC, hCU, hCfix, N', hN', hLN', hN'N, hN'fix, hend, himg,
        hreg⟩ :=
      hW.exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet hX' hX'ω'
        hY'X' hg' hι hΔU hΔp hY'f' hY'Δ hg'Δ hN hpN (fun x hx ↦ hY'N x hx.2)
        (fun x hx ↦ hg'N x hx.2) hL (union_subset hSN (singleton_subset_iff.2 hpN)) hε
    obtain ⟨V, hV, hΔV, hVend⟩ := mem_nhdsSet_iff_exists.1 hend
    refine ⟨fun _ ↦ ω, Xt, ft, hH, rfl, hX0, hf0, C, hC, hCU, N', hN',
      fun x hx ↦ hLN' (.inl hx), hLN' (.inr rfl), hN'N, fun t x hx ↦ ?_, V ∩ U,
      hV.inter U.isOpen, fun x hx ↦ ⟨hΔV hx, hΔU hx⟩, inter_subset_right, fun x hx ↦ ?_,
      fun _ _ ↦ rfl, himg, hreg⟩
    · rcases hx with hx | hx
      · exact ⟨rfl, (hCfix t).1 hx, (hCfix t).2 hx⟩
      · exact ⟨rfl, (hN'fix t).1 hx, (hN'fix t).2 hx⟩
    · obtain ⟨hXx, hfx⟩ := hVend hx.1
      refine ⟨(SmoothForm.coe_mpullback_subtype_val_apply ω x).symm, ?_, ?_⟩
      · rw [hXx, hY'X' x x.property]
      · rw [hfx, ← hg'f']
  -- The general case. Step 1: pull the local structure back along the Moser diffeotopy `χ`,
  -- which moves only points where `f` takes values in the thickening.
  have hfS : IsOpen (f ⁻¹' thickening ε S) := isOpen_thickening.preimage hf.continuous
  obtain ⟨Ψ, χ, hχΨ, ⟨C₀, hC₀UV, hC₀, hχC₀⟩, hχΔ, N₁, hN₁, hSN₁, hpN₁, hN₁N, hχN₁, U₁, hΔU₁,
      hU₁U, hU₁ω, X₁, hX₁, hX₁ω, hY₁X₁, hf₁, hY₁f₁, hΔ₁, hN₁₁⟩ :=
    hW.exists_diffeotopy_isLiouvilleVectorField_mpullback_of_image_ball_subset_stableSet hp hk
      hι hr hιp hω' hX' hX'ω' hY'X' hg' hX'g' hY'Δ hg'Δ hN hNU hSN hpN hωN hY'N hg'N hr' hιU hωι
      hnd hfS fun x hx ↦ self_subset_thickening hε S ⟨x, hx, rfl⟩
  set χ₁ := χ.timeSlice 1
  set Ψ₁ := Ψ.timeSlice 1
  -- Steps 2 and 3: the field and the function, with the form `ω` fixed.
  obtain ⟨Xt, ft, hH, hX0, hf0, C₁, hC₁, hC₁U₁, hC₁fix, N', hN', hLN', hN'N₁, hN'fix, hend,
      himg, hreg⟩ :=
    hW.exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet hX₁ hX₁ω
      hY₁X₁ (hf₁.mono hU₁U) hι hΔU₁ hΔp (fun x hx ↦ hY₁f₁ x (hU₁U (hΔU₁ hx)))
      (fun x hx ↦ (hΔ₁ x hx).1) (fun x hx ↦ (hΔ₁ x hx).2) hN₁ hpN₁
      (fun x hx ↦ (hN₁₁ x hx.2).1) (fun x hx ↦ (hN₁₁ x hx.2).2) hL
      (union_subset hSN₁ (singleton_subset_iff.2 hpN₁)) hε
  -- Step 4: back along `χ`, which fixes every point of `W = N' ∪ C₀ᶜ` at all times.
  have hW' : IsOpen (N' ∪ C₀ᶜ) := hN'.union hC₀.isClosed.isOpen_compl
  obtain ⟨hK, hKfix, hKreg⟩ := hH.trans_pullback_diffeotopy χ hW'
    fun t x hx ↦ hx.elim (fun h ↦ hχN₁ t x (hN'N₁ h)) (hχC₀ t x)
  obtain ⟨V, hV, hΔV, hVend⟩ := mem_nhdsSet_iff_exists.1 hend
  have hχ₁symm (y : M) : χ.symm.timeSlice 1 y = χ₁.symm y := by rw [Diffeotopy.timeSlice_symm]
  -- The values of the functions of step 3 on `C₀ ∪ C₁` stay in the thickening.
  have hHC (s : unitInterval) (w : M) (hw : w ∈ C₀ ∪ C₁) : ft s w ∈ thickening ε S := by
    by_cases hw₁ : w ∈ C₁
    · exact himg s ⟨w, hw₁, rfl⟩
    · rw [(hC₁fix s).2 hw₁]
      exact (hC₀UV (hw.resolve_right hw₁)).2
  refine ⟨_, _, _, hK, by simp, by simp [hX0], by simp [hf0], C₀ ∪ C₁, hC₀.union hC₁,
    union_subset (fun x hx ↦ (hC₀UV hx).1) (hC₁U₁.trans hU₁U), N', hN',
    fun x hx ↦ hLN' (.inl hx), hLN' (.inr rfl), hN'N₁.trans hN₁N, fun t x hx ↦ ?_,
    (χ.symm.timeSlice 1) ⁻¹' (V ∩ U₁),
    (hV.inter U₁.isOpen).preimage (χ.symm.timeSlice 1).continuous,
    fun x hx ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_, fun h ↦ absurd h hωω, fun t ↦ ?_,
    fun c hc hcε t ↦ hKreg c (fun s ↦ hreg c hc hcε s) t⟩
  · -- Fixed off `C₀ ∪ C₁` and on `N'`.
    have hxW : x ∈ N' ∪ C₀ᶜ := hx.elim (fun h ↦ .inr fun h₀ ↦ h (.inl h₀)) .inl
    have hfix (s : unitInterval) : ω.val x = ω.val x ∧ Xt s x = Xt 0 x ∧ ft s x = ft 0 x := by
      rw [hX0, hf0]
      rcases hx with hx | hx
      · have hx₁ : x ∉ C₁ := fun h ↦ hx (.inr h)
        exact ⟨rfl, (hC₁fix s).1 hx₁, (hC₁fix s).2 hx₁⟩
      · exact ⟨rfl, (hN'fix s).1 hx, (hN'fix s).2 hx⟩
    obtain ⟨h₁, h₂, h₃⟩ := hKfix x hxW hfix t
    rw [hX0] at h₂
    rw [hf0] at h₃
    exact ⟨h₁, h₂, h₃⟩
  · -- `χ` fixes `Δ`, and so does its inverse.
    rw [mem_preimage, Diffeotopy.timeSlice_apply, χ.symm_apply_eq_self_iff.2 (hχΔ 1 x hx)]
    exact ⟨hΔV hx, hΔU₁ hx⟩
  · -- A point of `U'` is the image under `χ₁ = Ψ₁` of a point of `U₁ ⊆ U`.
    have hz : χ₁.symm y ∈ U := hU₁U (by rw [← hχ₁symm]; exact hy.2)
    rw [← χ₁.apply_symm_apply y, Diffeotopy.timeSlice_apply, hχΨ 1 ⟨_, hz⟩]
    exact (Ψ (1, ⟨_, hz⟩)).property
  · -- The end on `U'`: at `z = χ₁⁻¹ x ∈ V ∩ U₁`, the structure of step 3 is `χ₁^*(ω', Y', g')`.
    obtain ⟨x, hxU⟩ := x
    rw [mem_preimage, hχ₁symm] at hx
    obtain ⟨hXz, hfz⟩ := hVend hx.1
    have hcomp : Subtype.val ∘ Ψ₁.symm = χ.symm.timeSlice 1 ∘ (Subtype.val : U → M) :=
      funext fun y ↦ by
        rw [Function.comp_apply, Function.comp_apply, hχ₁symm]
        refine (χ₁.symm_apply_apply _).symm.trans (congrArg χ₁.symm ?_)
        rw [Diffeotopy.timeSlice_apply, hχΨ, ← Diffeotopy.timeSlice_apply, Ψ₁.apply_symm_apply]
    have hz : ((Ψ₁.symm ⟨x, hxU⟩ : U) : M) ∈ U₁ := by
      have := congr_fun hcomp ⟨x, hxU⟩
      rw [Function.comp_apply, Function.comp_apply, hχ₁symm] at this
      exact this ▸ hx.2
    simp only [collaredConcat_one]
    refine ⟨?_, ?_, ?_⟩
    · have hω'z : (SmoothForm.mpullback Ψ₁.symm Ψ₁.symm.contMDiff
            (SmoothForm.mpullback Ψ₁ Ψ₁.contMDiff ω')).val ⟨x, hxU⟩ =
          (SmoothForm.mpullback Ψ₁.symm Ψ₁.symm.contMDiff
            (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω)).val ⟨x, hxU⟩ := by
        ext v
        rw [SmoothForm.mpullback_apply Ψ₁.symm _ _ ⟨x, hxU⟩,
          SmoothForm.mpullback_apply Ψ₁.symm _ _ ⟨x, hxU⟩,
          hU₁ω _ hz]
      rw [← SmoothForm.mpullback_symm_mpullback Ψ₁ ω', hω'z,
        SmoothForm.mpullback_mpullback_of_comp_eq Ψ₁.symm.contMDiff contMDiff_subtypeVal
          contMDiff_subtypeVal (χ.symm.timeSlice 1).contMDiff hcomp]
      exact (SmoothForm.coe_mpullback_subtype_val_apply (U := U)
        (SmoothForm.mpullback (χ.symm.timeSlice 1) (χ.symm.timeSlice 1).contMDiff ω) ⟨x, hxU⟩).symm
    · obtain ⟨z, rfl⟩ : ∃ z, x = χ₁ z := ⟨χ₁.symm x, (χ₁.apply_symm_apply x).symm⟩
      rw [← hY'X' _ hxU, Diffeotopy.timeSlice_symm,
        VectorField.mpullback_apply_eq_iff (χ₁.symm.isInvertible_mfderiv (by simp)), hXz]
      refine ((VectorField.mpullback_apply_eq_iff (χ₁.isInvertible_mfderiv (by simp)) _ _).2
        ?_).symm
      rw [χ₁.symm_apply_apply]
      exact χ₁.mfderiv_apply_mfderiv_symm_apply (by simp) z _
    · rw [Function.comp_apply, hχ₁symm, hfz, Function.comp_apply, χ₁.apply_symm_apply,
        hg'U x hxU]
  · -- The barrier on `C₀ ∪ C₁`.
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ | ⟨s, hs⟩ := exists_collaredConcat_eq ft (fun t ↦ ft 1 ∘ χ.symm.timeSlice t) t
    · rw [hs]
      exact hHC s x hx
    · rw [hs, Function.comp_apply, Diffeotopy.timeSlice_apply]
      refine hHC 1 _ ?_
      by_cases hx₀ : x ∈ C₀
      · -- `χ_s` maps the complement of `C₀` to itself, so its inverse maps `C₀` into `C₀`.
        by_contra h
        have h₀ : χ.symm (s, x) ∉ C₀ := fun h₀ ↦ h (.inl h₀)
        have := hχC₀ s _ h₀
        rw [Diffeotopy.apply_symm_apply_mk] at this
        exact h₀ (this ▸ hx₀)
      · rw [χ.symm_apply_eq_self_iff.2 (hχC₀ s x hx₀)]
        exact hx

end IsWeinsteinStructure

end SymplecticGeometry

end
