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
import SymplecticGeometry.Geometry.Manifold.MFDeriv.UniqueDifferential
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens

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

## Main results

In the namespace `SymplecticGeometry.IsWeinsteinStructure`:

* `exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet`: the Weinstein
  homotopy with fixed form near a disc in a stable set.
* `mfderiv_apply_eq_of_forall_image_closedBall_eq`: a map that fixes the disc pointwise, and is
  differentiable there, has a differential that fixes `X` along the disc;
  `mpullback_apply_eq_of_forall_image_closedBall_eq` is the same for the pullback of a field
  along a diffeomorphism.
* `exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet`: the Moser step, a diffeotopy
  that changes the local form to `ω` near the disc.
* `exists_diffeotopy_isLiouvilleVectorField_mpullback_of_image_ball_subset_stableSet`: the local
  structure pulled back along that diffeotopy, in the form that the first result takes.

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

They are glued by `SymplecticGeometry.IsWeinsteinHomotopy.trans`, at one regular barrier for both
steps: a time-independent one, of regular values of `f` above the thickening
(`SymplecticGeometry.IsGeneralizedMorse.exists_strictMono_isRegularValue_gt` and
`SymplecticGeometry.isRegularBarrier_const`).

The Moser step applies `TauCeti.SmoothEmbedding.exists_diffeotopy_fix_eventually_mpullback_eq` on
the manifold `U`, with the disc as the compact set and `ι '' sphere 0 1 ∪ {p}` as the closed set
around which the forms agree, and extends the diffeotopy of `U` to `M` by the identity
(`TauCeti.Diffeotopy.exists_extend_of_isCompact`). Its time slices fix `X` along the disc: `X`
is tangent to the disc
(`SymplecticGeometry.IsWeinsteinStructure.mem_range_mfderiv_of_image_subset_stableSet`), the
maps are the identity on it, and the closed unit ball, being convex with nonempty interior, is a
set of unique differentiability at each of its points, the boundary sphere included
(`UniqueMDiffWithinAt.mfderiv_apply_eq_of_eqOn_comp`).

For the pullback of a local structure, `ι` on a ball of radius `r' > 1` is bundled as a smooth
embedding into `U` (`TauCeti.SmoothEmbedding.codRestrict`). The pulled-back field is compared on
`U` and on `M` through `TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`, and the
gradient-like property of `X'` for `f'` on `U` is pulled back along the time-one map and carried
to `M` by `SymplecticGeometry.IsGradientLike.isGradientLikeAt_of_isLocalDiffeomorphAt`.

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
  -- One regular barrier for both steps: a time-independent one, of regular values of `f` above
  -- the thickening.
  obtain ⟨B, hB⟩ := ((hΔc.image hf.continuous).isBounded.thickening (δ := ε)).bddAbove
  obtain ⟨b, hb, hb', hbB, hbreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_gt hW.isProperMap B
  have hH := hY.trans hG rfl rfl hG0.symm (isRegularBarrier_const hb hb' fun k _ ↦ hbreg k)
    (isRegularBarrier_const hb hb' fun k ↦ hreg _ (hbreg k) fun h ↦ (hbB k).not_ge (hB h))
    fun _ ↦ rfl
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
  · rcases hft t with hf | ⟨s, hf⟩ <;> rw [hf]
    exacts [hc, hreg c hc hcε s]

/-- **A map fixing a disc in a stable set fixes the Liouville field along it.** Let `(ω, X, f)`
be a Weinstein structure, `p` a nondegenerate critical point of `f`, and `ι : F → M` a smooth
embedding with `finrank ℝ F` the Morse index of `p` and `ι '' ball 0 r ⊆ hW.flow.stableSet p` for
some `1 < r`. Let `Φ : M → M` be differentiable at the points of the disc
`Δ = ι '' closedBall 0 1`, with `Φ x = x` at those points. Then the differential of `Φ` at each
point `x` of `Δ` maps `X x` to itself. -/
theorem mfderiv_apply_eq_of_forall_image_closedBall_eq (hW : IsWeinsteinStructure ω X f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {Φ : M → M}
    (hΦ : ∀ x ∈ ι '' closedBall 0 1, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x)
    (hΦΔ : ∀ x ∈ ι '' closedBall 0 1, Φ x = x) :
    ∀ x ∈ ι '' closedBall 0 1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (X x) = X x := by
  rintro _ ⟨z, hz, rfl⟩
  -- `X (ι z)` is tangent to the disc, and `Φ ∘ ι = ι` on the closed ball, which is a set of
  -- unique differentiability at each of its points.
  have hιz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι z :=
    hι.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ := hW.mem_range_mfderiv_of_image_subset_stableSet hp hk hιz
    (hι.isImmersion.mfderiv_injective (by simp) z)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr))) hιp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, F) (closedBall (0 : F) 1) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_convex
      (convex_closedBall 0 1) (by simp [interior_closedBall]) (subset_closure hz))
  rw [← hv]
  exact UniqueMDiffWithinAt.mfderiv_apply_eq_of_eqOn_comp hu hz (hΦ _ ⟨z, hz, rfl⟩)
    hιz.hasMFDerivAt.hasMFDerivWithinAt hιz.hasMFDerivAt.hasMFDerivWithinAt
    (fun y hy ↦ hΦΔ _ ⟨y, hy, rfl⟩) v

/-- **The pullback of a field along a map fixing a disc in a stable set.** With the hypotheses of
`mfderiv_apply_eq_of_forall_image_closedBall_eq`, for a diffeomorphism `Φ` of `M`, the pullback
`Φ^* Y'` of every field `Y'` with `Y' = X` at the points of the disc `Δ = ι '' closedBall 0 1`
equals `X` at those points. -/
theorem mpullback_apply_eq_of_forall_image_closedBall_eq (hW : IsWeinsteinStructure ω X f)
    {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) (Φ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hΦΔ : ∀ x ∈ ι '' closedBall 0 1, Φ x = x)
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY' : ∀ x ∈ ι '' closedBall 0 1, Y' x = X x) :
    ∀ x ∈ ι '' closedBall 0 1, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ Y' x = X x := by
  intro x hx
  rw [VectorField.mpullback_apply_eq_iff (Φ.isInvertible_mfderiv (by simp)), hΦΔ x hx, hY' x hx]
  exact hW.mfderiv_apply_eq_of_forall_image_closedBall_eq hp hk hι hr hιp
    (fun y _ ↦ Φ.contMDiff.mdifferentiable (by simp) y) hΦΔ x hx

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
`r` and `Δ = ι '' closedBall 0 1 ⊆ U` be as in
`exists_diffeotopy_mpullback_eq_of_image_ball_subset_stableSet`. Let `(ω', X', f')` be a local
structure on `U`: `ω'` a closed two-form on `U`, `X'` a smooth Liouville field of `ω'` on `U`,
gradient-like for `f'` on the manifold `U`, `f'` smooth on `U` and `Y'` a field on `M` equal to
`X'` on `U`. Suppose that `Y' = X` and `f' = f` at the points of `Δ`, that `ω' = ω|U`, `Y' = X`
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
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {U : Opens M} (hΔU : ι '' closedBall 0 1 ⊆ U)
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
  have hX₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X₂) := by
    have h := Ψ₁.isLocalDiffeomorph.contMDiffOn_mpullback (t := univ)
      hX'.contMDiffOn (m := (⊤ : ℕ∞)) (by simp)
    rwa [preimage_univ, contMDiffOn_univ] at h
  have hX₂ψ (y : U) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ₁ y (X₂ y) = X' (Ψ₁ y) :=
    VectorField.mfderiv_apply_mpullback (Ψ₁.isInvertible_mfderiv (by simp)) X'
  have hY₁ (y : U) : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) χ₁ Y' y =
      (X₂ y : TangentSpace 𝓘(ℝ, E) (y : M)) := by
    refine (VectorField.mpullback_apply_eq_iff (χ₁.isInvertible_mfderiv (by simp)) Y' _).2 ?_
    refine (mfderiv_apply_of_subtype_val_comp_eq hχΨ₁ (X₂ y)).symm.trans ?_
    rw [hX₂ψ, ← hY'X' _ (Ψ₁ y).property, hχ₁U]
  -- The open set `U₁` on which `Ψ₁^* ω' = ω|U`.
  obtain ⟨W, hWo, hKW, hWω⟩ := mem_nhdsSet_iff_exists.1 hΨω
  let U₁ : Opens M := ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtypeVal _ hWo⟩
  have hU₁U : U₁ ≤ U := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hU₁ω (x : U) (hx : (x : M) ∈ U₁) :
      (SmoothForm.mpullback Ψ₁ Ψ₁.contMDiff ω').val x =
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val x := by
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hWω hy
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
    fun x hx ↦ ⟨⟨x, hΔU hx⟩, hKW hx, rfl⟩, hU₁U, hU₁ω, X₁, hX₁, hL₁,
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
  · have hid : χ₁ =ᶠ[𝓝 x] id := Filter.eventually_of_mem (hN₁.mem_nhds hx) fun y hy ↦ by
      rw [Diffeotopy.timeSlice_apply, hχN₁ 1 y hy, id]
    refine ⟨?_, ?_⟩
    · rw [VectorField.mpullback_apply_eq_self_of_eventuallyEq_id hid, hY'N x (hN₁N hx)]
    · rw [Diffeotopy.timeSlice_apply, hχN₁ 1 x hx, hf'N x (hN₁N hx)]

end IsWeinsteinStructure

end SymplecticGeometry

end
