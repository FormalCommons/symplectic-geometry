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
import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LiouvilleField
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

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
already has the form `ω`, so that no Moser step is needed.

## Main results

In the namespace `SymplecticGeometry.IsWeinsteinStructure`:

* `exists_isWeinsteinHomotopy_field_function_eq_nhdsSet_of_subset_stableSet`: the Weinstein
  homotopy with fixed form near a disc in a stable set.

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
steps: that of the constant family of `f`, from the first term above the thickening on, as in the
proof of `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhdsSet`.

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
  have hX'₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'₀) := fun x ↦
    contMDiffAt_tangentBundle_opens_iff.2 ((contMDiffAt_tangentBundle_opens_iff
      (g := Opens.inclusion hU₀) (V := X'₀)).1 ((hX' _).comp x (contMDiff_inclusion hU₀ x)))
  have hX'₀ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal ω).val X'₀ := by
    have h := hX'ω.mpullback (contMDiff_inclusion hU₀) (hX'.of_le (by simp))
      (hX'₀.mdifferentiable (by simp)) fun x ↦ mfderiv_inclusion_apply hU₀ x _
    have hval : (Subtype.val : U → M) ∘ Opens.inclusion hU₀ = Subtype.val :=
      Set.val_comp_inclusion hU₀
    rwa [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ contMDiff_subtypeVal hval] at h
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
  -- One regular barrier for both steps: that of the constant family, above the thickening.
  obtain ⟨B, hB⟩ := ((hΔc.image hf.continuous).isBounded.thickening (δ := ε)).bddAbove
  obtain ⟨c, hc⟩ := (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier
  obtain ⟨N₀, hN₀⟩ := (hc.eventually_le (B + 1)).exists_forall_of_atTop
  have hbar {g : unitInterval → M → ℝ}
      (hg : ∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (g t) (c (k + N₀) 0)) :
      IsRegularBarrier E g fun k _ ↦ c (k + N₀) 0 :=
    ⟨fun _ ↦ contMDiff_const, fun _ ↦ (hc.strictMono 0).comp (strictMono_id.add_const N₀),
      fun C ↦ ((tendsto_add_atTop_nat N₀).eventually (hc.eventually_le C)).mono fun _ hk _ ↦
        hk 0, hg⟩
  have hH := hY.trans hG rfl rfl hG0.symm (hbar fun k _ ↦ hc.isRegularValue _ 0)
    (hbar fun k t ↦ hreg _ (hc.isRegularValue _ 0)
      (fun h ↦ by linarith [hB h, hN₀ (k + N₀) (by omega) 0]) t) fun _ ↦ rfl
  have hω : collaredConcat (fun _ : unitInterval ↦ ω) (fun _ ↦ ω) = fun _ ↦ ω :=
    funext fun _ ↦ by simp [collaredConcat_def]
  rw [hω] at hH
  set Xt := collaredConcat Y fun _ ↦ Y 1
  set ft := collaredConcat (fun _ ↦ f) G
  have hcases (t : unitInterval) :
      (∃ s, Xt t = Y s ∧ ft t = f) ∨ (Xt t = Y 1 ∧ ∃ s, ft t = G s) := by
    simp only [Xt, ft, collaredConcat_def]
    split_ifs
    exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨rfl, _, rfl⟩]
  have hCU₀ : C₁ ∪ C₂ ⊆ U₀ := union_subset hC₁U fun x hx ↦ (hC₂U hx).1
  refine ⟨Xt, ft, hH, by simp [Xt, hY0], by simp [ft], C₁ ∪ C₂, hC₁.union hC₂,
    hCU₀.trans hU₀, fun t ↦ ?_, O' ∩ N, hO'.inter hN,
    fun x hx ↦ ⟨hLO' (.inl hx), hLN hx⟩, inter_subset_right, fun t ↦ ?_, ?_, fun t ↦ ?_,
    fun c hc hcε t ↦ ?_⟩
  · have hC₁' : (C₁ ∪ C₂)ᶜ ⊆ C₁ᶜ := compl_subset_compl.2 subset_union_left
    have hC₂' : (C₁ ∪ C₂)ᶜ ⊆ C₂ᶜ := compl_subset_compl.2 subset_union_right
    rcases hcases t with ⟨s, hX, hf⟩ | ⟨hX, s, hf⟩ <;> rw [hX, hf]
    exacts [⟨(hC₁X s).mono hC₁', eqOn_refl _ _⟩, ⟨(hC₁X 1).mono hC₁', (hGC s).mono hC₂'⟩]
  · rcases hcases t with ⟨s, hX, hf⟩ | ⟨hX, s, hf⟩ <;> rw [hX, hf]
    exacts [⟨(hO'X s).mono inter_subset_left, eqOn_refl _ _⟩,
      ⟨(hO'X 1).mono inter_subset_left, hGO s⟩]
  · filter_upwards [hY1, hG1] with x hx hx'
    simp only [Xt, ft, collaredConcat_one]
    exact ⟨hx, hx'⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hcases t with ⟨s, -, hf⟩ | ⟨-, s, hf⟩ <;> rw [hf]
    · exact hU₀S (hCU₀ hx)
    · by_cases hx₂ : x ∈ C₂
      · exact himg s ⟨x, hx₂, rfl⟩
      · rw [hGC s hx₂]
        exact hU₀S (hCU₀ hx)
  · rcases hcases t with ⟨s, -, hf⟩ | ⟨-, s, hf⟩ <;> rw [hf]
    exacts [hc, hreg c hc hcε s]

end IsWeinsteinStructure

end SymplecticGeometry

end
