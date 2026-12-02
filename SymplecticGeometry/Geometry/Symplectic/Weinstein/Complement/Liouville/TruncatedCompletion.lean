/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Completion
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# The truncated completion of the region outside a thin tube

This file puts together the pieces of Giroux's Proposition 5 in the abstract setting of
`Complement/Liouville/Pullback.lean`: a tube `Ψ` over a compact base `B`, a section `s` of the
power bundle vanishing exactly on the image of the zero section, and the function `h` and radius
`r₁` of Giroux's Lemma 7
(`SymplecticGeometry.PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`), taken
as hypotheses. On a compact manifold `M` it gives a compact strong filling `W` with a continuous
map `q : W → M`, a diffeomorphism `Ψ'` of the charted interior of `W` onto the complement
`nonzeroOpens hs` of the zero set of `s`, along which `q` is the inclusion, which pulls `σ` back
to the form of `W` and the corrected primitive `λ' = zeroSetPrimitive α k hα hs - dh` back to the
primitive `ι_Y σ_W` of `W`, and a diffeomorphism `e` of the boundary of `W` with the circle
bundle `S`, along which `q` is the image under `Ψ` of the zero section.

The construction: the function `F` of
`SymplecticGeometry.PowerBundle.exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos`, a
radius `0 < ε < r₁ / 4` with `π k ε² < 1`, and the region `W_ε = {F ≤ (r₁ / 4)² - ε²}` outside
the open tube of radius `ε`, a compact strong filling
(`isStrongFilling_correctedLiouvilleField_scalarRegularSublevel`, `compactSpace_sublevel`) with
boundary `S` (`tubeSliceDiffeomorph`). Its inclusion into `M`, with `tubeSliceDiffeomorph`, gives
the gluing data of `Complement/Liouville/Pullback.lean` (`exists_isStrongFilling_tubeExterior`),
which `Complement/DiscBundle/Symplectic.lean` uses as well. Then `W` is the truncation
`{completionHeight ≤ T}` of the completion of `W_ε`, `T = -log (1 - π k ε²)`, a compact strong
filling (`IsStrongFilling.isStrongFilling_setOf_completionHeight_le`); `q` is `truncationMap`
for the inclusion of `W_ε` in `M`, `Ψ'` is `truncationInteriorDiffeomorph`, and `e` is the
inverse of `IsStrongFilling.truncationBoundaryDiffeomorph` followed by the inverse of
`tubeSliceDiffeomorph`. The restriction `H` of `completionHeight` to `W` is a height on it: it
is `T` on the boundary, less than `T` on the interior, and it grows at unit rate along the field
of `W` where it is nonnegative
(`IsStrongFilling.mvfderiv_completionHeight_comp_subtypeVal_of_nonneg`).

## Main definitions

* `SymplecticGeometry.HasCollapsingFilling`: an open set `O` of `M` with a one-form is the
  interior of a compact strong filling with `U = univ` and a height, whose boundary is a given
  manifold `S` collapsed onto `M` by a given map `g : S → M`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplecticMap.eval₂_mfderiv_eq_of_mpullback_eq`: on the interior of
  such a filling, `Ψ` carries the field `Y` to the field `σ`-dual to `η`.
* `SymplecticGeometry.PowerBundle.exists_isStrongFilling_tubeExterior`: the region `W_ε` with
  its inclusion into `M` and the diffeomorphism of its boundary with `S`.
* `SymplecticGeometry.PowerBundle.exists_isStrongFilling_interior_diffeomorph_nonzeroOpens`: the
  compact strong filling `W` with the maps `q`, `e` and `Ψ'` and the height `H`, as
  `HasCollapsingFilling`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof
  of Proposition 5.
-/

public section

open Bundle Set Filter TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

universe u

namespace SymplecticGeometry

section CollapsingFilling

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [TopologicalSpace S] [ChartedSpace HS S]

/-- **A compact filling of an open set that collapses onto a boundary map.** For a two-form `σ`
on `M`, an open set `O` of `M` with a one-form `η` on it, a manifold `S` modelled on `IS` and a
map `g : S → M`: there are a compact manifold `W` with boundary, modelled on the half-space of
dimension `n + 1` and in the universe of `M`, a form `σ_W` and a field `Y` making `W` a strong
filling with `U = univ`, a continuous map `q : W → M`, a diffeomorphism `e` of `∂W` onto `S`, a
diffeomorphism `Ψ` of the charted interior of `W` onto `O`, a real `T` and a function
`H : W → ℝ` such that
* `q` is `Ψ` on the interior;
* `Ψ` pulls the restriction of `σ` to `O` back to the restriction of `σ_W`;
* `Ψ` pulls `η` back to the restriction of `ι_Y σ_W` to the interior;
* on the boundary, `q x = g (e x)`;
* `H` is a height on `W`: `0 < T`, `H` is smooth, equal to `T` on the boundary and less than
  `T` on the interior, and its derivative along `Y` is `1` wherever `H ≥ 0`.

Giroux's Proposition 5 gives this for the complement `O` of a zero set, with `η` the corrected
primitive and `g` the projection of the circle bundle `S` to the zero set; the height is not in
his statement. -/
def HasCollapsingFilling (n : ℕ) (σ : SmoothTwoForm I M) (O : TopologicalSpace.Opens M)
    (η : SmoothForm I O ℝ 1) (IS : ModelWithCorners ℝ ES HS) (g : S → M) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
    (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
    (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
    (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, IS⟯ S)
    (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O) (T : ℝ) (H : W → ℝ),
    IsStrongFilling σW univ Y ∧
    (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
    SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback Subtype.val
        ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
      (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ ∧
    mpullback (𝓡 (n + 1)) I Ψ η.val =
      mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y σW.val) ∧
    (∀ x : (𝓡∂ (n + 1)).boundary W, q x = g (e x)) ∧
    0 < T ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ H ∧
    (∀ x : (𝓡∂ (n + 1)).boundary W, H x = T) ∧
    (∀ x : (𝓡∂ (n + 1)).interior W, H x < T) ∧
    ∀ x, 0 ≤ H x → mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1

/-- The defining property of `HasCollapsingFilling`. -/
theorem hasCollapsingFilling_def {n : ℕ} {σ : SmoothTwoForm I M} {O : TopologicalSpace.Opens M}
    {η : SmoothForm I O ℝ 1} {IS : ModelWithCorners ℝ ES HS} {g : S → M} :
    HasCollapsingFilling n σ O η IS g ↔
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W)
        (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x) (q : C(W, M))
        (e : (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, IS⟯ S)
        (Ψ : (𝓡∂ (n + 1)).interior W ≃ₘ⟮𝓡 (n + 1), I⟯ O) (T : ℝ) (H : W → ℝ),
        IsStrongFilling σW univ Y ∧
        (∀ x : (𝓡∂ (n + 1)).interior W, q x = Ψ x) ∧
        SmoothTwoForm.IsSymplecticMap
          (SmoothForm.mpullback Subtype.val
            ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
          (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ ∧
        mpullback (𝓡 (n + 1)) I Ψ η.val =
          mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val (RoughForm.interior Y σW.val) ∧
        (∀ x : (𝓡∂ (n + 1)).boundary W, q x = g (e x)) ∧
        0 < T ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ H ∧
        (∀ x : (𝓡∂ (n + 1)).boundary W, H x = T) ∧
        (∀ x : (𝓡∂ (n + 1)).interior W, H x < T) ∧
        ∀ x, 0 ≤ H x → mvfderiv (𝓡∂ (n + 1)) H x (Y x) = 1 :=
  Iff.rfl

/-- `HasCollapsingFilling` depends on the boundary map only through its values: it passes to a
map `g'` equal to `g` at every point. -/
theorem HasCollapsingFilling.congr {n : ℕ} {σ : SmoothTwoForm I M}
    {O : TopologicalSpace.Opens M} {η : SmoothForm I O ℝ 1} {IS : ModelWithCorners ℝ ES HS}
    {g g' : S → M} (hF : HasCollapsingFilling n σ O η IS g) (hg : ∀ x, g x = g' x) :
    HasCollapsingFilling n σ O η IS g' :=
  funext hg ▸ hF

/-- Let `Ψ` be a local diffeomorphism of the charted interior of a manifold `W` with corners into
an open set `O` of `M`, symplectic for the restrictions of `σ_W` and `σ`, that pulls a one-form `η`
on `O` back to the restriction of `ι_Y σ_W`. Then at each interior point `x`, the vector
`dΨ (Y x)` is `σ`-dual to `η`: `σ_{Ψ x}(dΨ (Y x), v) = η_{Ψ x}(v)` for every tangent vector `v` of
`M` at `Ψ x`. -/
theorem _root_.TauCeti.SmoothTwoForm.IsSymplecticMap.eval₂_mfderiv_eq_of_mpullback_eq
    {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] [FiniteDimensional ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W]
    [ChartedSpace HW W] [IsManifold IW ∞ W] {σ : SmoothTwoForm I M} {O : TopologicalSpace.Opens M}
    {η : SmoothForm I O ℝ 1} {σW : SmoothTwoForm IW W} {Y : Π x, TangentSpace IW x}
    {Ψ : IW.interior W → O} (hΨσ : SmoothTwoForm.IsSymplecticMap
      (SmoothForm.mpullback Subtype.val
        (IW.isLocalDiffeomorph_subtypeVal_interior (n := ∞)).contMDiff σW)
      (SmoothForm.mpullback (Subtype.val : O → M) contMDiff_subtypeVal σ) Ψ)
    (hprim : mpullback 𝓘(ℝ, EW) I Ψ η.val =
      mpullback 𝓘(ℝ, EW) IW Subtype.val (RoughForm.interior Y σW.val))
    (hΨ : IsLocalDiffeomorph 𝓘(ℝ, EW) I ∞ Ψ) (x : IW.interior W) (v : TangentSpace I (Ψ x : M)) :
    σ.eval₂ (Ψ x) (mfderiv 𝓘(ℝ, EW) I (fun x ↦ (Ψ x : M)) x (Y x)) v = η.val (Ψ x) ![v] := by
  obtain ⟨w, rfl⟩ := ((hΨ x).isInvertible_mfderiv (by simp)).surjective v
  have hsym := hΨσ.apply x (Y x) w
  rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val_apply,
    Manifold.mfderiv_subtype_val_apply] at hsym
  have hp := congrArg (fun β : RoughForm 𝓘(ℝ, EW) (IW.interior W) ℝ 1 ↦ β x ![w]) hprim
  simp only [mpullback_apply_one, RoughForm.interior_apply,
    ModelWithCorners.mfderiv_subtypeVal_interior] at hp
  -- `Manifold.mfderiv_subtype_val_comp_apply` is stated for `Subtype.val ∘ Ψ` and a tangent
  -- vector of the interior, while the goal has `fun x ↦ (Ψ x : M)` and `Y x`, a tangent vector
  -- of `W`: `rw` does not find its pattern, so the equation is stated here first.
  have hd : mfderiv 𝓘(ℝ, EW) I (fun x ↦ (Ψ x : M)) x (Y x) = mfderiv 𝓘(ℝ, EW) I Ψ x (Y x) :=
    Manifold.mfderiv_subtype_val_comp_apply (f := Ψ) (Y x)
  rw [hd, hsym]
  refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
  rw [ModelWithCorners.mfderiv_subtypeVal_interior, SmoothBundleForm.eval₂_apply]
  exact hp.symm

end CollapsingFilling

namespace PowerBundle

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] [CompactSpace B] {k : ℤ}
  {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

/-- There is a radius `0 < ε < r` with `π k ε² < 1`. -/
private theorem exists_pos_lt_and_pi_mul_sq_lt_one {r : ℝ} (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ε < r ∧ π * k * ε ^ 2 < 1 := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r ∧ π * k * ε ^ 2 < 1 :=
    nhdsWithin_le_nhds <| (eventually_lt_nhds hr).and <|
      (((continuous_const.mul ((continuous_pow 2))).tendsto 0).eventually
        (eventually_lt_nhds (by simp : π * k * (0 : ℝ) ^ 2 < 1)))
  obtain ⟨ε, ⟨hεr, hkε⟩, hε⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, hεr, hkε⟩

/-! ### The tube hypotheses

The two theorems below share the following hypotheses, section variables that both include:
* `hn`: `E` has dimension `n + 1`;
* `hk`: `0 < k`;
* `hα`, `hασ`: `α` is a connection form on `P` with curvature `-2π σ`;
* `hcurv`, `hτ`: `τ` is a nondegenerate form on `B`, and `k` times the curvature of the
  pulled-back connection is `-2π k τ`;
* `hΨ`: the tube `Ψ` is symplectic on its source, from the model form to `σ`;
* `hs`, `h0`, `hzero`: the section `s` is smooth and vanishes exactly on the image under `Ψ`
  of the zero section;
* `hσ`: `σ` is nondegenerate on `nonzeroOpens hs`;
* `hh`: the function `h` is smooth on `nonzeroOpens hs`;
* `hr₁`, `hbandr`, `hprim`: `0 < r₁`, the pairs `(φ, r)` with `|r| < r₁` lie in
  `polarQuotientOpens`, and at those with `0 < r < r₁` the map `tubePolarMap` pulls
  `λ' = zeroSetPrimitive α k hα hs - dh` back to `spherePrimitive`, as in Giroux's Lemma 7
  (`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`). -/

variable {n : ℕ}
  (hn : Module.finrank ℝ E = n + 1)
  (hk : 0 < k) (hα : IsCircleConnectionForm α) (hασ : hα.curvature = -(2 * π) • σ)
  {τ : SmoothForm IB B ℝ 2}
  (hcurv : (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
  (hτ : SmoothTwoForm.IsNondegenerate τ)
  (hΨ : SmoothTwoForm.IsSymplecticMapOn
      (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
        contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
      Ψ.source)
  (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
    fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
  (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
  (hzero : ∀ x, s x = 0 → ∃ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = x)
  (hσ : SmoothTwoForm.IsNondegenerate
    (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
  {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ} (hr₁ : 0 < r₁)
  (hbandr : {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
        polarQuotientOpens Ψ hs h0)
  (hprim : ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
              (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])

include hn hk hα hασ hcurv hτ hΨ hs h0 hzero hσ hh hr₁ hbandr hprim

/-- **The region outside a thin tube, glued to the tube.** Under the tube hypotheses of
this section, there are a compact manifold `W` with
boundary, modelled on the half-space of dimension `n + 1`, a strong filling `(W, σ_W, Y)` with
`U = univ`, a radius `0 < ε < r₁` with `π k ε² < 1`, a continuous map `ι : W → M` with values in
`nonzeroOpens hs` and a diffeomorphism `e` of the circle bundle `S` of
`PowerBundle (f *ᵖ P) k` onto the boundary of `W` such that
* `Ψ` is defined at `discBundlePolar (φ, r)` for `0 ≤ r ≤ ε`, and `(φ, r)` lies in
  `polarQuotientOpens` for `0 < r ≤ ε`;
* `ι (e φ) = Ψ (discBundlePolar (φ, ε))`, and on the collar `ι` sends the point at time `t` over
  `e φ` to `Ψ (discBundlePolar (φ, radialRadius k ε t))`, where that radius is `< r₁`;
* `ι` is injective, misses the image under `Ψ` of the open band `0 < r < ε`, and its range
  together with that image covers `nonzeroOpens hs`;
* as a map to `nonzeroOpens hs`, `ι` is smooth, pulls the restriction of `σ` back to `σ_W`, and
  its differential sends `Y` to the corrected Liouville field `correctedLiouvilleField`. -/
theorem exists_isStrongFilling_tubeExterior :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
      (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : CompactSpace ((𝓡∂ (n + 1)).boundary W))
      (σW : SmoothTwoForm (𝓡∂ (n + 1)) W) (Y : Π x, TangentSpace (𝓡∂ (n + 1)) x)
      (hW : IsStrongFilling σW univ Y) (ι : C(W, M)) (ε : ℝ) (_ : 0 < ε) (_ : π * k * ε ^ 2 < 1)
      (_ : ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
      (e : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
      (_ : ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
      (hι : ∀ p, ι p ∈ nonzeroOpens hs)
      (_ : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0) (_ : ε < r₁)
      (_ : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
      (_ : Function.Injective ι)
      (_ : ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
      (_ : ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
      (hιs : ContMDiff (𝓡∂ (n + 1)) I ∞ fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)),
      SmoothForm.mpullback _ hιs
          (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ) =
        σW ∧
      ∀ p, mfderiv (𝓡∂ (n + 1)) I (fun p ↦ (⟨ι p, hι p⟩ : nonzeroOpens hs)) p (Y p) =
        correctedLiouvilleField k α hα hs hσ hh ⟨ι p, hι p⟩ := by
  obtain ⟨F, hF, -, -, hFε⟩ := exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos f hk hα
    hcurv hτ hΨ hs h0 hσ hh hr₁ hbandr hprim
  obtain ⟨ε, hε, hε4, hkε⟩ := exists_pos_lt_and_pi_mul_sq_lt_one (k := k) (div_pos hr₁ four_pos)
  have hεr : ε < r₁ := by linarith
  obtain ⟨hsub, hlevel, hXF, hc⟩ := hFε ε hε hε4
  set c := (r₁ / 4) ^ 2 - ε ^ 2
  -- The points `(φ, r)` with `0 ≤ r ≤ ε` lie in the band, hence in `polarQuotientOpens`.
  have hband' (φ) {r : ℝ} (hr : r ∈ Icc 0 ε) : (φ, r) ∈ polarQuotientOpens Ψ hs h0 :=
    hbandr (show |r| < r₁ by rw [abs_of_nonneg hr.1]; linarith [hr.2])
  have hεS (φ) : (φ, ε) ∈ polarQuotientOpens Ψ hs h0 := hband' φ ⟨hε.le, le_rfl⟩
  have hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0 :=
    fun φ r hr ↦ hband' φ ⟨hr.1.le, hr.2⟩
  have hsrc : ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source :=
    fun φ r hr ↦ (mem_polarQuotientOpens.1 (hband' φ hr)).2.1
  -- The region `W_ε = {F ≤ c}` outside the open tube of radius `ε`, a compact strong filling.
  let _ := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
  have _ := isManifold_scalarRegularSublevel hc hn (by simp) hF
  set e₀ := tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel
  have _ : CompactSpace ((𝓡∂ (n + 1)).boundary {x | F x ≤ c}) := e₀.toHomeomorph.compactSpace
  have _ : CompactSpace {x | F x ≤ c} := compactSpace_sublevel f hs hsub h0 hzero hε hsrc
  set hW := isStrongFilling_correctedLiouvilleField_scalarRegularSublevel hn hk.ne' hα hασ hs hσ
    hh hF hc hXF
  -- Its inclusion `ι` into `M`.
  let ι : C({x | F x ≤ c}, M) :=
    ⟨fun p ↦ ((p : nonzeroOpens hs) : M), continuous_subtypeVal.comp continuous_subtypeVal⟩
  have hι (p : {x | F x ≤ c}) : ι p ∈ nonzeroOpens hs := (p : nonzeroOpens hs).property
  have he (φ) : ι (e₀ φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) :=
    coe_tubeSliceDiffeomorph_apply f hn hs h0 hF hc hε hεS hlevel φ
  have hιY (p : {x | F x ≤ c}) :
      mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | F x ≤ c} → nonzeroOpens hs) p
        (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val
          (correctedLiouvilleField k α hα hs hσ hh) p) =
        correctedLiouvilleField k α hα hs hσ hh p :=
    VectorField.mfderiv_apply_mpullback (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      (hF.of_le (by simp)) hc hn p) _
  -- The `rfl` argument below: read as a map to `nonzeroOpens hs`, `ι` is `Subtype.val`, so it
  -- pulls the restriction of `σ` back to the form of `W_ε` by definition of that form.
  exact ⟨{x | F x ≤ c}, inferInstance, _, inferInstance, inferInstance, inferInstance,
    inferInstance, _, _, hW, ι, ε, hε, hkε, hsrc, e₀, he, hι, hpq, hεr,
    coe_collarFlow_tubeSliceDiffeomorph f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr hprim hF hc
      hXF hε hεr hεS hlevel,
    Subtype.val_injective.comp Subtype.val_injective, coe_sublevel_ne_discBundlePolar f hs hsub,
    mem_range_coe_sublevel_or_exists_discBundlePolar_eq f hs hsub,
    contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hF, rfl, hιY⟩

/-- **The truncated completion of the region outside a thin tube.** Over a compact base `B`,
on a compact, Hausdorff, boundaryless `M` of dimension `n + 1`, with `0 < k`, `α` a connection
form of curvature `-(2π) σ` and `Ψ` a tube around `f` pulling `σ` back to the model form, let
`s` be a smooth section of `PowerBundle P k` vanishing exactly at the images under `Ψ` of the
zero section, with `σ` nondegenerate on `nonzeroOpens hs`, and let `h` and `r₁ > 0` be as in
Giroux's Lemma 7 (`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`): the band
`|r| < r₁` lies in `polarQuotientOpens`, and on its part `0 < r < r₁` the corrected primitive
`λ' = zeroSetPrimitive α k hα hs - dh` pulls back along `tubePolarMap` to the model primitive.
Then `nonzeroOpens hs`, with `λ'`, has a compact filling (`HasCollapsingFilling`) whose
boundary is the circle bundle `S` of `PowerBundle (f *ᵖ P) k`, collapsed onto `M` by
`φ ↦ Ψ (discBundlePolar (φ, 0))`, the image of the zero section over the base point of `φ`.
Its height `H` is the restriction of `completionHeight` to the truncation. -/
theorem exists_isStrongFilling_interior_diffeomorph_nonzeroOpens :
    HasCollapsingFilling n σ (nonzeroOpens hs)
      (zeroSetPrimitive α k hα hs - mextDerivₗ I 0 (SmoothForm.ofFunction
        ⟨h ∘ Subtype.val, hh.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property⟩))
      (IB.prod (𝓡 1)) fun φ ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, 0)) := by
  rw [hasCollapsingFilling_def]
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  obtain ⟨W, _, _, _, _, _, _, σW, Y, hW, ι, ε, hε, hkε, hsrc, e₀, he, hι, hpq, hεr, hcollar,
    hιinj, hband, hcover, hιs, hισ, hιY⟩ := exists_isStrongFilling_tubeExterior f hn hk hα hασ
    hcurv hτ hΨ hs h0 hzero hσ hh hr₁ hbandr hprim
  -- The truncation `{completionHeight ≤ T}` of the completion of `W`.
  have hT₀ := neg_log_one_sub_pi_mul_sq_pos hk' hε hkε
  have hT := hT₀.le
  let _ := hW.truncationChartedSpace hT
  have _ := hW.isManifold_truncationChartedSpace hT
  refine ⟨{z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}, inferInstance,
    hW.truncationChartedSpace hT, hW.isManifold_truncationChartedSpace hT,
    inferInstance, _, _, truncationMap f hW ι e₀.toHomeomorph hk hε.le hkε hsrc he _,
    (hW.truncationBoundaryDiffeomorph hT).symm.trans e₀.symm,
    truncationInteriorDiffeomorph f hW ι hk hkε hsrc e₀ he hs h0 hι hpq hε
      (isLocalDiffeomorphAt_of_mpullback_nonzeroOpens hn hW hι hιs hισ) hεr hcollar hιinj
      hband hcover, _, hW.completionHeight ∘ Subtype.val,
    hW.isStrongFilling_setOf_completionHeight_le hT, fun x ↦ ?_,
    isSymplecticMap_truncationInteriorDiffeomorph f hn hk hα hασ hcurv hτ hΨ hs h0 hσ hh hbandr
      hprim hW ι hε hkε hsrc e₀ he hι hιs hισ hιY hεr hcollar hpq hιinj hband hcover,
    mpullback_truncationInteriorDiffeomorph_correctedPrimitive f hn hk hα hασ hcurv hτ hΨ hs h0 hσ
      hh hbandr hprim hW ι hε hkε hsrc e₀ he hι hιs hισ hιY hεr hcollar hpq hιinj hband hcover,
    fun x ↦ ?_, hT₀,
    hW.contMDiff_completionHeight.comp (contMDiff_subtypeVal_scalarRegularSublevel
      (IsStrongFilling.isRegularValue_completionHeight hT) finrank_euclideanSpace_fin (by simp)
      hW.contMDiff_completionHeight),
    fun x ↦ ?_, fun x ↦ (IsStrongFilling.mem_interior_setOf_completionHeight_le_iff (h := hW) hT
      x.val).1 x.property,
    fun x hx ↦ IsStrongFilling.mvfderiv_completionHeight_comp_subtypeVal_of_nonneg hT hx⟩
  · rw [coe_truncationInteriorDiffeomorph]
    exact (coe_truncationInteriorMap_apply f hW ι e₀.toHomeomorph hk hε.le hkε hsrc he hs h0 hι hpq
      hT le_rfl x).symm
  · obtain ⟨y, rfl⟩ := (hW.truncationBoundaryDiffeomorph hT).surjective x
    refine (truncationMap_apply f hW ι e₀.toHomeomorph hk hε.le hkε hsrc he _ _).trans ?_
    refine (congrArg (completionMap f hW ι e₀.toHomeomorph hk hε.le hkε hsrc he)
      (hW.coe_truncationBoundaryDiffeomorph_apply hT y)).trans ?_
    refine (completionMap_completionEnd f hW ι e₀.toHomeomorph hk hε.le hkε hsrc he hT y).trans ?_
    rw [radialRadius_neg_log hkε]
    simp
  · -- The boundary of the truncation is the slice `{T} × ∂W` of the end, the level `T`.
    exact (IsStrongFilling.setOf_completionHeight_eq (h := hW)
      (by linarith [hW.collarWidth_pos])).ge
      ((IsStrongFilling.boundary_setOf_completionHeight_le hT).le x.property)

end PowerBundle

end SymplecticGeometry

end
