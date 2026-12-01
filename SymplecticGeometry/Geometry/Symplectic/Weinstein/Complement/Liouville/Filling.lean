/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
public import TauCeti.Geometry.Manifold.RegularValue
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Descent
import SymplecticGeometry.Topology.VectorBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.OrthonormalFrame
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# The region outside a thin tube around the zero set

In the setting of Giroux's Lemma 7
(`SymplecticGeometry.PowerBundle.exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`), let
`h` be the function and `r₁` the radius that it gives, with the band `|r| < r₁` of `S × ℝ` inside
`polarQuotientOpens`, and `X' = correctedLiouvilleField` the Liouville field of the corrected
primitive `λ' = zeroSetPrimitive α k hα hs - dh` on the open submanifold `nonzeroOpens hs`, the
complement of the zero set of `s`. This file builds a smooth function `F` on `nonzeroOpens hs`,
positive only at points `Ψ (discBundlePolar (φ, r))` with `0 < r < r₁ / 4`. For `c = a - ε²` with
`a = (r₁ / 4)²` and `0 < ε < r₁ / 4`, its sublevel `{F ≤ c}` is the set of points outside the open
tube of radius `ε`, and its level `{F = c}` is the image of the slice `r = ε`, with `dF(X') > 0`
along it and `c` a regular value: the hypotheses of `isStrongFilling_scalarRegularSublevel` for
the sublevel `{F ≤ c}`.

The function `F` is the restriction of the descent
(`PowerBundle.exists_tsupport_subset_target_and_apply_discBundlePolar_eq`) of
`g₀ (φ, r) = a - r²` from the band `|r| < r₁`. Along `g = tubePolarMap` it is `a - r²` for
`0 < r ≤ r₁ / 4`, and at a point where it does not vanish it is a number in `[0, 1]` times
`g₀ (φ, r)`, so it is positive only where `r < r₁ / 4`. Since `c > 0`, the sublevel `{F ≤ c}` is
the complement of the image of `0 < r < ε` under `g`, and the level `{F = c}` is the image of the
slice `r = ε`. There, in the area coordinate
`t = π (a - F) = π r²`, the field `X'` has `dt(X') = π ε² - 1/k`
(`PowerBundle.mfderiv_correctedLiouvilleField_tubePolarMap`), so `dF(X') = (1/k - π ε²) / π`,
which is positive since `π k ε² < 1` on `polarQuotientOpens` and `k > 0`. In particular `dF` does
not vanish on the level, and `c` is a regular value of `F`.

For any smooth `F` on `nonzeroOpens hs` and regular value `c` with `dF(X') > 0` along `{F = c}`,
the sublevel `{F ≤ c}` is then a strong filling: `σ` is closed, since `-(2π) σ` is a curvature
(`IsCircleConnectionForm.isClosed_of_curvature_eq_smul`), hence so is its restriction, and `X'`
is a Liouville field of it
(`PowerBundle.isLiouvilleVectorField_correctedLiouvilleField`), so
`isStrongFilling_scalarRegularSublevel` applies. The theorem is stated for every such `F`, since
the function above is only given by an existential.

For any such `F`, regular value `c` and radius `ε > 0`, with `dim M = n + 1`, the slice `r = ε`
in `polarQuotientOpens` and the level `{F = c}` its image, the boundary of the sublevel
`{F ≤ c}` (Tau Ceti's `TauCeti.boundary_scalarRegularSublevel`) is diffeomorphic to the circle
bundle `S` by `φ ↦ Ψ (discBundlePolar (φ, ε))`. This map parametrizes the level, and it has a
left inverse, smooth near the level: the first coordinate of the inverse of the polar coordinates
`discBundlePolarPartialDiffeomorph` followed by `Ψ` (Mathlib's `PartialDiffeomorph.trans`). So
`TauCeti.boundaryScalarRegularSublevelDiffeomorphOfLeftInverse` gives the diffeomorphism.

If the sublevel `{F ≤ c}` is the set of points outside the open tube of radius `ε`, as above, then
read in `M` it is the set of points that are neither zeros of `s` nor images under `Ψ` of the
open disc bundle of radius `ε`, the points `v` with `‖v‖ < ε`. If the zeros of `s` are the
images of the zero section and the closed disc bundle of radius `ε` lies in the source of `Ψ`,
this is the complement of the image under `Ψ` of an open subset of its source, which is open,
so the sublevel is closed in `M`, and compact when `M` is. Its inclusion into `M` is a local
diffeomorphism at each point of its charted interior
(`TauCeti.isLocalDiffeomorphAt_coe_coe_scalarRegularSublevel`).

## Main results

* `SymplecticGeometry.PowerBundle.exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos`:
  the function `F`, its values on the tube, where it is positive, its sublevels and levels at
  `a - ε²`, the positivity of `dF(X')` along the levels, and their regularity.
* `SymplecticGeometry.PowerBundle.isStrongFilling_correctedLiouvilleField_scalarRegularSublevel`:
  such a regular sublevel, with the restriction of `σ` and the field `X'`, is a strong filling.
* `SymplecticGeometry.PowerBundle.tubeSliceDiffeomorph`: the diffeomorphism of `S` with the
  boundary of the sublevel `{F ≤ c}`, sending `φ` to `Ψ (discBundlePolar (φ, ε))`
  (`SymplecticGeometry.PowerBundle.coe_tubeSliceDiffeomorph_apply`).
* `SymplecticGeometry.PowerBundle.coe_sublevel_ne_discBundlePolar`,
  `SymplecticGeometry.PowerBundle.mem_range_coe_sublevel_or_exists_discBundlePolar_eq`: if the
  sublevel `{F ≤ c}` is the set of points outside the open tube of radius `ε`, then, read in `M`,
  it misses the open tube, and every point of `nonzeroOpens hs` lies in it or in the open tube.
* `SymplecticGeometry.PowerBundle.compactSpace_sublevel`: such a sublevel is compact when `M` is,
  the zeros of `s` are the images of the zero section, and the closed disc bundle of radius `ε`
  lies in the source of `Ψ`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof
  of Proposition 5.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ x, Nonempty (P x)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
    (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

/-- **The height function outside a thin tube.** Over a compact base and for a Hausdorff `M`,
with `0 < k`, let `h` and `r₁ > 0` be as Giroux's Lemma 7
(`exists_zeroSetPrimitive_sub_mfderiv_eq_spherePrimitive`) gives them: the band `|r| < r₁` lies
in `polarQuotientOpens`, and on its part `0 < r < r₁` the pull-back of
`λ' = zeroSetPrimitive α k hα hs - dh` along `g = tubePolarMap` is the model primitive. Let `X'`
be the Liouville field `correctedLiouvilleField` of `λ'` on `nonzeroOpens hs`. Then there is a
smooth function `F` on `nonzeroOpens hs`, equal to `(r₁ / 4)² - r²` at `g (φ, r)` for
`0 < r ≤ r₁ / 4`, and positive only at points `g (φ, r)` with `0 < r < r₁ / 4`, such that for
`0 < ε < r₁ / 4` and `c = (r₁ / 4)² - ε²`:
* a point lies in the sublevel `{F ≤ c}` exactly when it is not `Ψ (discBundlePolar (φ, r))` for
  any frame `φ` and `0 < r < ε`;
* a point lies in the level `{F = c}` exactly when it is `Ψ (discBundlePolar (φ, ε))` for some
  frame `φ`;
* `dF(X') > 0` at each point of the level;
* `c` is a regular value of `F`. -/
theorem exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos [CompactSpace B] [T2Space M]
    (hk : 0 < k) (hα : IsCircleConnectionForm α)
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
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hband : {p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
        polarQuotientOpens Ψ hs h0)
    (hprim : ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
        ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
          (zeroSetPrimitive α k hα hs).val
              ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
              ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
            (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
              (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
          (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v]) :
    ∃ F : nonzeroOpens hs → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 ≤ r₁ / 4 →
        F ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩ =
          (r₁ / 4) ^ 2 - p.val.2 ^ 2) ∧
      (∀ x, 0 < F x → ∃ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ / 4 ∧
        ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩ = x) ∧
      ∀ ε : ℝ, 0 < ε → ε < r₁ / 4 →
        (∀ x, F x ≤ (r₁ / 4) ^ 2 - ε ^ 2 ↔
          ¬ ∃ φ r, 0 < r ∧ r < ε ∧ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = x) ∧
        (∀ x, F x = (r₁ / 4) ^ 2 - ε ^ 2 ↔
          ∃ φ, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) = x) ∧
        (∀ x, F x = (r₁ / 4) ^ 2 - ε ^ 2 →
          0 < mvfderiv I F x (correctedLiouvilleField k α hα hs hσ hh x)) ∧
        IsRegularValue I 𝓘(ℝ) F ((r₁ / 4) ^ 2 - ε ^ 2) := by
  set a := (r₁ / 4) ^ 2 with ha
  obtain ⟨g, -, hgs, hgv, hgnz⟩ :=
    exists_tsupport_subset_target_and_apply_discBundlePolar_eq (Ψ := Ψ) hr₁
      (fun p hp ↦ ⟨(mem_polarQuotientOpens.1 (hband hp)).1,
        (mem_polarQuotientOpens.1 (hband hp)).2.1⟩)
      (g₀ := fun p ↦ a - p.2 ^ 2)
      (contMDiff_const.sub (contMDiff_snd.pow 2)).contMDiffOn
  have hgsm : ContMDiffOn I 𝓘(ℝ) ∞ g (nonzeroOpens hs) :=
    hgs.mono fun _ hx b hb ↦ mem_nonzeroOpens.1 hx (hb ▸ h0 b)
  -- Along `tubePolarMap`, `g` is `a - r²` for `0 < r ≤ r₁ / 4`.
  have hgt (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2) (hp4 : p.val.2 ≤ r₁ / 4) :
      g (tubePolarMap Ψ hs h0 p) = a - p.val.2 ^ 2 :=
    hgv p.val hp hp4
  -- Where `g` is positive, `a - r² > 0` at the point `(φ, r)` that `hgnz` gives, so
  -- `r < r₁ / 4` and `g` is `a - r²` there.
  have hgpos (x : M) (hx : 0 < g x) :
      ∃ p, 0 < p.2 ∧ p.2 < r₁ / 4 ∧ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p) = x ∧
        g x = a - p.2 ^ 2 := by
    obtain ⟨p, hp0, -, hpx, b, hb, hgx⟩ := hgnz x hx.ne'
    have hpos : 0 < a - p.2 ^ 2 := pos_of_mul_pos_right (hgx ▸ hx) hb.1
    have hp4 : p.2 < r₁ / 4 := by
      rw [ha] at hpos
      nlinarith
    exact ⟨p, hp0, hp4, hpx, hpx ▸ hgv p hp0 hp4.le⟩
  -- The sublevel `{g ≤ a - ε²}` is the complement of the open tube of radius `ε`.
  have hsub (ε : ℝ) (hε : 0 < ε) (hε4 : ε < r₁ / 4) (x : M) :
      g x ≤ a - ε ^ 2 ↔
        ¬ ∃ φ r, 0 < r ∧ r < ε ∧ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = x := by
    have hεa : ε ^ 2 < a := by rw [ha]; gcongr
    constructor
    · rintro hx ⟨φ, r, hr, hrε, rfl⟩
      rw [hgv (φ, r) hr (by linarith)] at hx
      have : r ^ 2 < ε ^ 2 := by gcongr
      linarith
    · intro hx
      by_contra hlt
      obtain ⟨p, hp0, -, hpx, hgx⟩ := hgpos x (by linarith [not_le.1 hlt])
      refine hx ⟨p.1, p.2, hp0, ?_, hpx⟩
      exact (pow_lt_pow_iff_left₀ hp0.le hε.le two_ne_zero).1 (by linarith [not_le.1 hlt])
  -- The level `{g = a - ε²}` in the complement is the image of the slice `r = ε`.
  have hlevel (ε : ℝ) (hε : 0 < ε) (hε4 : ε < r₁ / 4) (x : M) :
      g x = a - ε ^ 2 ↔ ∃ φ, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) = x := by
    have hεa : ε ^ 2 < a := by rw [ha]; gcongr
    constructor
    · intro hx
      obtain ⟨p, hp0, -, hpx, hgx⟩ := hgpos x (by linarith)
      have hpε : p.2 = ε := (pow_left_inj₀ hp0.le hε.le two_ne_zero).1 (by linarith)
      exact ⟨p.1, by rw [← hpε]; exact hpx⟩
    · rintro ⟨φ, rfl⟩
      exact hgv (φ, ε) hε hε4.le
  refine ⟨g ∘ Subtype.val, hgsm.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property,
    hgt, fun x hx ↦ ?_, fun ε hε hε4 ↦ ?_⟩
  · obtain ⟨p, hp0, hp4, hpx, -⟩ := hgpos x hx
    have hpr : |p.2| < r₁ := by rw [abs_of_pos hp0]; linarith
    exact ⟨⟨p, hband hpr⟩, hp0, hp4, Subtype.ext hpx⟩
  have hderiv (x : nonzeroOpens hs) (hx : g x = a - ε ^ 2) :
      0 < mvfderiv I (g ∘ Subtype.val) x (correctedLiouvilleField k α hα hs hσ hh x) := by
    obtain ⟨φ, hφ⟩ := (hlevel ε hε hε4 x).1 hx
    have hεr₁ : |ε| < r₁ := by rw [abs_of_pos hε]; linarith
    set p : polarQuotientOpens Ψ hs h0 := ⟨(φ, ε), hband hεr₁⟩
    have hpx : x = ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hε.ne'⟩ :=
      Subtype.ext hφ.symm
    subst hpx
    have hmem := tubePolarMap_mem_nonzeroOpens hs h0 (p := p) hε.ne'
    have hd : MDifferentiableAt I 𝓘(ℝ) g (tubePolarMap Ψ hs h0 p) :=
      (hgsm.contMDiffAt ((nonzeroOpens hs).isOpen.mem_nhds hmem)).mdifferentiableAt (by simp)
    -- In the area coordinate `t = π (a - g)`, which is `π r²` along `tubePolarMap` near `p`,
    -- the field `X'` has `dt(X') = π ε² - 1/k`.
    have hdt := mfderiv_correctedLiouvilleField_tubePolarMap f hk.ne' hα hcurv hτ hΨ hs h0 hσ hh
      (p := p) hε.ne' (hprim p hε (by linarith)) (t := π • ((fun _ ↦ a) - g))
      ((mdifferentiableAt_const.sub hd).const_smul π) (by
        filter_upwards [((continuous_snd.comp continuous_subtypeVal).continuousAt
          (x := p)).eventually (Ioo_mem_nhds hε hε4)] with q hq
        simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          hgt q hq.1 hq.2.le]
        ring)
    rw [const_smul_mfderiv (mdifferentiableAt_const.sub hd),
      mfderiv_sub mdifferentiableAt_const hd,
      mfderiv_const] at hdt
    -- So `dg(X') = (1/k - π ε²) / π`, which is positive since `π k ε² < 1`.
    have hkε : π * k * ε ^ 2 < 1 := (mem_polarQuotientOpens.1 p.property).1
    have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
    rw [mvfderiv_apply_eq_mfderiv_apply, Manifold.mfderiv_comp_subtype_val_apply]
    have key (D : ℝ) (hD : π * (0 - D) = π * ε ^ 2 - (k : ℝ)⁻¹) : 0 < D := by
      have h1 : (k : ℝ)⁻¹ - π * ε ^ 2 = (k : ℝ)⁻¹ * (1 - π * k * ε ^ 2) := by
        field_simp
      have h2 : 0 < (k : ℝ)⁻¹ * (1 - π * k * ε ^ 2) := mul_pos (inv_pos.2 hk') (by linarith)
      exact pos_of_mul_pos_right (a := π) (by linarith) pi_pos.le
    -- The value of `π • (0 - dg)` on `X'` is `π * (0 - dg(X'))` by definition, which `exact` sees
    -- through the tangent space `TangentSpace 𝓘(ℝ) _ = ℝ`, where `smul_apply` does not rewrite.
    exact key _ hdt
  exact ⟨fun x ↦ hsub ε hε hε4 x, fun x ↦ hlevel ε hε hε4 x, hderiv, isRegularValue_iff.2 fun x hx ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0' ↦ (hderiv x hx).ne' (by simp [h0'])⟩

/-! ### The region outside a thin tube is a strong filling -/

/-- **The region outside a thin tube is a strong filling.** Let `α` be a connection form with
curvature `-(2π) σ`, `k ≠ 0`, `s` a smooth section of `PowerBundle P k`, `σ` nondegenerate on the
open set `nonzeroOpens hs` where `s` does not vanish, `h` smooth there, and
`X' = correctedLiouvilleField` the Liouville field of `λ' = zeroSetPrimitive α k hα hs - dh` on
`nonzeroOpens hs`. On a boundaryless `M` of dimension `n + 1`, let `c` be a regular value of a
smooth function `F` on `nonzeroOpens hs` with `dF(X') > 0` along the level `{F = c}`. Then the
sublevel `{F ≤ c}`, with Tau Ceti's atlas `scalarRegularSublevelChartedSpace`, the pull-back of
the restriction of `σ` and the pull-back of `X'`, is a strong filling whose field is Liouville
everywhere.

For the function `F` of `exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos` and
`c = (r₁ / 4)² - ε²`, this sublevel is the set of points outside the open tube of radius `ε`. -/
theorem isStrongFilling_correctedLiouvilleField_scalarRegularSublevel [I.Boundaryless] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * π) • σ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs))
    {F : nonzeroOpens hs → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) F c)
    (hXF : ∀ x, F x = c → 0 < mvfderiv I F x (correctedLiouvilleField k α hα hs hσ hh x)) :
    letI := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hF
    IsStrongFilling
      (SmoothForm.mpullback Subtype.val
        (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hF)
        (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
      univ (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val
        (correctedLiouvilleField k α hα hs hσ hh)) :=
  isStrongFilling_scalarRegularSublevel hn
    ⟨(hα.isClosed_of_curvature_eq_smul (neg_ne_zero.2 two_pi_pos.ne') hασ).mpullback _ _, hσ⟩
    (correctedLiouvilleField k α hα hs hσ hh).contMDiff
    (isLiouvilleVectorField_correctedLiouvilleField hk hα hασ hs hσ hh) hF hc hXF

section SliceBoundary

variable [I.Boundaryless] {n : ℕ} (hn : Module.finrank ℝ E = n + 1)
  (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
    fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
  (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
  {F : nonzeroOpens hs → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) {c : ℝ}
  (hc : IsRegularValue I 𝓘(ℝ) F c) {ε : ℝ} (hε : 0 < ε)
  (hεS : ∀ φ, (φ, ε) ∈ polarQuotientOpens Ψ hs h0)
  (hlevel : ∀ x, F x = c ↔ ∃ φ, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) = x)

/-- **The boundary of the region outside a thin tube is the circle bundle.** Let `F` be a smooth
function on the complement `nonzeroOpens hs` of the zero set of `s`, with `c` a regular value and
`dim E = n + 1`, and `ε > 0` such that the slice `r = ε` of `S × ℝ` lies in
`polarQuotientOpens`, where `S` is the bundle of unitary frames of the power bundle. If the level
`{F = c}` is the image of that slice under `(φ, r) ↦ Ψ (discBundlePolar (φ, r))`, then the
boundary of the sublevel `{F ≤ c}`, with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` and the boundary atlas, is diffeomorphic to `S` by the
map sending `φ` to `Ψ (discBundlePolar (φ, ε))`. -/
def tubeSliceDiffeomorph :
    letI := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
    ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
      ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary {x | F x ≤ c} :=
  let D := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
  -- The polar coordinates followed by `Ψ`.
  let T := D.trans Ψ
  let g (φ) : nonzeroOpens hs := ⟨tubePolarMap Ψ hs h0 ⟨(φ, ε), hεS φ⟩,
    tubePolarMap_mem_nonzeroOpens hs h0 (p := ⟨(φ, ε), hεS φ⟩) hε.ne'⟩
  -- The slice `r = ε` lies in the source of `D`, which maps it into the source of `Ψ`, so it
  -- lies in the source of `T`.
  have hT (φ) : (φ, ε) ∈ T.source := by
    have hD : (φ, ε) ∈ D.source := by
      simpa [D] using ⟨hε, (mem_polarQuotientOpens.1 (hεS φ)).1⟩
    have hΨ : D (φ, ε) ∈ Ψ.source := by
      simpa [D] using (mem_polarQuotientOpens.1 (hεS φ)).2.1
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hD, hΨ⟩
  have hgT (φ) : (g φ : M) = T (φ, ε) := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, coe_discBundlePolarPartialDiffeomorph]
    simp only [g, tubePolarMap_apply]
  have hg : ContMDiff (IB.prod (𝓡 1)) I ∞ g :=
    (ContMDiff.subtypeVal_comp_iff (nonzeroOpens hs) _).1 <| (tubePolarMap Ψ hs h0).contMDiff.comp
      ((ContMDiff.subtypeVal_comp_iff (polarQuotientOpens Ψ hs h0) fun φ ↦ ⟨(φ, ε), hεS φ⟩).1
        (contMDiff_id.prodMk contMDiff_const))
  have hlevel' (x) : F x = c ↔ ∃ φ, g φ = x := by
    simpa only [g, Subtype.ext_iff, tubePolarMap_apply] using hlevel x
  have hr : ContMDiffOn I (IB.prod (𝓡 1)) ∞ (fun x : nonzeroOpens hs ↦ (T.symm x).1)
      (range g) :=
    contMDiff_fst.comp_contMDiffOn (T.symm.contMDiffOn.comp contMDiff_subtypeVal.contMDiffOn
      (by rintro _ ⟨φ, rfl⟩; rw [mem_preimage, hgT]; exact T.toPartialEquiv.map_source (hT φ)))
  boundaryScalarRegularSublevelDiffeomorphOfLeftInverse hc hn (by simp) hF hg hlevel' hr
    fun φ ↦ by simp only [hgT]; exact congrArg Prod.fst (T.toPartialEquiv.left_inv (hT φ))

/-- The diffeomorphism `tubeSliceDiffeomorph` sends a frame `φ` to the point
`Ψ (discBundlePolar (φ, ε))` of `M`. -/
@[simp]
theorem coe_tubeSliceDiffeomorph_apply
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)) :
    letI := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
    (((tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel φ : {x | F x ≤ c}) :
      nonzeroOpens hs) : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) := by
  simp [tubeSliceDiffeomorph, tubePolarMap_apply]

end SliceBoundary

/-! ### Band, cover and compactness of the region outside a thin tube

For `ε > 0`, suppose that the sublevel `{F ≤ c}` consists of the points of `nonzeroOpens hs` that
are not `Ψ (discBundlePolar (φ, r))` for any frame `φ` and `0 < r < ε`, as
`exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos` shows for its function `F`. Read in
`M`, the sublevel is then the set of points that are neither zeros of `s` nor images under `Ψ` of
points of the open disc bundle of radius `ε`. -/

section Region

variable (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
    fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
  {F : nonzeroOpens hs → ℝ} {c ε : ℝ}
  (hsub : ∀ x, F x ≤ c ↔
    ¬ ∃ φ r, 0 < r ∧ r < ε ∧ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = x)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
include hsub in
/-- No point of the sublevel `{F ≤ c}`, read in `M`, is `Ψ (discBundlePolar (φ, r))` with
`0 < r < ε`. -/
theorem coe_sublevel_ne_discBundlePolar :
    ∀ (p : {x | F x ≤ c}) φ, ∀ r ∈ Ioo 0 ε,
      ((p : nonzeroOpens hs) : M) ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) :=
  fun p φ r hr hp ↦ (hsub p).1 p.property ⟨φ, r, hr.1, hr.2, hp.symm⟩

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
include hsub in
/-- Each point of `nonzeroOpens hs` is, in `M`, either a point of the sublevel `{F ≤ c}` or
`Ψ (discBundlePolar (φ, r))` for a frame `φ` and `0 < r < ε`. -/
theorem mem_range_coe_sublevel_or_exists_discBundlePolar_eq (y : nonzeroOpens hs) :
    (y : M) ∈ range (fun p : {x | F x ≤ c} ↦ ((p : nonzeroOpens hs) : M)) ∨
      ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y := by
  by_cases hy : F y ≤ c
  · exact .inl ⟨⟨y, hy⟩, rfl⟩
  · obtain ⟨φ, r, hr, hrε, hφ⟩ := not_not.1 ((hsub y).not.1 hy)
    exact .inr ⟨φ, r, ⟨hr, hrε⟩, hφ⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hsub in
/-- **The region outside a thin tube is compact.** Let `M` be compact and `ε > 0`, let `s`
vanish at `Ψ` of each point of the zero section and nowhere else, and let the points
`discBundlePolar (φ, r)` with `0 ≤ r ≤ ε` lie in the source of `Ψ`. Then the sublevel `{F ≤ c}`
is compact. -/
theorem compactSpace_sublevel [CompactSpace M]
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hzero : ∀ x, s x = 0 → ∃ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = x)
    (hε : 0 < ε)
    (hsrc : ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source) :
    CompactSpace {x | F x ≤ c} := by
  set e := ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k)
  -- The open disc bundle of radius `ε`.
  set D : Set (discBundleOpens ((f : B → M) *ᵖ P) k) := {v | ‖(e.symm v).snd‖ < ε}
  have hDo : IsOpen D := isOpen_lt (continuous_norm_snd_discBundleOpens _ k) continuous_const
  -- A point of `D` is a point of the zero section, or a point `discBundlePolar (φ, r)` with
  -- `0 < r < ε`.
  have hD (v) (hv : v ∈ D) : (∃ b, discBundleZeroSection IB ((f : B → M) *ᵖ P) k b = v) ∨
      ∃ φ r, 0 < r ∧ r < ε ∧ discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) = v := by
    by_cases h : (e.symm v).snd = 0
    · refine .inl ⟨(e.symm v).proj, Subtype.ext ?_⟩
      rw [val_discBundleZeroSection_apply, ManifoldTotalSpace.zeroSection_def,
        Bundle.zeroSection_def, ← h]
      exact e.apply_symm_apply v.val
    · set T := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
      have hvT : v ∈ T.target := by simpa [T] using h
      have hsrc' := T.toPartialEquiv.map_target hvT
      have hTv := T.toPartialEquiv.right_inv hvT
      simp only [T, discBundlePolarPartialDiffeomorph_source, mem_ofPred_eq] at hsrc'
      refine .inr ⟨(T.toPartialEquiv.symm v).1, (T.toPartialEquiv.symm v).2, hsrc'.1, ?_, ?_⟩
      · simpa [T, D, e] using hv
      · rw [Prod.mk.eta, ← coe_discBundlePolarPartialDiffeomorph IB]
        exact hTv
  -- Conversely, the points of the zero section and the points `discBundlePolar (φ, r)` with
  -- `0 ≤ r < ε` lie in `D`.
  have hzD (b) : discBundleZeroSection IB ((f : B → M) *ᵖ P) k b ∈ D := by
    simp only [D, e, mem_ofPred_eq]
    rw [val_discBundleZeroSection_apply, ManifoldTotalSpace.homeomorph_symm_zeroSection,
      Bundle.zeroSection_def, norm_zero]
    exact hε
  have hpD (φ) {r : ℝ} (hr : 0 ≤ r) (hrε : r < ε) :
      discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ D := by
    simp only [D, mem_ofPred_eq]
    by_cases h : π * k * r ^ 2 < 1
    · rw [val_discBundlePolar h, Homeomorph.symm_apply_apply, Bundle.norm_sphereScale,
        abs_of_nonneg hr]
      exact hrε
    · rw [discBundlePolar_def, dite_eq_right_of_eq_false (eq_false h), Homeomorph.symm_apply_apply,
        Bundle.norm_sphereScale, abs_zero]
      exact hε
  -- Each fibre has a unitary frame `φ`, so each point of the zero section is
  -- `discBundlePolar (φ, 0)`, which lies in the source of `Ψ`.
  have hzsrc (b) : discBundleZeroSection IB ((f : B → M) *ᵖ P) k b ∈ Ψ.source := by
    have : Fact (Module.finrank ℂ ℂ = Module.finrank ℂ (PowerModel k)) :=
      ⟨by rw [Module.finrank_self, (Fact.out : Module.finrank ℂ (PowerModel k) = 1)]⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (Fiber ℂ (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k) ℂ b))
    have := hsrc (ManifoldTotalSpace.homeomorph _ _ ⟨b, φ⟩) 0 ⟨le_rfl, hε.le⟩
    rwa [discBundlePolar_zero IB, Homeomorph.symm_apply_apply] at this
  have hDs : D ⊆ Ψ.source := fun v hv ↦ by
    rcases hD v hv with ⟨b, rfl⟩ | ⟨φ, r, hr, hrε, rfl⟩
    · exact hzsrc b
    · exact hsrc φ r ⟨hr.le, hrε.le⟩
  -- Read in `M`, the sublevel is the complement of `Ψ '' D`.
  have hrange : range (fun p : {x | F x ≤ c} ↦ ((p : nonzeroOpens hs) : M)) = (Ψ '' D)ᶜ := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩ ⟨v, hv, hvy⟩
      rcases hD v hv with ⟨b, rfl⟩ | ⟨φ, r, hr, hrε, rfl⟩
      · refine mem_nonzeroOpens.1 (p : nonzeroOpens hs).property ?_
        exact (congrArg s hvy).symm.trans (h0 b)
      · exact (hsub p).1 p.property ⟨φ, r, hr, hrε, hvy⟩
    · intro hy
      by_cases hsy : s y = 0
      · obtain ⟨b, rfl⟩ := hzero y hsy
        exact absurd ⟨_, hzD b, rfl⟩ hy
      · refine ⟨⟨⟨y, mem_nonzeroOpens.2 hsy⟩, (hsub _).2 ?_⟩, rfl⟩
        rintro ⟨φ, r, hr, hrε, hφ⟩
        exact hy ⟨_, hpD φ hr.le hrε, hφ⟩
  have hcl : IsClosed (range fun p : {x | F x ≤ c} ↦ ((p : nonzeroOpens hs) : M)) := by
    rw [hrange, isClosed_compl_iff]
    exact Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hDo hDs
  rw [← isCompact_univ_iff, (Topology.IsInducing.subtypeVal.comp
    Topology.IsInducing.subtypeVal).isCompact_iff, image_univ]
  exact hcl.isCompact

end Region

end PowerBundle

end SymplecticGeometry

end
