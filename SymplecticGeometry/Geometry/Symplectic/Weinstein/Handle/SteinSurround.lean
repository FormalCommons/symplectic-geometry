/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinGerm
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.OfIntegrable
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Cobordism
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.LevelDisc
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial
import SymplecticGeometry.Topology.Order.Sublevel
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Topology.MetricSpace.Thickening

/-!
# The relative surrounding at the end of the Stein germ along the stable disc

Let `(σ, X, f)` be a Weinstein structure, Stein for `J₀` near `{f ≤ 0}`, and `p` a
nondegenerate critical point of `f` with `f p > 0`. The theorem
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`
(`Handle/SteinGerm.lean`) deforms it to a structure `E = (ωE, XE, fE)` that is Stein for an
almost complex structure `J'` near the stable disc of `p` and near `{f ≤ 0}`. This file applies
the relative J-convex surrounding `exists_surround_eqOn_steinGerm_of_isIntegrable` to `J'` on an
open set `O₇` where it is integrable: the union of a neighbourhood `W₁` of `{f ≤ 0}`, where
`J' = J₀`, and a neighbourhood `W₂` of the closed disc of radius `R > 1`, where `E` is Stein.
It gives a function `ψ'`, a level `c₀ > f p` and a Stein structure `(σS, XS, ψ')` on an open set
`W`, which agrees with `E` on an open set around `{f < -2ε}`, the lower part `Δ⁻` of the stable
set of `p`, and the closed unit disc, and whose critical points below `c₀` are critical points
of `fE` with their stable sets for `E` in that set. These are the data that
`IsWeinsteinStructure.exists_conjugation` (`Handle/Conjugation.lean`) reads.

## Main results

* `SymplecticGeometry.SteinSurround`: the data and properties of that surrounding.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`: they
  exist.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5 and the proof of Proposition 13.12.
-/

public section

open scoped Manifold ContDiff Topology

open Module TauCeti TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open Metric in
/-- A radius just above `1`: for a continuous `ι` sending the closed unit ball into an open set
`U`, `1 < r`, `c` real and `a < 0`, some `R ∈ (1, r)` has `ι '' closedBall 0 R ⊆ U` and
`a < c * (1 - R ^ 2)`. -/
private theorem exists_radius_image_closedBall_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace F] {ι : F → M} (hι : Continuous ι) {U : Set M}
    (hU : IsOpen U) (hιU : ι '' closedBall 0 1 ⊆ U) {r : ℝ} (hr : 1 < r) (c : ℝ) {a : ℝ}
    (ha : a < 0) :
    ∃ R, 1 < R ∧ R < r ∧ ι '' closedBall 0 R ⊆ U ∧ a < c * (1 - R ^ 2) := by
  -- Each bound holds for `R` near `1`, so some `R ∈ (1, r)` meets all of them.
  have h1 : ∀ᶠ R in 𝓝 (1 : ℝ), ι '' cthickening (R - 1) (closedBall 0 1) ⊆ U :=
    ((continuous_sub_right 1).tendsto' 1 0 (by simp)).eventually
      (eventually_image_cthickening_subset hι (isCompact_closedBall (0 : F) 1) hU hιU)
  have h2 : ∀ᶠ R in 𝓝 (1 : ℝ), a < c * (1 - R ^ 2) :=
    (by fun_prop : Continuous (fun R : ℝ ↦ c * (1 - R ^ 2))).continuousAt.eventually
      (lt_mem_nhds (by simpa using ha))
  obtain ⟨R, hR, hRU, hRa⟩ := ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hr)).and
    ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨R, hR.1, hR.2, ?_, hRa⟩
  rwa [cthickening_closedBall (sub_pos.2 hR.1).le zero_le_one, sub_add_cancel] at hRU

omit [FiniteDimensional ℂ E] in
/-- The definite split of the critical Hessian of `f₁` at `p` along the tangent image of `ι` at `0`
passes to a map `ι'` equal to `ι` near `0` with `ι' 0 = p`, and to a function `φ'` equal to `f₁`
near `p`, in the form that the relative surrounding reads. -/
private theorem hasDefiniteSplit_of_eventuallyEq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι ι' : F → M} (hι : ι' =ᶠ[𝓝 0] ι) {p : M} (h0 : ι' 0 = p)
    {φ' f₁ : M → ℝ} (hφ : φ' =ᶠ[𝓝 p] f₁) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hH : LinearMap.BilinForm.HasDefiniteSplit (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E).range
      (J.toEndomorphism p : E →L[ℝ] E).toLinearMap (criticalHessian 𝓘(ℝ, E) f₁ p).toBilinForm) :
    (criticalHessian 𝓘(ℝ, E) φ' (ι' 0)).toBilinForm.HasDefiniteSplit
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap)
      (J.toEndomorphism (ι' 0)).toLinearMap := by
  subst h0
  have hd : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0 = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 := hι.mfderiv_eq
  have hHp : criticalHessian 𝓘(ℝ, E) φ' (ι' 0) = criticalHessian 𝓘(ℝ, E) f₁ (ι' 0) :=
    criticalHessian_congr_of_eventuallyEq hφ
  rw [hd, hHp]
  exact hH

/-- The critical points of the new function in the relative surrounding: if each critical point
`x ∈ W` of `ψ` below `c₀` is `p` or a critical point of `f` below `0`, then each is a critical
point of the Weinstein function `g` (equal to `f` off a closed set `C` where both exceed `-ε`)
whose stable set lies in `O₈`, given that `O₈` contains `{f < -2ε}` and the part of the stable set
`S₁` of `p` where `f₁ ≥ a₂`, and that `f₁ = f` where `f₁ < 0`. -/
private theorem IsWeinsteinStructure.mem_criticalPoints_and_stableSet_subset [T2Space M]
    {σ₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g f f₁ ψ : M → ℝ}
    (hE : IsWeinsteinStructure σ₀ X g) {W : TopologicalSpace.Opens M} {c₀ ε a₁ a₂ : ℝ} {p : M}
    {C S₁ O₈ : Set M}
    (hcrit : ∀ x ∈ W, x ∈ criticalPoints 𝓘(ℝ, E) ψ → ψ x ≤ c₀ →
      x = p ∨ x ∈ criticalPoints 𝓘(ℝ, E) f ∧ f x < 0)
    (hpg : p ∈ criticalPoints 𝓘(ℝ, E) g) (hS₁ : hE.flow.stableSet p = S₁) (hC : IsClosed C)
    (hCg : ∀ y ∈ C, -ε < g y) (hCfix : ∀ y ∉ C, g y = f y) (hCf : ∀ y ∈ C, -ε < f y)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Icc a₁ (f p + ε) ⊆ {p}) (hp : 0 < f p)
    (ha : a₁ < a₂) (ha₂ : a₂ < -3 * ε) (hε : 0 < ε) (hO : f ⁻¹' Set.Iio (-2 * ε) ⊆ O₈)
    (hD : S₁ ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ O₈) (hι : S₁ ∩ f₁ ⁻¹' Set.Ici 0 ⊆ O₈)
    (hff₁ : ∀ y, f₁ y < 0 → f₁ y = f y) :
    ∀ q ∈ criticalPoints 𝓘(ℝ, E) (ψ ∘ Subtype.val : W → ℝ) ∩ {x | ψ x ≤ c₀},
      (q : M) ∈ criticalPoints 𝓘(ℝ, E) g ∧ hE.flow.stableSet q ⊆ O₈ := by
  -- Below `-2ε`, the stable sets lie off `C`, where `g = f`, so in `{f < -2ε}`.
  have hlow : ∀ z, g z < -2 * ε → hE.flow.stableSet z ⊆ O₈ := fun z hz y hy ↦ by
    have hyz := hE.apply_le_of_mem_stableSet hy
    have hyC : y ∉ C := fun h ↦ by linarith [hCg y h]
    exact hO (show f y < -2 * ε by rw [← hCfix y hyC]; linarith)
  rintro q ⟨hq, hqc⟩
  have hq' : (q : M) ∈ criticalPoints 𝓘(ℝ, E) ψ :=
    ((TauCeti.isLocalDiffeomorph_subtype_val (U := W) (n := ∞) q).mem_criticalPoints_comp_iff
      (by simp)).1 hq
  rcases hcrit q q.property hq' hqc with hqp | ⟨hqf, hq0⟩
  · rw [hqp, hS₁]
    refine ⟨hpg, fun y hy ↦ ?_⟩
    rcases le_or_gt 0 (f₁ y) with h0 | h0
    · exact hι ⟨hy, h0⟩
    rcases le_or_gt a₂ (f₁ y) with ha' | ha'
    · exact hD ⟨hy, ha', h0.le⟩
    exact hO (show f y < -2 * ε by rw [← hff₁ y h0]; linarith)
  · have hqa : f q < a₁ := lt_of_not_ge fun h ↦ by
      have h' : (q : M) = p := hc ⟨hqf, h, by linarith⟩
      rw [h'] at hq0
      linarith
    have hqC : (q : M) ∉ C := fun h ↦ by linarith [hCf _ h]
    have hev : g =ᶠ[𝓝 (q : M)] f :=
      Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hqC) fun y hy ↦ hCfix y hy
    refine ⟨hev.mem_criticalPoints_iff.2 hqf, hlow _ ?_⟩
    rw [hCfix _ hqC]
    linarith

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The values of `f` on a disc `ι'` that agrees with `ι` on the closed unit ball, where
`f₁ ∘ ι = c (1 - ‖·‖²)` with `c > 0`, and `f = f₁` off a set `K₁` on which `f` and `f₁` are
positive: `f > 0` on the open disc and `f = 0` on the sphere. -/
private theorem pos_and_eq_zero_of_eqOn_closedBall {F : Type*} [NormedAddCommGroup F]
    {ι ι' : F → M} (hιι : ∀ x : F, ‖x‖ ≤ 1 → ι' x = ι x) {f f₁ : M → ℝ} {K₁ : Set M}
    (hK₁f : ∀ y ∈ K₁, 0 < f y) (hK₁f₁ : ∀ y ∈ K₁, 0 < f₁ y) (hff₁ : ∀ y ∉ K₁, f₁ y = f y)
    {c : ℝ} (hc : 0 < c) (hf₁ι : ∀ x : F, ‖x‖ ≤ 1 → f₁ (ι x) = c * (1 - ‖x‖ ^ 2)) :
    (∀ x : F, ‖x‖ < 1 → 0 < f (ι' x)) ∧ (∀ x : F, ‖x‖ = 1 → f (ι' x) = 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hιι x hx.le]
    by_cases hxK : ι x ∈ K₁
    · exact hK₁f _ hxK
    have h : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
    rw [← hff₁ _ hxK, hf₁ι x hx.le]
    exact mul_pos hc (sub_pos.2 h)
  · have h0 : f₁ (ι x) = 0 := by rw [hf₁ι x hx.le, hx, one_pow, sub_self, mul_zero]
    have hxK : ι x ∉ K₁ := fun h ↦ (hK₁f₁ _ h).ne' h0
    rw [hιι x hx.le, ← hff₁ _ hxK, h0]

open Metric in
/-- The open sets of the proof below around the disc and below level `0`. Let `f` be continuous
with `f ⁻¹' (-∞, t]` compact, `t > 0`, and let `ι` map the closed ball of radius `R` into an
open set `U'` and into a set `S`, with `f₁ ∘ ι = c (1 - ‖·‖²)` there, `0 < c < b` and
`a₁ < a₂ < c (1 - R²)`, `a₂ < 0`. Let `f₁ = f` off a closed set `K₁` on which `0 < f < b`, and
`g = f` off a compact set `C` and on `N' \ K₁`, where the open set `N'` contains the points of
`S` where `a₂ ≤ f₁ ≤ 0`. Then an open set `W₂ ⊆ U' ∩ f ⁻¹' (a₁, b)` contains the disc, and some
`δ ∈ (0, t)` has `f ⁻¹' (-∞, δ)` inside a given open neighbourhood `Q` of `{f ≤ 0}`, and
`g = f` at the points of `W₂` where `f < δ`. -/
private theorem exists_isOpen_image_closedBall_subset_and_sublevel [T2Space M]
    [LocallyCompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] {f f₁ g : M → ℝ} (hf : Continuous f) {t : ℝ}
    (hfK : IsCompact (f ⁻¹' Set.Iic t)) (ht : 0 < t) {ι : F → M} (hι : Continuous ι)
    {C K₁ N' S U' Q : Set M} (hC : IsCompact C) (hK₁ : IsClosed K₁) (hN' : IsOpen N')
    (hU' : IsOpen U') (hQ : IsOpen Q) (hfQ : f ⁻¹' Set.Iic 0 ⊆ Q) {a₁ a₂ b c R : ℝ}
    (ha : a₁ < a₂) (ha₂ : a₂ < 0) (hcb : c < b) (hRa : a₂ < c * (1 - R ^ 2))
    (hRU' : ι '' closedBall 0 R ⊆ U') (hK₁f : ∀ y ∈ K₁, 0 < f y) (hK₁b : ∀ y ∈ K₁, f y < b)
    (hff₁ : ∀ y ∉ K₁, f₁ y = f y) (hιS : ∀ x ∈ closedBall (0 : F) R, ι x ∈ S)
    (hιf : ∀ x ∈ closedBall (0 : F) R, f₁ (ι x) = c * (1 - ‖x‖ ^ 2)) (hc : 0 < c)
    (hSN' : S ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ N') (hgN' : ∀ y ∈ N' \ K₁, g y = f y)
    (hgC : ∀ y ∉ C, g y = f y) :
    ∃ W₂ : Set M, IsOpen W₂ ∧ ι '' closedBall 0 R ⊆ W₂ ∧ W₂ ⊆ U' ∧
      W₂ ⊆ f ⁻¹' Set.Ioo a₁ b ∧ ∃ δ ∈ Set.Ioo 0 t, f ⁻¹' Set.Iio δ ⊆ Q ∧
        ∀ x ∈ W₂, f x < δ → g x = f x := by
  set Bd := C \ (N' \ K₁)
  have hBd : IsCompact Bd := hC.diff (hN'.sdiff hK₁)
  -- The disc of radius `R` lies in `U'`, in `f ⁻¹' (a₁, b)`, and off `Bd ∩ {f ≤ 0}`.
  have hD : ι '' closedBall 0 R ⊆ (U' ∩ f ⁻¹' Set.Ioo a₁ b) ∩ (Bd ∩ f ⁻¹' Set.Iic 0)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : c * ‖x‖ ^ 2 ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hx) 2) hc.le
    have h2 : 0 ≤ c * ‖x‖ ^ 2 := by positivity
    refine ⟨⟨hRU' ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
    · by_cases hxK : ι x ∈ K₁
      · exact ⟨by linarith [hK₁f _ hxK], hK₁b _ hxK⟩
      rw [Set.mem_preimage, ← hff₁ _ hxK, hιf x hx, Set.mem_Ioo]
      constructor <;> linarith
    · rintro ⟨⟨-, hxB⟩, hx0⟩
      have hxK : ι x ∉ K₁ := fun h ↦ (hK₁f _ h).not_ge hx0
      rw [Set.mem_preimage, Set.mem_Iic, ← hff₁ _ hxK] at hx0
      refine hxB ⟨hSN' ⟨hιS x hx, ?_, hx0⟩, hxK⟩
      rw [hιf x hx]
      linarith
  have hBd0 : IsClosed (Bd ∩ f ⁻¹' Set.Iic 0) :=
    (hBd.inter_right (isClosed_Iic.preimage hf)).isClosed
  obtain ⟨W₂, hW₂o, hDW₂, hclW₂, -⟩ := exists_open_between_and_isCompact_closure
    ((isCompact_closedBall (0 : F) R).image hι)
    ((hU'.inter (isOpen_Ioo.preimage hf)).inter hBd0.isOpen_compl) hD
  -- Below some level `δ`, the points of `closure W₂` lie off `Bd`, so where `g = f`.
  obtain ⟨δ, hδ, hδD, -⟩ := exists_mem_Ioo_preimage_Iic_subset hf ht hfK
    (hQ.inter (isClosed_closure.inter hBd.isClosed).isOpen_compl)
    fun x hx ↦ ⟨hfQ hx, fun h ↦ (hclW₂ h.1).2 ⟨h.2, hx⟩⟩
  refine ⟨W₂, hW₂o, hDW₂, fun x hx ↦ (hclW₂ (subset_closure hx)).1.1,
    fun x hx ↦ (hclW₂ (subset_closure hx)).1.2, δ, hδ,
    fun x (hx : f x < δ) ↦ (hδD hx.le).1, fun x hx₂ hxδ ↦ ?_⟩
  by_contra hx
  exact (hδD hxδ.le).2 ⟨subset_closure hx₂, by_contra fun h ↦ hx (hgC x h),
    fun h ↦ hx (hgN' x h)⟩

/-- The comparison step of the proof below: let `(σS, XS, ψ)` be a Stein structure for `J` on
all of `W`, `(σ, X, f)` one for `J` on `W₁`, and `(τ, Y, g)` one for `J` on `U'` that equals
`(σ, X, f)` on an open set `A`. Over an open set `Q ≤ (W₁ ⊓ A) ⊔ U'` on which `ψ = g`, the
structure `(σS, XS, ψ)` is `(τ, Y, g)`. -/
private theorem IsSteinStructureOn.eq_of_le_sup_inf {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f g ψ : M → ℝ}
    {W₁ U' A Q W : TopologicalSpace.Opens M} (hSW₁ : IsSteinStructureOn J σ X f W₁)
    (hSU' : IsSteinStructureOn J τ Y g U')
    (hA : ∀ x ∈ A, τ.val x = σ.val x ∧ Y x = X x ∧ g x = f x) (hQ : Q ≤ (W₁ ⊓ A) ⊔ U')
    (hψ : Set.EqOn ψ g Q) {σS : SmoothTwoForm 𝓘(ℝ, E) W}
    {XS : (x : W) → TangentSpace 𝓘(ℝ, E) x}
    (hSt : IsSteinStructureOn (J.restrictOpen W) σS XS (ψ ∘ Subtype.val) ⊤) {x : W}
    (hx : (x : M) ∈ Q) :
    σS.val x = τ.val x ∧ XS x = Y x ∧ ψ x = g x := by
  have hA' : ∀ y ∈ W₁ ⊓ A, τ.val y = σ.val y ∧ Y y = X y ∧ g y = f y := fun y hy ↦
    hA y (TopologicalSpace.Opens.mem_inf.1 hy).2
  have h := (((hSW₁.mono inf_le_left).congr (fun _ _ ↦ rfl) (fun y hy ↦ (hA' y hy).1)
    (fun y hy ↦ (hA' y hy).2.1) fun y hy ↦ (hA' y hy).2.2).sup hSU').mono hQ
  have h' := h.eq_of_eqOn_restrictOpen hSt hψ hx
  exact ⟨h'.1, h'.2, hψ hx⟩

open Metric in
/-- **The relative J-convex surrounding at the end of the Stein germ along the stable disc.**
For a structure `(σ, X, f)` on `M`, an almost complex structure `J₀`, a point `p` and levels `a₂`
and `ε`, this bundles the data and properties that
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround` gives:
* a `SteinGerm σ X f J₀ p a₂ ε`: a Weinstein homotopy `(ωt, Xt, ft)` starting at `(σ, X, f)`,
  the end `(σ₁, X₁, f₁)` of the point model at `p`, the disc `ι` in its stable set, whose part
  `Δ⁻` where `a₂ ≤ f₁ ≤ 0` is compact, and an almost complex structure `J'` for which the end
  structure is Stein near the closed unit disc, `Δ⁻` and `p`;
* a function `ψ'`, a level `c₀ > f p`, an open set `W` and a Stein structure `(σS, XS, ψ')` for
  `J'` on `W` with `{x ∈ W | ψ' x ≤ c₀}` compact;
* an open set `O₈ ⊆ W` around `{f < -2ε}`, `Δ⁻` and `ι '' closedBall 0 1`, over which
  `(σS, XS, ψ')` is the end structure, such that `ψ' < -2ε` exactly where `f < -2ε`, and each
  critical point `q ∈ W` of `ψ'` with `ψ' q ≤ c₀` is a critical point of `ft 1` whose stable set
  for the end structure lies in `O₈`. -/
@[ext]
structure SteinSurround [T2Space M] (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ) (J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
    (p : M) (a₂ ε : ℝ) extends SteinGerm σ X f J₀ p a₂ ε where
  /-- The J-convex surrounding. -/
  ψ' : M → ℝ
  /-- The level below which the sublevel of `ψ'` in `W` is compact. -/
  c₀ : ℝ
  lt_c₀ : f p < c₀
  /-- The open set on which `ψ'` is the function of a Stein structure for `J'`. -/
  W : TopologicalSpace.Opens M
  /-- The form of the Stein structure of `ψ'` on `W`. -/
  σS : SmoothTwoForm 𝓘(ℝ, E) W
  /-- The field of the Stein structure of `ψ'` on `W`. -/
  XS : (x : W) → TangentSpace 𝓘(ℝ, E) x
  isSteinStructureOn_W : IsSteinStructureOn (J'.restrictOpen W) σS XS (ψ' ∘ Subtype.val) ⊤
  isCompact_sublevel : IsCompact {x : W | ψ' x ≤ c₀}
  /-- The open set over which the Stein structure on `W` is the end of the homotopy. -/
  O₈ : Set M
  isOpen_O₈ : IsOpen O₈
  O₈_subset_W : O₈ ⊆ W
  subset_O₈ : f ⁻¹' Set.Iio (-2 * ε) ∪ (isWeinsteinStructure₁.flow.stableSet p ∩
    f₁ ⁻¹' Set.Icc a₂ 0) ∪ ι '' closedBall 0 1 ⊆ O₈
  eq_of_mem_O₈ (x : W) : (x : M) ∈ O₈ →
    σS.val x = (ωt 1).val x ∧ XS x = Xt 1 x ∧ ψ' x = ft 1 x
  setOf_lt_eq : {x | ψ' x < -2 * ε} = {x | f x < -2 * ε}
  mem_criticalPoints_and_stableSet_subset (q : W) :
    q ∈ criticalPoints 𝓘(ℝ, E) (ψ' ∘ Subtype.val : W → ℝ) ∩ {x | ψ' x ≤ c₀} →
      (q : M) ∈ criticalPoints 𝓘(ℝ, E) (ft 1) ∧
        (isWeinsteinHomotopy.isWeinsteinStructure 1).flow.stableSet q ⊆ O₈

open Metric in
/-- Step 8 of `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`: from the
surrounding `ψ'` given by row 19h7 on `O₇ ⊇ W₁ ∪ W₂`, the open set `W` where `ψ'` is strictly
plurisubharmonic, its Stein structure, and the open set `O₈` where it is the end structure. -/
private theorem SteinGerm.nonempty_steinSurround_of_surround [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {p : M} {a₁ a₂ ε : ℝ} (G : SteinGerm σ X f J₀ p a₂ ε) (hp : 0 < f p) (ha : a₁ < a₂)
    (hε : 0 < ε) (ha₂ : a₂ < -3 * ε)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Icc a₁ (f p + ε) ⊆ {p})
    (hS₁E : G.isWeinsteinStructure_one.flow.stableSet p =
      G.isWeinsteinStructure₁.flow.stableSet p)
    {O₇ W₁ : TopologicalSpace.Opens M} {W₂ : Set M} (hW₂o : IsOpen W₂)
    (hW₁O₇ : (W₁ : Set M) ⊆ O₇) (hW₂O₇ : W₂ ⊆ O₇) (hJ : (G.J'.restrictOpen O₇).IsIntegrable)
    {δ : ℝ} (hδ0 : 0 < δ) (hδW₁ : f ⁻¹' Set.Iio δ ⊆ W₁) (hW₂U' : W₂ ⊆ G.U')
    (hSW₁ : IsSteinStructureOn G.J' σ X f W₁) {φ' : M → ℝ} (hφ'W₁ : Set.EqOn φ' f W₁)
    (hφ'W₂ : Set.EqOn φ' (G.ft 1) W₂) (hgN : ∀ y ∈ G.N' \ G.K, G.ft 1 y = f y)
    (hff₁ : ∀ x ∉ G.K, G.f₁ x = f x) (hf₁K : ∀ y, G.f₁ y ≤ 0 → y ∉ G.K)
    {ι' : EuclideanSpace ℝ (Fin G.k) → M} (hι'0 : ι' 0 = p)
    (hι'1 : ι' '' closedBall 0 1 = G.ι '' closedBall 0 1) {R : ℝ} (hR1 : 1 < R)
    (hιW₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R, G.ι x ∈ W₂)
    (hf₁ι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R,
      G.f₁ (G.ι x) = f p * (1 - ‖x‖ ^ 2))
    {a₀ : ℝ} (ha₀f : ∀ x, a₀ < f x) {U : Set M} (hUU₀ : U ⊆ (W₂ ∩ f ⁻¹' Set.Ioi (-ε)) ∩ O₇)
    {κ : ℝ → ℝ} (hκid : Set.EqOn κ id (Set.Icc a₀ 0)) {ψ' : M → ℝ}
    (hψ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ' O₇) {c₀ : ℝ} (hc₀p : f p < c₀) {V' : Set M}
    (hV'o : IsOpen V') (hV'ψ : Set.EqOn ψ' φ' V')
    (hV'1 : ι' '' closedBall 0 1 ∪ (f ⁻¹' Set.Icc a₀ 0 \ U) ⊆ V')
    (hKV' : G.isWeinsteinStructure₁.flow.stableSet p ∩ G.f₁ ⁻¹' Set.Icc a₂ 0 ⊆ V')
    (hκU : ∀ x ∉ U, f x < 0 → ψ' =ᶠ[𝓝 x] κ ∘ f)
    (ha₂ψ : ∀ x, -2 * ε ≤ f x → -2 * ε ≤ ψ' x)
    (hψs : ∀ q, ψ' (IntegrableModel.val hJ q) ≤ c₀ →
      IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hJ hψ') q)
    (hψK : IsCompact {x | x ∈ O₇ ∧ ψ' x ≤ c₀})
    (hψcrit : ∀ x ∈ O₇, x ∈ criticalPoints 𝓘(ℝ, E) ψ' → ψ' x ≤ c₀ →
      x = ι' 0 ∨ x ∉ U ∧ x ∈ criticalPoints 𝓘(ℝ, E) f ∧ f x < 0 ∧ ψ' =ᶠ[𝓝 x] κ ∘ f) :
    Nonempty (SteinSurround σ X f J₀ p a₂ ε) := by
  have hE := G.isWeinsteinStructure_one
  set Dm := G.isWeinsteinStructure₁.flow.stableSet p ∩ G.f₁ ⁻¹' Set.Icc a₂ 0
  /- Step 8: the open set `W` where `ψ'` is strictly plurisubharmonic, its Stein structure,
  and the open set `O₈` where that structure is the end structure. -/
  set P := {q | IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hJ hψ') q}
  have hPo : IsOpen P := isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt
    ((IntegrableModel.compVal hJ hψ').contMDiff.of_le (by simp))
  set W : TopologicalSpace.Opens M :=
    ⟨IntegrableModel.val hJ '' P, (IntegrableModel.isOpenEmbedding_val hJ).isOpenMap _ hPo⟩
  have hWO₇ : W ≤ O₇ := by
    rintro _ ⟨q, -, rfl⟩
    exact IntegrableModel.val_mem hJ q
  obtain ⟨-, σS, XS, hSt, -⟩ := exists_isSteinStructureOn_restrictOpen_of_le hJ hψ' hWO₇
    fun q ⟨q', hq', hqq'⟩ ↦ IntegrableModel.val_injective hJ hqq' ▸ hq'
  have hSW : {x | x ∈ O₇ ∧ ψ' x ≤ c₀} ⊆ W := by
    rintro x ⟨hxO, hxc⟩
    obtain ⟨q, rfl⟩ : x ∈ Set.range (IntegrableModel.val hJ) := by
      rwa [IntegrableModel.range_val]
    exact ⟨q, hψs q hxc, rfl⟩
  have hWK : IsCompact {x : W | ψ' x ≤ c₀} := by
    refine Subtype.isCompact_iff.2 ?_
    convert hψK using 1
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x, hSW hx⟩, hx.2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨hWO₇ y.property, hy⟩
  -- Below `0` and off `U`, `ψ' = κ ∘ f = f`.
  have hψf : ∀ x, f x < -ε → ψ' x = f x := by
    intro x hx
    have hxU : x ∉ U := fun h ↦ by
      have h' : -ε < f x := (hUU₀ h).1.2
      linarith
    rw [(hκU x hxU (by linarith)).eq_of_nhds, Function.comp_apply,
      hκid ⟨(ha₀f x).le, by linarith⟩, id]
  have hlev : {x | ψ' x < -2 * ε} = {x | f x < -2 * ε} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ lt_of_not_ge fun h ↦ (ha₂ψ x h).not_gt hx, fun hx ↦ ?_⟩
    rw [hψf x (by linarith)]
    exact hx
  -- The open set `Q` where `ψ' = ft 1`, made of three pieces, and the open set `A ⊆ Cᶜ ∪ N'`
  -- where the end structure is `(σ, X, f)`. Then `O₈ = W ∩ Q`.
  set A : TopologicalSpace.Opens M :=
    hW.sublevelOpens (-2 * ε) ⊔ ⟨G.N' \ G.K, G.isOpen_N'.sdiff G.isCompact_K.isClosed⟩
  set Q : TopologicalSpace.Opens M :=
    hW.sublevelOpens (-2 * ε) ⊔
      ⟨V' ∩ W₁ ∩ (G.N' \ G.K), (hV'o.inter W₁.isOpen).inter
        (G.isOpen_N'.sdiff G.isCompact_K.isClosed)⟩ ⊔ ⟨V' ∩ W₂, hV'o.inter hW₂o⟩
  have hAfix : ∀ y ∈ A, (G.ωt 1).val y = σ.val y ∧ G.Xt 1 y = X y ∧ G.ft 1 y = f y := by
    rintro y (hy | hy)
    · exact G.eq_of_notMem_C 1 y fun h ↦
        by linarith [G.neg_lt_of_mem_C y h, hW.mem_sublevelOpens.1 hy]
    · exact ⟨(G.eq₁_of_mem_N' y hy.1).1.trans (G.eq₁_of_notMem_K y hy.2).1,
        (G.eq₁_of_mem_N' y hy.1).2.1.trans (G.eq₁_of_notMem_K y hy.2).2.1, hgN y hy⟩
  have hQ : Q ≤ (W₁ ⊓ A) ⊔ G.U' := by
    rintro y ((hy | hy) | hy)
    · have := hW.mem_sublevelOpens.1 hy
      exact Or.inl ⟨hδW₁ (show f y < δ by linarith), Or.inl hy⟩
    · exact Or.inl ⟨hy.1.2, Or.inr hy.2⟩
    · exact Or.inr (hW₂U' hy.2)
  have hψQ : Set.EqOn ψ' (G.ft 1) Q := by
    rintro y ((hy | hy) | hy)
    · rw [hψf y (by linarith [hW.mem_sublevelOpens.1 hy]), (hAfix y (Or.inl hy)).2.2]
    · rw [hV'ψ hy.1.1, hφ'W₁ hy.1.2, hgN y hy.2]
    · rw [hV'ψ hy.1, hφ'W₂ hy.2]
  set O₈ : Set M := (W : Set M) ∩ Q
  have hO₈sub : f ⁻¹' Set.Iio (-2 * ε) ∪ Dm ∪ G.ι '' closedBall 0 1 ⊆ O₈ := by
    rintro x ((hx | hx) | hx)
    · have hx' : f x < -2 * ε := hx
      have hxO : x ∈ O₇ := hW₁O₇ (hδW₁ (show f x < δ by linarith))
      exact ⟨hSW ⟨hxO, by rw [hψf x (by linarith)]; linarith⟩,
        Or.inl (Or.inl (hW.mem_sublevelOpens.2 hx'))⟩
    · have hxK := hf₁K x hx.2.2
      have hx0 : f x ≤ 0 := by rw [← hff₁ x hxK]; exact hx.2.2
      have hxW₁ : x ∈ W₁ := hδW₁ (show f x < δ by linarith)
      have hxV : x ∈ V' := hKV' hx
      refine ⟨hSW ⟨hW₁O₇ hxW₁, ?_⟩,
        Or.inl (Or.inr ⟨⟨hxV, hxW₁⟩, G.stableSet_inter_Icc_subset_N' hx, hxK⟩)⟩
      rw [hV'ψ hxV, hφ'W₁ hxW₁]
      linarith
    · have hxV : x ∈ V' := hV'1 (Or.inl (hι'1 ▸ hx))
      obtain ⟨y, hy, rfl⟩ := hx
      have hyR := closedBall_subset_closedBall hR1.le hy
      refine ⟨hSW ⟨hW₂O₇ (hιW₂ y hyR), ?_⟩, Or.inr ⟨hxV, hιW₂ y hyR⟩⟩
      rw [hV'ψ hxV, hφ'W₂ (hιW₂ y hyR), (G.eq₁_of_mem_image_closedBall _ ⟨y, hy, rfl⟩).2,
        hf₁ι y hyR]
      have : 0 ≤ ‖y‖ ^ 2 := by positivity
      linarith [mul_nonneg hp.le this]
  have hcritq := hE.mem_criticalPoints_and_stableSet_subset (W := W) (c₀ := c₀)
    (fun x hx hxc hxl ↦ (hψcrit x (hWO₇ hx) hxc hxl).imp (fun h ↦ h.trans hι'0)
      fun h ↦ ⟨h.2.1, h.2.2.1⟩) G.mem_criticalPoints_ft_one hS₁E G.isCompact_C.isClosed
    (fun y hy ↦ (G.image_C_subset 1 ⟨y, hy, rfl⟩).1) (fun y hy ↦ (G.eq_of_notMem_C 1 y hy).2.2)
    G.neg_lt_of_mem_C hc hp ha ha₂ hε
    (fun y hy ↦ hO₈sub (Or.inl (Or.inl hy))) (fun y hy ↦ hO₈sub (Or.inl (Or.inr hy)))
    (fun y hy ↦ hO₈sub (Or.inr (G.stableSet_inter_Ici ▸ hy))) fun y hy ↦ hff₁ y (hf₁K y hy.le)
  exact ⟨{ G with
    ψ' := ψ'
    c₀ := c₀
    lt_c₀ := hc₀p
    W := W
    σS := σS
    XS := XS
    isSteinStructureOn_W := hSt
    isCompact_sublevel := hWK
    O₈ := O₈
    isOpen_O₈ := W.isOpen.inter Q.isOpen
    O₈_subset_W := Set.inter_subset_left
    subset_O₈ := hO₈sub
    eq_of_mem_O₈ := fun x hx ↦
      IsSteinStructureOn.eq_of_le_sup_inf hSW₁ G.isSteinStructureOn_U' hAfix hQ hψQ hSt hx.2
    setOf_lt_eq := hlev
    mem_criticalPoints_and_stableSet_subset := hcritq }⟩

open Metric in
/-- Row 19k3 in `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`: the
points of `Δ⁻` above the level of the sphere of radius `r₃` lie on the disc. -/
private theorem SteinGerm.mem_image_ball_of_mem_stableSet [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
    (G : SteinGerm σ X f J₀ p a₂ ε) (hp : 0 < f p) (hff₁ : ∀ x ∉ G.K, G.f₁ x = f x)
    (hf₁K : ∀ y, G.f₁ y ≤ 0 → y ∉ G.K) {ι' : EuclideanSpace ℝ (Fin G.k) → M} {r₃ R : ℝ}
    (hr₃1 : 1 < r₃) (hr₃R : r₃ < R) (hRr : R < G.r) (hι'ι : Set.EqOn ι' G.ι (ball 0 r₃)) :
    ∀ y ∈ G.isWeinsteinStructure₁.flow.stableSet p ∩ G.f₁ ⁻¹' Set.Icc a₂ 0,
      f p * (1 - r₃ ^ 2) < f y → y ∈ ι' '' ball 0 r₃ := by
    rintro y ⟨hyS, hy₁, hy₂⟩ hy
    have hsub := G.isWeinsteinStructure₁.stableSet_inter_preimage_Ioi_subset_image_ball
      G.isManifoldNondegenerateCriticalPoint₁
      (by rw [finrank_euclideanSpace_fin, G.manifoldMorseIndex₁_eq])
      (G.isSmoothEmbedding.contMDiff.contMDiffOn.of_le (by simp))
      (fun x _ ↦ G.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x) G.image_ball_subset
      (fun x hx ↦ by rw [G.f₁_ι x hx, G.f₁_apply]; ring) (by rw [G.f₁_apply]; exact hp)
      G.stableSet_inter_Ici
      ⟨hr₃1, (hr₃R.trans hRr).le⟩
    obtain ⟨x, hx, rfl⟩ := hsub ⟨hyS, by
      rw [Set.mem_preimage, hff₁ y (hf₁K y hy₂), G.f₁_apply]
      simp only [Set.mem_Ioi]
      linarith⟩
    exact ⟨x, hx, hι'ι hx⟩

open Metric in
/-- The disc `ι'` of `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`,
lifted to the complex manifold of `J'` on `O₇`, is attached J-orthogonally to `{f ≤ 0}`. -/
private theorem SteinGerm.isJOrthogonallyAttached_lift_disc [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
    (G : SteinGerm σ X f J₀ p a₂ ε) (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : 0 < f p)
    (hff₁ : ∀ x ∉ G.K, G.f₁ x = f x) (hgN : ∀ y ∈ G.N' \ G.K, G.ft 1 y = f y)
    {O₇ : TopologicalSpace.Opens M} (hJ : (G.J'.restrictOpen O₇).IsIntegrable)
    {ι' : EuclideanSpace ℝ (Fin G.k) → M}
    (hι'e : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ∞ ι')
    (hι'O : ∀ x, ι' x ∈ O₇) {r₃ R : ℝ} (hr₃1 : 1 < r₃) (hr₃R : r₃ < R) (hRr : R < G.r)
    (hR1 : 1 < R) (hι'ι : Set.EqOn ι' G.ι (ball 0 r₃))
    (hf₁ι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R,
      G.f₁ (G.ι x) = f p * (1 - ‖x‖ ^ 2))
    (hι'S : Set.range ι' ⊆ G.isWeinsteinStructure_one.flow.stableSet p)
    (hι'U' : ∀ x, ι' x ∈ G.U') :
    IsJOrthogonallyAttached E (f ∘ IntegrableModel.val hJ) (IntegrableModel.lift hJ ι' hι'O) := by
  have hE := G.isWeinsteinStructure_one
  have hval := pos_and_eq_zero_of_eqOn_closedBall (ι' := ι')
    (fun x hx ↦ hι'ι (mem_ball_zero_iff.2 (hx.trans_lt hr₃1))) G.pos_of_mem_K
      G.pos₁_of_mem_K hff₁ hp
    fun x hx ↦ hf₁ι x (mem_closedBall_zero_iff.2 (hx.trans hR1.le))
  -- Along the sphere, `J'` maps the tangent space of the disc into the kernel of `df`: there
  -- `f = ft 1` nearby, and the disc lies in the stable set of `p` for the end structure.
  have hker : ∀ x : EuclideanSpace ℝ (Fin G.k), ‖x‖ = 1 → ∀ v, mvfderiv 𝓘(ℝ, E) f (ι' x)
      (G.J'.toEndomorphism (ι' x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ι' x v)) = 0 :=
    fun x hx v ↦ by
      have hxK : ι' x ∉ G.K := fun h ↦ (G.pos_of_mem_K _ h).ne' (hval.2 x hx)
      have hxN : ι' x ∈ G.N' := by
        rw [hι'ι (mem_ball_zero_iff.2 (hx.le.trans_lt hr₃1))]
        exact G.image_sphere_subset_N' ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩
      have hev : G.ft 1 =ᶠ[𝓝 (ι' x)] f :=
        Filter.eventually_of_mem ((G.isOpen_N'.inter G.isCompact_K.isClosed.isOpen_compl).mem_nhds
          ⟨hxN, hxK⟩) hgN
      rw [← hev.mvfderiv_eq]
      exact hE.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet
        G.isSteinStructureOn_U' G.isManifoldNondegenerateCriticalPoint_ft_one
        (hι'e.contMDiff.mdifferentiableAt (by simp)) hι'S (hι'U' x) v
  -- Along the sphere, `f = f₁` nearby and `f₁ ∘ ι' = f p (1 - ‖·‖²)`.
  have hrad : ∀ x : EuclideanSpace ℝ (Fin G.k), ‖x‖ = 1 → mvfderiv 𝓘(ℝ, E) f (ι' x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ι' x x) < 0 := fun x hx ↦ by
    have hxK : ι' x ∉ G.K := fun h ↦ (G.pos_of_mem_K _ h).ne' (hval.2 x hx)
    have hev : G.f₁ =ᶠ[𝓝 (ι' x)] f :=
      Filter.eventually_of_mem (G.isCompact_K.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦
        hff₁ y hy
    rw [← hev.mvfderiv_eq]
    refine mvfderiv_mfderiv_self_neg_of_eventuallyEq hx
      (G.isWeinsteinStructure₁.isGeneralizedMorse.contMDiff.mdifferentiableAt (by simp))
      (hι'e.contMDiff.mdifferentiableAt (by simp)) hp ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hx.le.trans_lt hr₃1))] with y hy
    rw [Function.comp_apply, hι'ι hy, G.f₁_ι y (ball_subset_ball (hr₃R.trans hRr).le hy)]
  exact isJOrthogonallyAttached_lift hJ hι'O (fun x _ ↦ hfs.mdifferentiableAt (by simp)) hval.1
    hval.2 hrad hker

open Metric in
/-- `ft 1 = f₁` at the image under `ι` of each point of the closed disc of radius `R < r` of a
Stein germ, on which `f₁` is the quadratic `f p * (1 - ‖x‖ ^ 2)`: inside the unit disc, and on
`N' ⊇ Δ⁻`. -/
private theorem SteinGerm.ft_one_ι_eq_f₁_ι [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
    (G : SteinGerm σ X f J₀ p a₂ ε) (hp : 0 < f p) {R : ℝ} (hRr : R < G.r)
    (hRa : a₂ < f p * (1 - R ^ 2))
    (hf₁ι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R,
      G.f₁ (G.ι x) = f p * (1 - ‖x‖ ^ 2))
    {x : EuclideanSpace ℝ (Fin G.k)} (hxR : x ∈ closedBall 0 R) :
    G.ft 1 (G.ι x) = G.f₁ (G.ι x) := by
  rcases le_or_gt ‖x‖ 1 with h1 | h1
  · exact (G.eq₁_of_mem_image_closedBall _ ⟨x, mem_closedBall_zero_iff.2 h1, rfl⟩).2
  refine (G.eq₁_of_mem_N' _ (G.stableSet_inter_Icc_subset_N'
    ⟨G.image_ball_subset ⟨x, closedBall_subset_ball hRr hxR, rfl⟩, ?_, ?_⟩)).2.2 <;>
    simp only [hf₁ι x hxR]
  · have : ‖x‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hxR) 2
    linarith [mul_le_mul_of_nonneg_left this hp.le]
  · have : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ h1.le
    linarith [mul_le_mul_of_nonneg_left this hp.le]

/-- The tangent images of a disc in the stable set of `p` for the end structure of a Stein germ,
inside `U'`, are totally real for `J'`. -/
private theorem SteinGerm.isTotallyReal_range_mfderiv_disc [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
    (G : SteinGerm σ X f J₀ p a₂ ε) {ι' : EuclideanSpace ℝ (Fin G.k) → M}
    (hι'e : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ∞ ι')
    (hι'S : Set.range ι' ⊆ G.isWeinsteinStructure_one.flow.stableSet p)
    (hι'U' : ∀ x, ι' x ∈ G.U') (x : EuclideanSpace ℝ (Fin G.k)) :
    IsTotallyReal (G.J'.toEndomorphism (ι' x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ι' x).toLinearMap) :=
  G.isWeinsteinStructure_one.isTotallyReal_range_mfderiv_of_range_subset_stableSet
    G.isManifoldNondegenerateCriticalPoint_ft_one
    (hι'e.contMDiff.mdifferentiableAt (by simp)) hι'S
    fun v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        almostComplexStructureAt_apply] using (G.isSteinStructureOn_U'.compatible
          G.isWeinsteinStructure_one.isSymplectic.isNondegenerate
          (hι'U' x)).tames v hv

open Metric in
/-- `f > -ε` on the closed unit disc of a Stein germ. -/
private theorem SteinGerm.f_ι_mem_Ioi [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {p : M} {a₂ ε : ℝ}
    (G : SteinGerm σ X f J₀ p a₂ ε) (hp : 0 < f p) (hε : 0 < ε)
    (hff₁ : ∀ x ∉ G.K, G.f₁ x = f x) {R : ℝ} (hR1 : 1 < R)
    (hf₁ι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R,
      G.f₁ (G.ι x) = f p * (1 - ‖x‖ ^ 2))
    (hK₁im : ∀ x ∈ G.K, f x ∈ Set.Ioo (-ε) (f p + ε))
    {x : EuclideanSpace ℝ (Fin G.k)} (hx : x ∈ closedBall 0 1) : f (G.ι x) ∈ Set.Ioi (-ε) := by
  have hxR := closedBall_subset_closedBall hR1.le hx
  by_cases hxK : G.ι x ∈ G.K
  · exact (hK₁im _ hxK).1
  have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
  rw [Set.mem_Ioi, ← hff₁ _ hxK, hf₁ι x hxR]
  linarith [mul_nonneg hp.le (sub_nonneg.2 this)]

open Metric in
/-- **The relative J-convex surrounding at the end of the Stein germ along the stable disc.**
Under the hypotheses of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`, with
levels `a₁ < a₂ < -3ε` such that `p` is the only critical point of `f` in
`f ⁻¹' [a₁, f p + ε]`, there is a `SteinSurround σ X f J₀ p a₂ ε`: a `SteinGerm`, as that
theorem gives, with end structure `E = (ωE, XE, fE)`, together with a function `ψ'`, a level
`c₀ > f p`, an open set `W` and a Stein structure `(σS, XS, ψ')` for `J'` on `W` with
`{x ∈ W | ψ' x ≤ c₀}` compact, and an open set `O₈ ⊆ W` around `{f < -2ε}`, the closed unit
disc and the part `Δ⁻` of the stable set of `p` for `(σ₁, X₁, f₁)` where `a₂ ≤ f₁ ≤ 0`, such
that

* `(σS, XS, ψ')` equals `E` over `O₈`;
* `ψ' < -2ε` exactly where `f < -2ε`;
* each critical point `q ∈ W` of `ψ'` with `ψ' q ≤ c₀` is a critical point of `fE` whose stable
  set for `XE` lies in `O₈`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J₀ σ X f O)
    (hO : f ⁻¹' Set.Iic 0 ⊆ O) {p : M} (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hp : 0 < f p) {a₁ a₂ : ℝ} (ha : a₁ < a₂) {ε : ℝ} (hε : 0 < ε) (hεp : ε < f p)
    (ha₂ : a₂ < -3 * ε)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Icc a₁ (f p + ε) ⊆ {p}) :
    Nonempty (SteinSurround σ X f J₀ p a₂ ε) := by
  have ha₂0 : a₂ < 0 := by linarith
  have hc' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Ico a₁ (f p) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hxa⟩ ↦ ?_
    obtain rfl : x = p := hc ⟨hx, hxa.1, by linarith [hxa.2]⟩
    exact lt_irrefl _ hxa.2
  obtain ⟨G⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc hS hO hpf hp ha ha₂0 hc' hε
      hεp
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hfc : Continuous f := hW.isProperMap.continuous
  have hE := G.isWeinsteinStructure_one
  set S₁ := G.isWeinsteinStructure₁.flow.stableSet p with hS₁
  set Dm := S₁ ∩ G.f₁ ⁻¹' Set.Icc a₂ 0 with hDm
  -- The values of `f` on `K` lie in `(-ε, f p + ε)`, as `K ⊆ C` and `ft 0 = f`.
  have hK₁im : ∀ x ∈ G.K, f x ∈ Set.Ioo (-ε) (f p + ε) := fun x hx ↦ by
    simpa [G.ft_zero] using G.image_C_subset 0 ⟨x, G.K_subset_C hx, rfl⟩
  -- `f = f₁` off `K`, and `f₁ ≤ 0` only off `K`.
  have hff₁ : ∀ x ∉ G.K, G.f₁ x = f x := fun x hx ↦ (G.eq₁_of_notMem_K x hx).2.2
  have hf₁K : ∀ y, G.f₁ y ≤ 0 → y ∉ G.K := fun y hy h ↦ by linarith [G.pos₁_of_mem_K y h]
  -- `ft 1 = f` on `N' \ K`.
  have hgN : ∀ y ∈ G.N' \ G.K, G.ft 1 y = f y := fun y hy ↦ by
    rw [(G.eq₁_of_mem_N' y hy.1).2.2, hff₁ y hy.2]
  /- Step 1: the radius `R` of the disc `ι '' closedBall 0 R ⊆ U'`, the radius `r₃` of 19h7
  and the reparametrization `ι' = ι ∘ σ'` of the disc by `ball 0 R`. -/
  obtain ⟨R, hR1, hRr, hRU', hRa⟩ :=
    exists_radius_image_closedBall_subset G.isSmoothEmbedding.isEmbedding.continuous G.U'.isOpen
      G.image_closedBall_subset_U' G.one_lt_r (f p) ha₂0
  set r₃ := (1 + R) / 2 with hr₃
  have hr₃1 : 1 < r₃ := by linarith
  have hr₃R : r₃ < R := by linarith
  obtain ⟨σ', hσ', hσ'r, hσ'id, -⟩ :=
    exists_isSmoothEmbedding_range_eq_ball_eqOn_id (E := EuclideanSpace ℝ (Fin G.k))
      (by linarith : (0 : ℝ) < R) hr₃R
  set ι' := G.ι ∘ σ' with hι'
  -- `ι' = ι` on the ball of radius `r₃`, and the values of `f₁` and `f` on the disc of radius `R`.
  have hι'ι : Set.EqOn ι' G.ι (ball 0 r₃) := fun x hx ↦ by
    rw [hι', Function.comp_apply, hσ'id hx, id]
  have hf₁ι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R,
      G.f₁ (G.ι x) = f p * (1 - ‖x‖ ^ 2) := fun x hx ↦ G.f₁_ι x (closedBall_subset_ball hRr hx)
  have hfι : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R, G.ι x ∉ G.K →
      f (G.ι x) = f p * (1 - ‖x‖ ^ 2) := fun x hx hxK ↦ (hff₁ _ hxK).symm.trans (hf₁ι x hx)
  /- Step 2 (row 19i1): the stable set of `p` for the end structure is `S₁`. -/
  have hXE : Set.EqOn (G.Xt 1) G.X₁ S₁ := by
    intro x hx
    rcases le_or_gt 0 (G.f₁ x) with h0 | h0
    · exact (G.eq₁_of_mem_image_closedBall x (G.stableSet_inter_Ici ▸ ⟨hx, h0⟩)).1
    rcases le_or_gt a₂ (G.f₁ x) with ha | ha
    · exact (G.eq₁_of_mem_N' x (G.stableSet_inter_Icc_subset_N' ⟨hx, ha, h0.le⟩)).2.1
    have hxK := hf₁K x h0.le
    have hxC : x ∉ G.C := fun h ↦ by linarith [G.neg_lt_of_mem_C x h, hff₁ x hxK]
    rw [(G.eq_of_notMem_C 1 x hxC).2.1, (G.eq₁_of_notMem_K x hxK).2.1]
  have hS₁E : hE.flow.stableSet p = S₁ :=
    G.isWeinsteinStructure₁.stableSet_eq_of_eqOn_stableSet hE hXE G.Xt_one_eventuallyEq
  /- Steps 3-4: the open sets `W₂` around the disc of radius `R` and `W₁` around `{f ≤ 0}`,
  which meet only where `ft 1 = f`. -/
  obtain ⟨W₂, hW₂o, hDW₂, hW₂U', hW₂f, δ, ⟨hδ0, hδp⟩, hδQ, hW₂δ⟩ :=
    exists_isOpen_image_closedBall_subset_and_sublevel hfc
      (hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _) (half_pos hp)
      G.isSmoothEmbedding.isEmbedding.continuous G.isCompact_C G.isCompact_K.isClosed G.isOpen_N'
      G.U'.isOpen (O.isOpen.inter G.isOpen_G') (fun x hx ↦ ⟨hO hx, G.preimage_Iic_subset_G' hx⟩)
      ha ha₂0 (by linarith : f p < f p + ε) hRa hRU' G.pos_of_mem_K (fun y hy ↦ (hK₁im y hy).2)
      hff₁ (fun x hx ↦ G.image_ball_subset ⟨x, closedBall_subset_ball hRr hx, rfl⟩)
      hf₁ι hp G.stableSet_inter_Icc_subset_N' hgN fun y hy ↦ (G.eq_of_notMem_C 1 y hy).2.2
  set W₁ : TopologicalSpace.Opens M := hW.sublevelOpens δ ⊓ O ⊓ ⟨G.G', G.isOpen_G'⟩
  set W₂' : TopologicalSpace.Opens M := ⟨W₂, hW₂o⟩
  have hW₁₂ : ∀ x ∈ W₁, x ∈ W₂ → G.ft 1 x = f x := fun x hx hx₂ ↦
    hW₂δ x hx₂ (hW.mem_sublevelOpens.1 hx.1.1)
  have hδW₁ : f ⁻¹' Set.Iio δ ⊆ W₁ := fun x hx ↦
    ⟨⟨hW.mem_sublevelOpens.2 hx, (hδQ hx).1⟩, (hδQ hx).2⟩
  /- Step 5: `J'` is integrable on `O₇ = W₁ ⊔ W₂`. -/
  have hJW₁ : (G.J'.restrictOpen W₁).IsIntegrable :=
    (hS.isIntegrable.restrictOpen_of_le fun x (hx : x ∈ W₁) ↦
      hx.1.2).restrictOpen_of_eqOn
      fun y (hy : y ∈ W₁) v ↦
        DFunLike.congr_fun (G.toEndomorphism_eq y hy.2).symm v
  have hJW₂ : (G.J'.restrictOpen W₂').IsIntegrable :=
    G.isSteinStructureOn_U'.isIntegrable.restrictOpen_of_le fun x (hx : x ∈ W₂) ↦ hW₂U' hx
  set O₇ := W₁ ⊔ W₂'
  have hJ : (G.J'.restrictOpen O₇).IsIntegrable := G.J'.isIntegrable_restrictOpen_sup hJW₁ hJW₂
  /- Step 6: the data of row 19h7. -/
  classical
  have hW₁O₇ : (W₁ : Set M) ⊆ O₇ := fun x hx ↦ Or.inl hx
  have hW₂O₇ : (W₂ : Set M) ⊆ O₇ := fun x hx ↦ Or.inr hx
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := hW.isGeneralizedMorse.contMDiff
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O₇ := hfs.contMDiffOn
  have hδ₀ : 0 < δ / 2 := half_pos hδ0
  have hφO : f ⁻¹' Set.Iic (δ / 2) ⊆ O₇ := fun x (hx : f x ≤ δ / 2) ↦
    hW₁O₇ (hδW₁ (show f x < δ by linarith))
  have hφK : IsCompact (f ⁻¹' Set.Iic (δ / 2)) :=
    hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _
  have hφc : ∀ x, f x ∈ Set.Icc 0 (δ / 2) → x ∉ criticalPoints 𝓘(ℝ, E) f := by
    intro x hx hxc
    obtain rfl : x = p := hc ⟨hxc, by linarith [hx.1], by linarith [hx.2]⟩
    linarith [hx.2]
  have hι'e : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin G.k)) 𝓘(ℝ, E) ∞ ι' :=
    G.isSmoothEmbedding.comp_of_boundaryless hσ' (by simp)
  have hι'W₂ : ∀ x, ι' x ∈ W₂ := fun x ↦ hDW₂ ⟨σ' x,
    ball_subset_closedBall (hσ'r ▸ Set.mem_range_self x), rfl⟩
  have hι'O : ∀ x, ι' x ∈ O₇ := fun x ↦ hW₂O₇ (hι'W₂ x)
  set φ' : M → ℝ := (W₂ : Set M).piecewise (G.ft 1) f
  obtain ⟨m₀, hm₀⟩ := hW.bddBelow
  set a₀ := min (m₀ - 1) (-3 * ε - 1)
  have ha₀f : ∀ x, a₀ < f x := fun x ↦
    (min_le_left _ _).trans_lt (by linarith [hm₀ ⟨x, rfl⟩])
  have ha₀2 : -2 * ε ∈ Set.Ioo a₀ 0 :=
    ⟨(min_le_right _ _).trans_lt (by linarith), by linarith⟩
  have hDmf : Dm ⊆ f ⁻¹' Set.Icc a₀ 0 := by
    rintro x ⟨-, -, hx₂⟩
    exact ⟨(ha₀f x).le, by rw [← hff₁ x (hf₁K x hx₂)]; exact hx₂⟩
  have hι'0 : ι' 0 = p := (hι'ι (mem_ball_self (by linarith))).trans G.ι_zero
  have hι'1 : ι' '' closedBall 0 1 = G.ι '' closedBall 0 1 :=
    Set.image_congr fun x hx ↦ hι'ι (closedBall_subset_ball hr₃1 hx)
  have hφ'W₂ : Set.EqOn φ' (G.ft 1) W₂ := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hφ'W₁ : Set.EqOn φ' f W₁ := by
    intro x hx
    by_cases hx₂ : x ∈ W₂
    · rw [hφ'W₂ hx₂, hW₁₂ x hx hx₂]
    · exact Set.piecewise_eq_of_notMem _ _ _ hx₂
  have hfEs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (G.ft 1) := hE.isGeneralizedMorse.contMDiff
  have hφ'O : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ' O₇ :=
    (contMDiffOn_union_iff_of_isOpen W₁.isOpen hW₂o).2
      ⟨hfs.contMDiffOn.congr hφ'W₁, hfEs.contMDiffOn.congr hφ'W₂⟩
  have hφ'φ : Set.EqOn φ' f (f ⁻¹' Set.Iic 0) := fun x (hx : f x ≤ 0) ↦
    hφ'W₁ (hδW₁ (show f x < δ by linarith))
  have hpφ' : φ' p = f p := by
    rw [hφ'W₂ (hι'0 ▸ hι'W₂ 0), G.ft_one_apply]
  have hφ'0 : 0 < φ' (ι' 0) := by rw [hι'0, hpφ']; exact hp
  have hφ'p : φ' =ᶠ[𝓝 p] G.f₁ := by
    filter_upwards [hW₂o.mem_nhds (hι'0 ▸ hι'W₂ 0), G.ft_one_eventuallyEq] with x hx₂ hxN
    rw [hφ'W₂ hx₂, hxN]
  have hcrit : ι' 0 ∈ criticalPoints 𝓘(ℝ, E) φ' := by
    rw [hι'0, hφ'p.mem_criticalPoints_iff]
    exact G.isManifoldNondegenerateCriticalPoint₁.mem_criticalPoints
  -- The disc of radius `R` lies in `W₂`, where `φ' = ft 1`.
  have hιW₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R, G.ι x ∈ W₂ := fun x hx ↦
    hDW₂ ⟨x, hx, rfl⟩
  have hφ'ι : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin G.k)) r₃,
      φ' (ι' x) = φ' (ι' 0) * (1 - ‖x‖ ^ 2) := by
    intro x hx
    have hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin G.k)) R :=
      ball_subset_closedBall (ball_subset_ball hr₃R.le hx)
    rw [hι'ι hx, hι'0, hpφ', hφ'W₂ (hιW₂ x hxR), ← hf₁ι x hxR]
    exact G.ft_one_ι_eq_f₁_ι hp hRr hRa hf₁ι hxR
  have hιU₀ : ι' '' closedBall 0 1 ⊆ W₂ ∩ f ⁻¹' Set.Ioi (-ε) := by
    rw [hι'1]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hιW₂ x (closedBall_subset_closedBall hR1.le hx),
      G.f_ι_mem_Ioi hp hε hff₁ hR1 hf₁ι hK₁im hx⟩
  -- Row 19k3: the points of `Δ⁻` above the level of the sphere of radius `r₃` lie on the disc.
  have hKι : ∀ y ∈ Dm, φ' (ι' 0) * (1 - r₃ ^ 2) < f y → y ∈ ι' '' ball 0 r₃ := fun y hy h ↦
    G.mem_image_ball_of_mem_stableSet hp hff₁ hf₁K hr₃1 hr₃R hRr hι'ι y hy
      (by rwa [hι'0, hpφ'] at h)
  have hφ'c : ∀ x ∈ O₇, x ∈ criticalPoints 𝓘(ℝ, E) φ' → x = ι' 0 ∨ f x < 0 := by
    rintro x (hx₁ | hx₂) hxc
    · -- On `W₁`, `φ' = f`, whose critical points below `δ` lie below `0`.
      have hev : φ' =ᶠ[𝓝 x] f := Filter.eventually_of_mem (W₁.isOpen.mem_nhds hx₁) hφ'W₁
      have hxf : x ∈ criticalPoints 𝓘(ℝ, E) f := hev.mem_criticalPoints_iff.1 hxc
      refine Or.inr (lt_of_not_ge fun h0 ↦ ?_)
      have hxδ : f x < δ := hW.mem_sublevelOpens.1 hx₁.1.1
      obtain rfl : x = p := hc ⟨hxf, by linarith, by linarith⟩
      linarith
    · -- On `W₂`, `φ' = ft 1`, whose critical points are those of `f`, so `p` there.
      have hev : φ' =ᶠ[𝓝 x] G.ft 1 := Filter.eventually_of_mem (hW₂o.mem_nhds hx₂) hφ'W₂
      have hxE : x ∈ criticalPoints 𝓘(ℝ, E) (G.ft 1) := hev.mem_criticalPoints_iff.1 hxc
      have hxf := hW₂f hx₂
      exact Or.inl
        ((hc ⟨G.criticalPoints_subset 1 hxE, hxf.1.le, hxf.2.le⟩ : x = p).trans hι'0.symm)
  -- The Hessian data of 19k at `p`, read for `ι'`, whose derivative at `0` is that of `ι`.
  have hsplit := hasDefiniteSplit_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by linarith))) hι'ι)
    hι'0 hφ'p G.hasDefiniteSplit
  -- The strict plurisubharmonicity of `f` and `φ'` read through the complex manifold of `J'` on
  -- `O₇`: on `W₁` from `hS`, as `J' = J₀` there, and on `W₂` from `hSU'`.
  have hSW₁ : IsSteinStructureOn G.J' σ X f W₁ :=
    (hS.mono fun x (hx : x ∈ W₁) ↦ hx.1.2).congr
      (fun x (hx : x ∈ W₁) ↦ G.toEndomorphism_eq x hx.2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl
  have hSW₂ : IsSteinStructureOn G.J' (G.ωt 1) (G.Xt 1) φ' W₂' :=
    (G.isSteinStructureOn_U'.mono fun x (hx : x ∈ W₂) ↦ hW₂U' hx).congr (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hφ'W₂
  have hφs : ∀ q, f (IntegrableModel.val hJ q) ≤ δ / 2 →
      IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hJ hφ) q := fun q hq ↦
    (hSW₁.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le le_sup_left hJ hφ
      (hδW₁ (show f (IntegrableModel.val hJ q) < δ by linarith))).1
  have hφ's := isManifoldStrictlyPlurisubharmonicAt_compVal_sup hJ hφ'O
    (hSW₁.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hφ'W₁) hSW₂
  -- The tangent images of `ι'` are totally real for `J'`: `ι'` maps into the stable set of `p`
  -- for the end structure, whose form tames `J'` on `U' ⊇ W₂`.
  have hι'S : Set.range ι' ⊆ hE.flow.stableSet p := by
    rintro _ ⟨x, rfl⟩
    rw [hS₁E]
    have hx : σ' x ∈ ball (0 : EuclideanSpace ℝ (Fin G.k)) R := hσ'r ▸ Set.mem_range_self x
    exact G.image_ball_subset ⟨σ' x, ball_subset_ball hRr.le hx, rfl⟩
  have hιR := G.isTotallyReal_range_mfderiv_disc hι'e hι'S fun x ↦ hW₂U' (hι'W₂ x)
  have hatt := G.isJOrthogonallyAttached_lift_disc hfs hp hff₁ hgN hJ hι'e hι'O hr₃1 hr₃R hRr
    hR1 hι'ι hf₁ι hι'S fun x ↦ hW₂U' (hι'W₂ x)
  /- Step 7: row 19h7. -/
  have H := exists_surround_eqOn_steinGerm_of_isIntegrable (J := G.J') (O := O₇) hJ hφ hδ₀ hφO
    hφs hφK hφc hι'e hι'O hιR (h := hatt) (φ' := φ') (r := r₃) hr₃1
    hφ'O hφ's hφ'φ hφ'c hφ'ι
    hφ'0 hcrit hsplit ha₀2 G.isCompact_stableSet_inter_Icc hDmf hKι
    (U₀ := W₂ ∩ f ⁻¹' Set.Ioi (-ε))
    (hU₀ := hW₂o.inter (isOpen_Ioi.preimage hfc)) hιU₀
  obtain ⟨U, -, -, -, hUU₀, κ, -, -, -, hκid, -, ψ', hψ', -, c₀, hc₀, V', hV'o,
    -, hV'ψ, hV'1, hKV', hκU, ha₂ψ, hψs, hψK, -, -, hψcrit⟩ := H
  exact G.nonempty_steinSurround_of_surround hW hp ha hε ha₂ hc hS₁E hW₂o hW₁O₇ hW₂O₇ hJ hδ0
    hδW₁ (fun x hx ↦ hW₂U' hx) hSW₁ hφ'W₁ hφ'W₂ hgN hff₁ hf₁K hι'0 hι'1 hR1 hιW₂ hf₁ι ha₀f hUU₀
    hκid hψ' (hpφ' ▸ hι'0 ▸ hc₀) hV'o hV'ψ hV'1 hKV' hκU ha₂ψ hψs hψK hψcrit

end SymplecticGeometry

end
