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

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`.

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
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := (isCompact_closedBall (0 : F) 1).exists_cthickening_subset_open
    (hU.preimage hι) fun x hx ↦ hιU ⟨x, hx, rfl⟩
  rw [cthickening_closedBall hδ₁.le zero_le_one] at hδ₁U
  -- A radius slightly above `1` meets the three bounds.
  have hlim : Filter.Tendsto (fun R : ℝ ↦ c * (1 - R ^ 2)) (𝓝 1) (𝓝 0) := by
    have : Continuous (fun R : ℝ ↦ c * (1 - R ^ 2)) := by fun_prop
    simpa using this.tendsto 1
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (lt_mem_nhds ha))
  set R := 1 + min (min δ₁ (r - 1)) η / 2 with hRdef
  have hm : 0 < min (min δ₁ (r - 1)) η := lt_min (lt_min hδ₁ (by linarith)) hη
  have h1 := min_le_left (min δ₁ (r - 1)) η
  have h2 := min_le_right (min δ₁ (r - 1)) η
  have h3 := min_le_left δ₁ (r - 1)
  have h4 := min_le_right δ₁ (r - 1)
  refine ⟨R, by linarith, by linarith, ?_, hηa ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hδ₁U (closedBall_subset_closedBall (by linarith) hx)
  · rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith

/-- A function that is, with some forms and fields, a Stein structure for `J` on two open sets
`O₁` and `O₂` is strictly plurisubharmonic at every point of the complex manifold of `J` on
`O₁ ⊔ O₂`. -/
private theorem isManifoldStrictlyPlurisubharmonicAt_compVal_sup
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O₁ O₂ : TopologicalSpace.Opens M}
    (hJ : (J.restrictOpen (O₁ ⊔ O₂)).IsIntegrable) {φ : M → ℝ}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ (O₁ ⊔ O₂ : TopologicalSpace.Opens M))
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} {X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (h₁ : IsSteinStructureOn J σ₁ X₁ φ O₁) (h₂ : IsSteinStructureOn J σ₂ X₂ φ O₂) (q) :
    IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hJ hφ) q := by
  rcases IntegrableModel.val_mem hJ q with hq | hq
  · exact (h₁.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le le_sup_left hJ hφ hq).1
  · exact (h₂.isManifoldStrictlyPlurisubharmonicAt_compVal_and_of_le le_sup_right hJ hφ hq).1

/-- The form of a Stein structure on `O`, if nondegenerate, tames its almost complex structure at
every point of `O`. -/
private theorem IsSteinStructureOn.eval₂_pos {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {O : TopologicalSpace.Opens M} (h : IsSteinStructureOn J σ X f O) (hσ : σ.IsNondegenerate)
    {x : M} (hx : x ∈ O) (v : TangentSpace 𝓘(ℝ, E) x) (hv : v ≠ 0) :
    0 < σ.eval₂ x v (J x v) := by
  have := (h.compatible hσ hx).tames v hv
  rwa [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, almostComplexStructureAt_apply] at this

/-- A Stein structure `(J|_W, σS, XS, ψ|_W)` on all of an open set `W` agrees, at the points of
`W` in an open set `U`, with `(σ, X)`, if `ψ = f` on `U` and `(J, σ, X, f)` agrees on `U` with
a Stein structure `(J₁, σ₁, X₁, f₁)` on an open set `O₁ ≥ U`. -/
private theorem IsSteinStructureOn.eq_of_restrictOpen {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {W U : TopologicalSpace.Opens M} {σS : SmoothTwoForm 𝓘(ℝ, E) W}
    {XS : (x : W) → TangentSpace 𝓘(ℝ, E) x} {ψ : M → ℝ}
    (hSt : IsSteinStructureOn (J.restrictOpen W) σS XS (ψ ∘ Subtype.val) ⊤)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M}
    {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f₁ : M → ℝ} {O₁ : TopologicalSpace.Opens M}
    (h₁ : IsSteinStructureOn J₁ σ₁ X₁ f₁ O₁) (hU : U ≤ O₁)
    (hJ : ∀ x ∈ U, J.toEndomorphism x = J₁.toEndomorphism x) (hσ : ∀ x ∈ U, σ.val x = σ₁.val x)
    (hX : ∀ x ∈ U, X x = X₁ x) (hff : Set.EqOn f f₁ U) (hf : Set.EqOn ψ f U) (x : W)
    (hx : (x : M) ∈ U) :
    σS.val x = σ.val x ∧ XS x = X x := by
  have h : IsSteinStructureOn J σ X f U := (h₁.mono hU).congr hJ hσ hX hff
  have h' := h.pullback (TauCeti.isLocalDiffeomorph_subtype_val (U := W))
  rw [localPullback_subtype_val] at h'
  have H := h'.eq_of_eqOn (hSt.mono le_top) (fun y hy ↦ hf hy) (x := x) hx
  rwa [SmoothForm.coe_mpullback_subtype_val_apply, VectorField.mpullback_subtypeVal_apply] at H

omit [FiniteDimensional ℂ E] in
/-- The Hessian data at `p` of the relative surrounding pass to a map `ι'` equal to `ι` near `0`
with `ι' 0 = p`, and to a function `φ'` equal to `f₁` near `p`, the span of `J (range dι) ∪ C₁`
becoming the sum `J (range dι) ⊔ C₁`. -/
private theorem hessianData_of_eventuallyEq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι ι' : F → M} (hι : ι' =ᶠ[𝓝 0] ι) {p : M} (h0 : ι' 0 = p)
    {φ' f₁ : M → ℝ} (hφ : φ' =ᶠ[𝓝 p] f₁) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {C₁ : Submodule ℝ E} (hC₁J : ∀ v ∈ C₁, J.toEndomorphism p v ∈ C₁)
    (hC₁ : IsCompl ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E).range ⊔
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E).range.map
        (J.toEndomorphism p : E →L[ℝ] E).toLinearMap) C₁)
    (hT₁ : ∀ v ∈ Set.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E), v ≠ 0 →
      criticalHessian 𝓘(ℝ, E) f₁ p v v < 0)
    (hN₁ : ∀ v ∈ Submodule.span ℝ ((J.toEndomorphism p : E →L[ℝ] E) ''
        Set.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E) ∪ (C₁ : Set E)), v ≠ 0 →
      0 < criticalHessian 𝓘(ℝ, E) f₁ p v v)
    (hTN₁ : ∀ v ∈ Set.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E),
      ∀ w ∈ Submodule.span ℝ ((J.toEndomorphism p : E →L[ℝ] E) ''
        Set.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 : F →L[ℝ] E) ∪ (C₁ : Set E)),
      criticalHessian 𝓘(ℝ, E) f₁ p v w = 0) :
    (∀ v ∈ C₁, J.toEndomorphism (ι' 0) v ∈ C₁) ∧
    IsCompl (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap ⊔
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap).map
        (J.toEndomorphism (ι' 0)).toLinearMap) C₁ ∧
    ((-(criticalHessian 𝓘(ℝ, E) φ' (ι' 0)).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap)).PosDef ∧
    ((criticalHessian 𝓘(ℝ, E) φ' (ι' 0)).toBilinForm.toQuadraticMap.restrict
      ((LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap).map
        (J.toEndomorphism (ι' 0)).toLinearMap ⊔ C₁)).PosDef ∧
    (∀ v ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap,
      ∀ w ∈ (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0).toLinearMap).map
        (J.toEndomorphism (ι' 0)).toLinearMap ⊔ C₁,
        criticalHessian 𝓘(ℝ, E) φ' (ι' 0) v w = 0) := by
  subst h0
  have hd : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' 0 = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0 := hι.mfderiv_eq
  have hHp : criticalHessian 𝓘(ℝ, E) φ' (ι' 0) = criticalHessian 𝓘(ℝ, E) f₁ (ι' 0) :=
    criticalHessian_congr_of_eventuallyEq hφ
  -- `span (j '' T ∪ C₁) = span (j '' T) ⊔ C₁ = T.map j ⊔ C₁`, stated for maps between the model
  -- spaces, where `rw` sees the module structures.
  have key : ∀ (L : F →L[ℝ] E) (l : E →L[ℝ] E) (D : Submodule ℝ E),
      Submodule.span ℝ (l '' Set.range L ∪ (D : Set E)) =
        (LinearMap.range L.toLinearMap).map l.toLinearMap ⊔ D := fun L l D ↦ by
    rw [Submodule.span_union, Submodule.span_eq, ← ContinuousLinearMap.coe_coe l,
      Submodule.span_image, ← ContinuousLinearMap.coe_coe L, ← LinearMap.coe_range,
      Submodule.span_eq]
  have hspan := key (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) (J.toEndomorphism (ι' 0)) C₁
  refine ⟨hC₁J, by rw [hd]; exact hC₁, ?_, ?_, ?_⟩
  · rw [hHp, hd]
    rintro ⟨v, hv⟩ hv0
    have h := hT₁ v hv fun h ↦ hv0 (Subtype.ext h)
    rw [QuadraticMap.restrict_apply, _root_.neg_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    exact neg_pos.2 h
  · rw [hHp, hd]
    rintro ⟨v, hv⟩ hv0
    have h := hN₁ v (hspan ▸ hv) fun h ↦ hv0 (Subtype.ext h)
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply]
    exact h
  · rw [hHp, hd]
    exact fun v hv w hw ↦ hTN₁ v hv w (hspan ▸ hw)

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

/-- A disc attached `J`-orthogonally to `{φ ≤ 0}` on `M`, inside an open set `O` where `J` is
integrable, lifts to a disc attached J-orthogonally to `{φ ∘ e ≤ 0}` on the complex manifold of
`J` on `O`, with `e : N → M` its map: the conditions on values move along `e ∘ lift = ι`, and
those on derivatives along `de`, which carries `i` to `J`. -/
private theorem isJOrthogonallyAttached_lift {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : TopologicalSpace.Opens M}
    (hJ : (J.restrictOpen O).IsIntegrable) {φ : M → ℝ} {ι : F → M} (hιO : ∀ x, ι x ∈ O)
    (hφ : ∀ x : F, ‖x‖ = 1 → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (ι x))
    (hpos : ∀ x : F, ‖x‖ < 1 → 0 < φ (ι x)) (heq : ∀ x : F, ‖x‖ = 1 → φ (ι x) = 0)
    (hrad : ∀ x : F, ‖x‖ = 1 →
      mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x x) < 0)
    (hker : ∀ x : F, ‖x‖ = 1 → ∀ v : F,
      mvfderiv 𝓘(ℝ, E) φ (ι x) (J.toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v)) = 0) :
    IsJOrthogonallyAttached E (φ ∘ IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO) := by
  have hv := IntegrableModel.val_lift hJ ι hιO
  -- The chain rule through `e` at the points of the lifted sphere.
  have hchain : ∀ x : F, ‖x‖ = 1 → ∀ w,
      mvfderiv 𝓘(ℝ, E) (φ ∘ IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x) w =
        mvfderiv 𝓘(ℝ, E) φ (ι x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x) w) :=
    fun x hx w ↦ by
      rw [mvfderiv_comp_apply _ (by rw [hv]; exact hφ x hx)
        ((IntegrableModel.contMDiff_val hJ).mdifferentiableAt (by simp)), hv]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx v ↦ ?_⟩
  · rw [Function.comp_apply, hv]
    exact hpos x hx
  · rw [Function.comp_apply, hv]
    exact heq x hx
  · -- `rw` cannot move the vector from the tangent space at `e (lift x)` to that at `ι x`.
    rw [hchain x hx]
    exact (congrArg (mvfderiv 𝓘(ℝ, E) φ (ι x))
      (IntegrableModel.mfderiv_val_mfderiv_lift hJ hιO x)).trans_lt (hrad x hx)
  · -- `de` carries `i` to `J`.
    have hI := (isPseudoholomorphic_iff.1 (IntegrableModel.isPseudoholomorphic_val hJ)
      (IntegrableModel.lift hJ ι hιO x)).mfderiv_apply_commute
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (IntegrableModel.lift hJ ι hιO) x v)
    refine (hchain x hx _).trans ?_
    refine (congrArg (mvfderiv 𝓘(ℝ, E) φ (ι x))
      ((congrArg
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x))
        (ofComplexManifold_apply (E := E) (IntegrableModel.lift hJ ι hιO x)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (IntegrableModel.lift hJ ι hιO) x v : E)).symm).trans
        (hI.trans ?_))).trans (hker x hx v)
    exact (congrArg (fun w ↦ J.toEndomorphism (IntegrableModel.val hJ
      (IntegrableModel.lift hJ ι hιO x)) w)
        (IntegrableModel.mfderiv_val_mfderiv_lift hJ hιO v)).trans (by rw [hv])

open Metric in
/-- **The relative J-convex surrounding at the end of the Stein germ along the stable disc.**
Under the hypotheses of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`, with
levels `a₁ < a₂ < -3ε` such that `p` is the only critical point of `f` in
`f ⁻¹' [a₁, f p + ε]`, its conclusion holds, with end structure `E = (ωE, XE, fE)`, and
moreover there are a function `ψ'`, a level `c₀ > f p`, an open set `W` and a Stein structure
`(σS, XS, ψ')` for `J'` on `W` with `{x ∈ W | ψ' x ≤ c₀}` compact, and an open set `O₈ ⊆ W`
around `{f < -2ε}`, `Δ⁻` and the closed unit disc, such that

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
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      ∃ hH : IsWeinsteinHomotopy ωt Xt ft, ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
    ∃ C : Set M, IsCompact C ∧ (∀ x ∈ C, -ε < f x) ∧
      (∀ t, ∀ x ∉ C, (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ t, ft t '' C ⊆ Set.Ioo (-ε) (f p + ε)) ∧
      (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Set.Ioo (-ε) (f p + ε) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
    ∃ (σ₁ : SmoothTwoForm 𝓘(ℝ, E) M) (X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f₁ : M → ℝ)
      (hW₁ : IsWeinsteinStructure σ₁ X₁ f₁),
    ∃ K ⊆ C, IsCompact K ∧ (∀ x ∈ K, 0 < f x) ∧ (∀ x ∈ K, 0 < f₁ x) ∧
      (∀ x ∉ K, σ₁.val x = σ.val x ∧ X₁ x = X x ∧ f₁ x = f x) ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₁ p ∧ f₁ p = f p ∧
    ∃ k : ℕ, manifoldMorseIndex 𝓘(ℝ, E) f p = k ∧ manifoldMorseIndex 𝓘(ℝ, E) f₁ p = k ∧
    ∃ (ι : EuclideanSpace ℝ (Fin k) → M) (r : ℝ),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧
      ι 0 = p ∧ 1 < r ∧ ι '' ball 0 r ⊆ hW₁.flow.stableSet p ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)) ∧
      hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Ici 0 = ι '' closedBall 0 1 ∧
      IsCompact (hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0) ∧
    ∃ N' : Set M, IsOpen N' ∧ hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ N' ∧ p ∈ N' ∧
      ι '' sphere 0 1 ⊆ N' ∧
      (∀ x ∈ N', (ωt 1).val x = σ₁.val x ∧ Xt 1 x = X₁ x ∧ ft 1 x = f₁ x) ∧
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (U' : TopologicalSpace.Opens M),
      (∃ C₁ : Submodule ℝ E, (∀ v ∈ C₁, J'.toEndomorphism p v ∈ C₁) ∧
        IsCompl ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E).range ⊔
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E).range.map
              (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap) C₁ ∧
        (∀ v ∈ Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E), v ≠ 0 → criticalHessian 𝓘(ℝ, E) f₁ p v v < 0) ∧
        (∀ v ∈ Submodule.span ℝ ((J'.toEndomorphism p : E →L[ℝ] E) ''
            Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
              EuclideanSpace ℝ (Fin k) →L[ℝ] E) ∪ (C₁ : Set E)), v ≠ 0 →
          0 < criticalHessian 𝓘(ℝ, E) f₁ p v v) ∧
        (∀ v ∈ Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E),
          ∀ w ∈ Submodule.span ℝ ((J'.toEndomorphism p : E →L[ℝ] E) ''
            Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
              EuclideanSpace ℝ (Fin k) →L[ℝ] E) ∪ (C₁ : Set E)),
          criticalHessian 𝓘(ℝ, E) f₁ p v w = 0)) ∧
      ι '' closedBall 0 1 ⊆ U' ∧ N' ⊆ U' ∧ IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) U' ∧
      (∀ x ∈ ι '' closedBall 0 1, Xt 1 x = X₁ x ∧ ft 1 x = f₁ x) ∧
      ∃ G' : Set M, IsOpen G' ∧ hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ G' ∧
        f ⁻¹' Set.Iic 0 ⊆ G' ∧ (∀ x ∈ G', J'.toEndomorphism x = J₀.toEndomorphism x) ∧
    ∃ (ψ' : M → ℝ) (c₀ : ℝ), f p < c₀ ∧
    ∃ (W : TopologicalSpace.Opens M) (σS : SmoothTwoForm 𝓘(ℝ, E) W)
      (XS : (x : W) → TangentSpace 𝓘(ℝ, E) x),
      IsSteinStructureOn (J'.restrictOpen W) σS XS (ψ' ∘ Subtype.val) ⊤ ∧
      IsCompact {x : W | ψ' x ≤ c₀} ∧
    ∃ O₈ : Set M, IsOpen O₈ ∧ O₈ ⊆ W ∧
      f ⁻¹' Set.Iio (-2 * ε) ∪ (hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0) ∪
        ι '' closedBall 0 1 ⊆ O₈ ∧
      (∀ x : W, (x : M) ∈ O₈ →
        σS.val x = (ωt 1).val x ∧ XS x = Xt 1 x ∧ ψ' x = ft 1 x) ∧
      {x | ψ' x < -2 * ε} = {x | f x < -2 * ε} ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) (ψ' ∘ Subtype.val : W → ℝ) ∩ {x | ψ' x ≤ c₀},
        (q : M) ∈ criticalPoints 𝓘(ℝ, E) (ft 1) ∧
          (hH.isWeinsteinStructure 1).flow.stableSet q ⊆ O₈ := by
  have ha₂0 : a₂ < 0 := by linarith
  have hc' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Ico a₁ (f p) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hxa⟩ ↦ ?_
    obtain rfl : x = p := hc ⟨hx, hxa.1, by linarith [hxa.2]⟩
    exact lt_irrefl _ hxa.2
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, C, hC, hCf, hCfix, hCcrit, hCim, hreg, σ₁, X₁, f₁, hW₁,
    K₁, hK₁C, hK₁, hK₁f, hK₁f₁, hK₁fix, hnd₁, hp₁, k, hidx, hidx₁, ι, r, hι, hι0, hr, hιs, hιf,
    hιc, hΔc, N', hN', hΔN', hpN', hsN', hN'fix, J', U', hHess, hιU', hN'U', hSU', hιE, G', hG',
    hΔG', hfG', hJG'⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc hS hO hpf hp ha ha₂0 hc' hε
      hεp
  refine ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, C, hC, hCf, hCfix, hCcrit, hCim, hreg, σ₁, X₁, f₁, hW₁,
    K₁, hK₁C, hK₁, hK₁f, hK₁f₁, hK₁fix, hnd₁, hp₁, k, hidx, hidx₁, ι, r, hι, hι0, hr, hιs, hιf,
    hιc, hΔc, N', hN', hΔN', hpN', hsN', hN'fix, J', U', hHess, hιU', hN'U', hSU', hιE, G', hG',
    hΔG', hfG', hJG', ?_⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hfc : Continuous f := hW.isProperMap.continuous
  have hE := hH.isWeinsteinStructure 1
  set S₁ := hW₁.flow.stableSet p with hS₁
  set Dm := S₁ ∩ f₁ ⁻¹' Set.Icc a₂ 0 with hDm
  -- The values of `f` on `K₁` lie in `(-ε, f p + ε)`, as `K₁ ⊆ C` and `ft 0 = f`.
  have hK₁im : ∀ x ∈ K₁, f x ∈ Set.Ioo (-ε) (f p + ε) := fun x hx ↦ by
    simpa [hf0] using hCim 0 ⟨x, hK₁C hx, rfl⟩
  -- `f = f₁` off `K₁`.
  have hff₁ : ∀ x ∉ K₁, f₁ x = f x := fun x hx ↦ (hK₁fix x hx).2.2
  /- Step 1: the radius `R` of the disc `ι '' closedBall 0 R ⊆ U'`, the radius `r₃` of 19h7
  and the reparametrization `σ'` of `ball 0 R`. -/
  obtain ⟨R, hR1, hRr, hRU', hRa⟩ :=
    exists_radius_image_closedBall_subset hι.isEmbedding.continuous U'.isOpen hιU' hr (f p) ha₂0
  set r₃ := (1 + R) / 2 with hr₃
  have hr₃1 : 1 < r₃ := by linarith
  have hr₃R : r₃ < R := by linarith
  obtain ⟨σ', hσ', hσ'r, hσ'id, -⟩ :=
    exists_isSmoothEmbedding_range_eq_ball_eqOn_id (E := EuclideanSpace ℝ (Fin k))
      (by linarith : (0 : ℝ) < R) hr₃R
  /- Step 2 (row 19i1): the stable set of `p` for the end structure is `S₁`. -/
  have hXE : Set.EqOn (Xt 1) X₁ S₁ := by
    intro x hx
    rcases le_or_gt 0 (f₁ x) with h0 | h0
    · exact (hιE x (hιc ▸ ⟨hx, h0⟩)).1
    rcases le_or_gt a₂ (f₁ x) with ha | ha
    · exact (hN'fix x (hΔN' ⟨hx, ha, h0.le⟩)).2.1
    have hxK : x ∉ K₁ := fun h ↦ by linarith [hK₁f₁ x h]
    have hxC : x ∉ C := fun h ↦ by linarith [hCf x h, hff₁ x hxK]
    rw [(hCfix 1 x hxC).2.1, (hK₁fix x hxK).2.1]
  have hS₁E : hE.flow.stableSet p = S₁ :=
    hW₁.stableSet_eq_of_eqOn_stableSet hE hXE
      (Filter.eventually_of_mem (hN'.mem_nhds hpN') fun x hx ↦ (hN'fix x hx).2.1)
  /- Step 3: the good set `Γ`, on which `ft 1 = f`, and the compact `Bd` off it. -/
  set Γ := (N' \ K₁) ∪ Cᶜ with hΓ
  have hΓf : ∀ x ∈ Γ, ft 1 x = f x := by
    rintro x (⟨hxN, hxK⟩ | hxC)
    · rw [(hN'fix x hxN).2.2, hff₁ x hxK]
    · exact (hCfix 1 x hxC).2.2
  set Bd := C \ (N' \ K₁) with hBd
  have hBdc : IsCompact Bd := hC.diff (hN'.sdiff hK₁.isClosed)
  have hKd : Disjoint (ι '' closedBall 0 R) (Bd ∩ f ⁻¹' Set.Iic 0) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨⟨-, hxB⟩, hx0⟩
    have hx0' : f (ι x) ≤ 0 := hx0
    have hxK : ι x ∉ K₁ := fun h ↦ by linarith [hK₁f (ι x) h]
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hRr)
    have hfx : f (ι x) = f p * (1 - ‖x‖ ^ 2) := by rw [← hff₁ _ hxK, hιf x hxr]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    refine hxB ⟨hΔN' ⟨hιs ⟨x, hxr, rfl⟩, ?_, by rw [hff₁ _ hxK]; exact hx0'⟩, hxK⟩
    rw [hff₁ _ hxK, hfx]
    have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    linarith [mul_le_mul_of_nonneg_left this hp.le]
  /- Step 4: the open sets `W₂` around the disc of radius `R` and `W₁` around `{f ≤ 0}`, which
  meet only where `ft 1 = f`. -/
  have hKdc : IsCompact (ι '' closedBall 0 R) :=
    (isCompact_closedBall _ _).image hι.isEmbedding.continuous
  have hBd0 : IsClosed (Bd ∩ f ⁻¹' Set.Iic 0) :=
    (hBdc.inter_right (isClosed_Iic.preimage hfc)).isClosed
  have hKdf : ι '' closedBall 0 R ⊆ f ⁻¹' Set.Ioo a₁ (f p + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : ι x ∈ K₁
    · have := hK₁im _ hxK
      exact ⟨by linarith [this.1], this.2⟩
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hRr)
    have hfx : f (ι x) = f p * (1 - ‖x‖ ^ 2) := by rw [← hff₁ _ hxK, hιf x hxr]
    have h1 : ‖x‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hx) 2
    have h2 : 0 ≤ ‖x‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩ <;> simp only [hfx]
    · linarith [mul_le_mul_of_nonneg_left h1 hp.le]
    · linarith [mul_nonneg hp.le h2]
  obtain ⟨W₂, hW₂o, hKdW₂, hclW₂, hclW₂c⟩ := exists_open_between_and_isCompact_closure hKdc
    ((U'.isOpen.inter (isOpen_Ioo.preimage hfc)).inter hBd0.isOpen_compl)
    fun x hx ↦ ⟨⟨hRU' hx, hKdf hx⟩, Set.disjoint_left.1 hKd hx⟩
  have hclBd : IsClosed (closure W₂ ∩ Bd) := isClosed_closure.inter hBdc.isClosed
  obtain ⟨δ, ⟨hδ0, hδp⟩, hδD, hδc⟩ := exists_mem_Ioo_preimage_Iic_subset hfc
    (half_pos hp) (hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _)
    ((O.isOpen.inter hG').inter hclBd.isOpen_compl) fun x hx ↦
      ⟨⟨hO hx, hfG' hx⟩, fun h ↦ (hclW₂ h.1).2 ⟨h.2, hx⟩⟩
  set W₁ : TopologicalSpace.Opens M :=
    ⟨f ⁻¹' Set.Iio δ ∩ O ∩ G', ((isOpen_Iio.preimage hfc).inter O.isOpen).inter hG'⟩ with hW₁def
  set W₂' : TopologicalSpace.Opens M := ⟨W₂, hW₂o⟩ with hW₂def
  have hW₁₂ : ∀ x ∈ W₁, x ∈ W₂' → x ∈ Γ := by
    rintro x ⟨⟨hxδ, -⟩, -⟩ hx₂
    by_contra hxΓ
    have hxB : x ∈ Bd := ⟨by_contra fun h ↦ hxΓ (Or.inr h), fun h ↦ hxΓ (Or.inl h)⟩
    exact (hδD (show f x ≤ δ from (hxδ : f x < δ).le)).2 ⟨subset_closure hx₂, hxB⟩
  /- Step 5: `J'` is integrable on `O₇ = W₁ ⊔ W₂`. -/
  have hJW₁ : (J'.restrictOpen W₁).IsIntegrable :=
    (hS.isIntegrable.restrictOpen_of_le fun x (hx : x ∈ f ⁻¹' Set.Iio δ ∩ O ∩ G') ↦ hx.1.2).restrictOpen_of_eqOn
      fun y (hy : y ∈ f ⁻¹' Set.Iio δ ∩ O ∩ G') v ↦ DFunLike.congr_fun (hJG' y hy.2).symm v
  have hJW₂ : (J'.restrictOpen W₂').IsIntegrable :=
    hSU'.isIntegrable.restrictOpen_of_le fun x (hx : x ∈ W₂) ↦ (hclW₂ (subset_closure hx)).1.1
  set O₇ := W₁ ⊔ W₂' with hO₇
  have hJ : (J'.restrictOpen O₇).IsIntegrable := J'.isIntegrable_restrictOpen_sup hJW₁ hJW₂
  /- Step 6: the data of row 19h7. -/
  classical
  have hW₁O₇ : (W₁ : Set M) ⊆ O₇ := fun x hx ↦ Or.inl hx
  have hW₂O₇ : (W₂ : Set M) ⊆ O₇ := fun x hx ↦ Or.inr hx
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := hW.isGeneralizedMorse.contMDiff
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O₇ := hfs.contMDiffOn
  have hδ₀ : 0 < δ / 2 := half_pos hδ0
  have hδW₁ : f ⁻¹' Set.Iio δ ⊆ W₁ := fun x hx ↦
    ⟨⟨hx, (hδD (show f x ≤ δ from (hx : f x < δ).le)).1.1⟩,
      (hδD (show f x ≤ δ from (hx : f x < δ).le)).1.2⟩
  have hφO : f ⁻¹' Set.Iic (δ / 2) ⊆ O₇ := fun x (hx : f x ≤ δ / 2) ↦
    hW₁O₇ (hδW₁ (show f x < δ by linarith))
  have hφK : IsCompact (f ⁻¹' Set.Iic (δ / 2)) :=
    hW.isProperMap.isCompact_preimage_Iic hW.bddBelow _
  have hφc : ∀ x, f x ∈ Set.Icc 0 (δ / 2) → x ∉ criticalPoints 𝓘(ℝ, E) f := by
    intro x hx hxc
    obtain rfl : x = p := hc ⟨hxc, by linarith [hx.1], by linarith [hx.2]⟩
    linarith [hx.2]
  set ι' := ι ∘ σ' with hι'
  have hι'e : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι' :=
    hι.comp_of_boundaryless hσ' (by simp)
  have hι'W₂ : ∀ x, ι' x ∈ W₂ := fun x ↦ hKdW₂ ⟨σ' x,
    ball_subset_closedBall (hσ'r ▸ Set.mem_range_self x), rfl⟩
  have hι'O : ∀ x, ι' x ∈ O₇ := fun x ↦ hW₂O₇ (hι'W₂ x)
  set φ' : M → ℝ := (W₂ : Set M).piecewise (ft 1) f with hφ'
  obtain ⟨m₀, hm₀⟩ := hW.bddBelow
  set a₀ := min (m₀ - 1) (-3 * ε - 1) with ha₀
  have ha₀f : ∀ x, a₀ < f x := fun x ↦
    (min_le_left _ _).trans_lt (by linarith [hm₀ ⟨x, rfl⟩])
  have ha₀2 : -2 * ε ∈ Set.Ioo a₀ 0 :=
    ⟨(min_le_right _ _).trans_lt (by linarith), by linarith⟩
  have hDmf : Dm ⊆ f ⁻¹' Set.Icc a₀ 0 := by
    rintro x ⟨-, hx₁, hx₂⟩
    have hxK : x ∉ K₁ := fun h ↦ by linarith [hK₁f₁ x h]
    exact ⟨(ha₀f x).le, by rw [← hff₁ x hxK]; exact hx₂⟩
  have hσ'0 : σ' 0 = 0 := hσ'id (mem_ball_self (by linarith))
  have hι'0 : ι' 0 = p := by rw [hι', Function.comp_apply, hσ'0, hι0]
  have hι'1 : ι' '' closedBall 0 1 = ι '' closedBall 0 1 := by
    refine Set.image_congr fun x hx ↦ ?_
    rw [hι', Function.comp_apply, hσ'id (closedBall_subset_ball hr₃1 hx), id]
  obtain ⟨C₁, hC₁J, hC₁, hT₁, hN₁, hTN₁⟩ := hHess
  have hφ'W₂ : Set.EqOn φ' (ft 1) W₂ := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hφ'W₁ : Set.EqOn φ' f W₁ := by
    intro x hx
    by_cases hx₂ : x ∈ W₂
    · rw [hφ'W₂ hx₂, hΓf x (hW₁₂ x hx hx₂)]
    · exact Set.piecewise_eq_of_notMem _ _ _ hx₂
  have hfEs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ft 1) := hE.isGeneralizedMorse.contMDiff
  have hφ'O : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ' O₇ :=
    (contMDiffOn_union_iff_of_isOpen W₁.isOpen hW₂o).2
      ⟨hfs.contMDiffOn.congr hφ'W₁, hfEs.contMDiffOn.congr hφ'W₂⟩
  have hφ'φ : Set.EqOn φ' f (f ⁻¹' Set.Iic 0) := fun x (hx : f x ≤ 0) ↦
    hφ'W₁ (hδW₁ (show f x < δ by linarith))
  have hpφ' : φ' p = f p := by
    rw [hφ'W₂ (hι'0 ▸ hι'W₂ 0), (hN'fix p hpN').2.2, hp₁]
  have hφ'0 : 0 < φ' (ι' 0) := by rw [hι'0, hpφ']; exact hp
  have hφ'p : φ' =ᶠ[𝓝 p] f₁ := by
    filter_upwards [hW₂o.mem_nhds (hι'0 ▸ hι'W₂ 0), hN'.mem_nhds hpN'] with x hx₂ hxN
    rw [hφ'W₂ hx₂, (hN'fix x hxN).2.2]
  have hcrit : ι' 0 ∈ criticalPoints 𝓘(ℝ, E) φ' := by
    rw [hι'0, hφ'p.mem_criticalPoints_iff]
    exact hnd₁.mem_criticalPoints
  -- The disc of radius `R` lies in `W₂`, where `φ' = ft 1`.
  have hιW₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ι x ∈ W₂ := fun x hx ↦
    hKdW₂ ⟨x, hx, rfl⟩
  have hφ'ι : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r₃,
      φ' (ι' x) = φ' (ι' 0) * (1 - ‖x‖ ^ 2) := by
    intro x hx
    have hxι : ι' x = ι x := by rw [hι', Function.comp_apply, hσ'id hx, id]
    have hxR : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R :=
      ball_subset_closedBall (ball_subset_ball hr₃R.le hx)
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r :=
      ball_subset_ball (hr₃R.trans hRr).le hx
    rw [hxι, hι'0, hpφ', hφ'W₂ (hιW₂ x hxR), ← hιf x hxr]
    -- `ft 1 = f₁` on the closed unit disc and on `N' ⊇ Δ⁻`.
    rcases le_or_gt ‖x‖ 1 with h1 | h1
    · exact (hιE _ ⟨x, mem_closedBall_zero_iff.2 h1, rfl⟩).2
    refine (hN'fix _ (hΔN' ⟨hιs ⟨x, hxr, rfl⟩, ?_, ?_⟩)).2.2 <;>
      simp only [hιf x hxr]
    · have : ‖x‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hxR) 2
      linarith [mul_le_mul_of_nonneg_left this hp.le]
    · have : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ h1.le
      linarith [mul_le_mul_of_nonneg_left this hp.le]
  have hιU₀ : ι' '' closedBall 0 1 ⊆ W₂ ∩ f ⁻¹' Set.Ioi (-ε) := by
    rw [hι'1]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hιW₂ x (closedBall_subset_closedBall hR1.le hx), ?_⟩
    by_cases hxK : ι x ∈ K₁
    · exact (hK₁im _ hxK).1
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt (hR1.trans hRr))
    have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
    change -ε < f (ι x)
    rw [← hff₁ _ hxK, hιf x hxr]
    linarith [mul_nonneg hp.le (sub_nonneg.2 this)]
  -- Row 19k3: the points of `Δ⁻` above the level of the sphere of radius `r₃` lie on the disc.
  have hKι : ∀ y ∈ Dm, φ' (ι' 0) * (1 - r₃ ^ 2) < f y → y ∈ ι' '' ball 0 r₃ := by
    rintro y ⟨hyS, hy₁, hy₂⟩ hy
    have hyK : y ∉ K₁ := fun h ↦ by linarith [hK₁f₁ y h]
    have hsub := hW₁.stableSet_inter_preimage_Ioi_subset_image_ball hnd₁
      (by rw [finrank_euclideanSpace_fin, hidx₁]) (hι.contMDiff.contMDiffOn.of_le (by simp))
      (fun x _ ↦ hι.isImmersion.mfderiv_injective (by simp) x) hιs
      (fun x hx ↦ by rw [hιf x hx, hp₁]; ring) (by rw [hp₁]; exact hp) hιc
      ⟨hr₃1, (hr₃R.trans hRr).le⟩
    obtain ⟨x, hx, rfl⟩ := hsub ⟨hyS, by
      rw [Set.mem_preimage, hff₁ y hyK, hp₁]
      rw [hι'0, hpφ'] at hy
      simp only [Set.mem_Ioi]
      linarith⟩
    exact ⟨x, hx, by rw [hι', Function.comp_apply, hσ'id hx, id]⟩
  have hφ'c : ∀ x ∈ O₇, x ∈ criticalPoints 𝓘(ℝ, E) φ' → x = ι' 0 ∨ f x < 0 := by
    rintro x (hx₁ | hx₂) hxc
    · -- On `W₁`, `φ' = f`, whose critical points below `δ` lie below `0`.
      have hev : φ' =ᶠ[𝓝 x] f := Filter.eventually_of_mem (W₁.isOpen.mem_nhds hx₁) hφ'W₁
      have hxf : x ∈ criticalPoints 𝓘(ℝ, E) f := hev.mem_criticalPoints_iff.1 hxc
      refine Or.inr (lt_of_not_ge fun h0 ↦ ?_)
      have hxδ : f x < δ := hx₁.1.1
      obtain rfl : x = p := hc ⟨hxf, by linarith, by linarith⟩
      linarith
    · -- On `W₂`, `φ' = ft 1`, whose critical points are those of `f`, so `p` there.
      have hev : φ' =ᶠ[𝓝 x] ft 1 := Filter.eventually_of_mem (hW₂o.mem_nhds hx₂) hφ'W₂
      have hxE : x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) := hev.mem_criticalPoints_iff.1 hxc
      have hxf := (hclW₂ (subset_closure hx₂)).1.2
      exact Or.inl ((hc ⟨hCcrit 1 hxE, hxf.1.le, hxf.2.le⟩ : x = p).trans hι'0.symm)
  -- The Hessian data of 19k at `p`, read for `ι'`, whose derivative at `0` is that of `ι`.
  have hι'ι : ι' =ᶠ[𝓝 0] ι :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by linarith : (0 : ℝ) < r₃)))
      fun x hx ↦ by rw [hι', Function.comp_apply, hσ'id hx, id]
  obtain ⟨hCJ', hC', hT', hNpos', hTN'⟩ :=
    hessianData_of_eventuallyEq hι'ι hι'0 hφ'p hC₁J hC₁ hT₁ hN₁ hTN₁
  -- The strict plurisubharmonicity of `f` and `φ'` read through the complex manifold of `J'` on
  -- `O₇`: on `W₁` from `hS`, as `J' = J₀` there, and on `W₂` from `hSU'`.
  have hSW₁ : IsSteinStructureOn J' σ X f W₁ :=
    (hS.mono fun x (hx : x ∈ f ⁻¹' Set.Iio δ ∩ O ∩ G') ↦ hx.1.2).congr
      (fun x (hx : x ∈ f ⁻¹' Set.Iio δ ∩ O ∩ G') ↦ hJG' x hx.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl
  have hSW₂ : IsSteinStructureOn J' (ωt 1) (Xt 1) φ' W₂' :=
    (hSU'.mono fun x (hx : x ∈ W₂) ↦ (hclW₂ (subset_closure hx)).1.1).congr (fun _ _ ↦ rfl)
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
    have hx : σ' x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) R := hσ'r ▸ Set.mem_range_self x
    exact hιs ⟨σ' x, ball_subset_ball hRr.le hx, rfl⟩
  have hndE : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (ft 1) p :=
    hnd₁.congr_of_eventuallyEq (Filter.eventually_of_mem (hN'.mem_nhds hpN') fun x hx ↦
      (hN'fix x hx).2.2.symm)
  have hιR : ∀ x, IsTotallyReal (J'.toEndomorphism (ι' x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι' x).toLinearMap) :=
    fun x ↦ hE.isTotallyReal_range_mfderiv_of_range_subset_stableSet hndE
      (hι'e.contMDiff.mdifferentiableAt (by simp)) hι'S
      (hSU'.eval₂_pos hE.isSymplectic.isNondegenerate (hclW₂ (subset_closure (hι'W₂ x))).1.1)
  have hval := pos_and_eq_zero_of_eqOn_closedBall (ι' := ι') (fun x hx ↦ by
      rw [hι', Function.comp_apply, hσ'id (mem_ball_zero_iff.2 (hx.trans_lt hr₃1)), id])
    hK₁f hK₁f₁ hff₁ hp fun x hx ↦ by
      rw [hιf x (mem_ball_zero_iff.2 (hx.trans_lt (hR1.trans hRr)))]
  -- Along the sphere, `J'` maps the tangent space of the disc into the kernel of `df`: there
  -- `f = ft 1` nearby, and the disc lies in the stable set of `p` for the end structure.
  have hker : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∀ v, mvfderiv 𝓘(ℝ, E) f (ι' x)
      (J'.toEndomorphism (ι' x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι' x v)) = 0 :=
    fun x hx v ↦ by
      have hxK : ι' x ∉ K₁ := fun h ↦ (hK₁f _ h).ne' (hval.2 x hx)
      have hxN : ι' x ∈ N' := by
        rw [hι', Function.comp_apply, hσ'id (mem_ball_zero_iff.2 (hx.le.trans_lt hr₃1)), id]
        exact hsN' ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩
      have hev : ft 1 =ᶠ[𝓝 (ι' x)] f :=
        Filter.eventually_of_mem ((hN'.inter hK₁.isClosed.isOpen_compl).mem_nhds ⟨hxN, hxK⟩)
          fun y hy ↦ hΓf y (Or.inl hy)
      rw [← hev.mvfderiv_eq]
      exact hE.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet hSU' hndE
        (hι'e.contMDiff.mdifferentiableAt (by simp)) hι'S (hclW₂ (subset_closure (hι'W₂ x))).1.1 v
  have hatt : IsJOrthogonallyAttached E (f ∘ IntegrableModel.val hJ)
      (IntegrableModel.lift hJ ι' hι'O) :=
    isJOrthogonallyAttached_lift hJ hι'O (fun x _ ↦ hfs.mdifferentiableAt (by simp)) hval.1 hval.2
      sorry hker
  /- Step 7: row 19h7. The hypotheses still to be proved are left as `sorry`. -/
  have H := exists_surround_eqOn_steinGerm_of_isIntegrable (J := J') (O := O₇) hJ hφ hδ₀ hφO
    hφs hφK hφc hι'e hι'O hιR (h := hatt) (φ' := φ') (r := r₃) hr₃1
    hφ'O hφ's hφ'φ hφ'c hφ'ι
    hφ'0 hcrit hCJ' hC' hT'
    hNpos' hTN' (C := C₁) ha₀2 hΔc hDmf hKι
    (U₀ := W₂ ∩ f ⁻¹' Set.Ioi (-ε))
    (hU₀ := hW₂o.inter (isOpen_Ioi.preimage hfc)) hιU₀
  obtain ⟨U, hUo, hUc, hιU, hUU₀, κ, hκ, hκ', hκ'', hκid, hκ0, ψ', hψ', hψ'φ, c₀, hc₀, V', hV'o,
    hV'O, hV'ψ, hV'1, hKV', hκU, ha₂ψ, hψs, hψK, hψc₀, hψι, hψcrit⟩ := H
  /- Step 8: the open set `W` where `ψ'` is strictly plurisubharmonic, its Stein structure,
  and the open set `O₈` where that structure is the end structure. -/
  set P := {q | IsManifoldStrictlyPlurisubharmonicAt E (IntegrableModel.compVal hJ hψ') q}
    with hP
  have hPo : IsOpen P := isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt
    ((IntegrableModel.compVal hJ hψ').contMDiff.of_le (by simp))
  set W : TopologicalSpace.Opens M :=
    ⟨IntegrableModel.val hJ '' P, (IntegrableModel.isOpenEmbedding_val hJ).isOpenMap _ hPo⟩
    with hWdef
  have hWO₇ : W ≤ O₇ := by
    rintro _ ⟨q, -, rfl⟩
    exact IntegrableModel.val_mem hJ q
  obtain ⟨-, σS, XS, hSt, -⟩ := exists_isSteinStructureOn_restrictOpen_of_le hJ hψ' hWO₇
    fun q ⟨q', hq', hqq'⟩ ↦ IntegrableModel.val_injective hJ hqq' ▸ hq'
  set O₈ : Set M := ((W : Set M) ∩ f ⁻¹' Set.Iio (-2 * ε)) ∪
    ((W : Set M) ∩ V' ∩ W₁ ∩ (N' \ K₁)) ∪ ((W : Set M) ∩ V' ∩ W₂) with hO₈
  have hO₈o : IsOpen O₈ :=
    ((W.isOpen.inter (isOpen_Iio.preimage hfc)).union
      (((W.isOpen.inter hV'o).inter W₁.isOpen).inter (hN'.sdiff hK₁.isClosed))).union
      ((W.isOpen.inter hV'o).inter hW₂o)
  have hO₈W : O₈ ⊆ W := by
    rintro x ((hx | hx) | hx)
    · exact hx.1
    · exact hx.1.1.1
    · exact hx.1.1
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
  have hc₀p : f p < c₀ := hpφ' ▸ hι'0 ▸ hc₀
  have hO₈sub : f ⁻¹' Set.Iio (-2 * ε) ∪ Dm ∪ ι '' closedBall 0 1 ⊆ O₈ := by
    rintro x ((hx | hx) | hx)
    · have hx' : f x < -2 * ε := hx
      have hxO : x ∈ O₇ := hW₁O₇ (hδW₁ (show f x < δ by linarith))
      exact Or.inl (Or.inl ⟨hSW ⟨hxO, by rw [hψf x (by linarith)]; linarith⟩, hx⟩)
    · have hxK : x ∉ K₁ := fun h ↦ by linarith [hK₁f₁ x h, hx.2.2]
      have hx0 : f x ≤ 0 := by rw [← hff₁ x hxK]; exact hx.2.2
      have hxW₁ : x ∈ W₁ := hδW₁ (show f x < δ by linarith)
      have hxV : x ∈ V' := hKV' hx
      refine Or.inl (Or.inr ⟨⟨⟨hSW ⟨hW₁O₇ hxW₁, ?_⟩, hxV⟩, hxW₁⟩, hΔN' hx, hxK⟩)
      rw [hV'ψ hxV, hφ'W₁ hxW₁]
      linarith
    · have hxV : x ∈ V' := hV'1 (Or.inl (hι'1 ▸ hx))
      obtain ⟨y, hy, rfl⟩ := hx
      have hy₂ : ι y ∈ W₂ := hιW₂ y (closedBall_subset_closedBall hR1.le hy)
      have hyr : y ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r :=
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt (hR1.trans hRr))
      refine Or.inr ⟨⟨hSW ⟨hW₂O₇ hy₂, ?_⟩, hxV⟩, hy₂⟩
      rw [hV'ψ hxV, hφ'W₂ hy₂, (hιE _ ⟨y, hy, rfl⟩).2, hιf y hyr]
      have : 0 ≤ ‖y‖ ^ 2 := by positivity
      linarith [mul_nonneg hp.le this]
  -- Over `O₈`, the new structure is the end structure: on each of its three pieces, compare
  -- with `hS`, `hSW₁` and `hSU'`.
  have hagree : ∀ x : W, (x : M) ∈ O₈ →
      σS.val x = (ωt 1).val x ∧ XS x = Xt 1 x ∧ ψ' x = ft 1 x := by
    rintro x ((⟨-, hx⟩ | ⟨⟨⟨-, hx⟩, hx₁⟩, hx₂⟩) | ⟨⟨-, hx⟩, hx₁⟩)
    · set U₁ : TopologicalSpace.Opens M :=
        ⟨f ⁻¹' Set.Iio (-2 * ε), isOpen_Iio.preimage hfc⟩
      have hU₁ : ∀ y ∈ U₁, y ∉ C ∧ f y ≤ 0 := fun y (hy : f y < -2 * ε) ↦
        ⟨fun h ↦ by linarith [hCf y h], by linarith⟩
      have hψ : Set.EqOn ψ' (ft 1) U₁ := fun y (hy : f y < -2 * ε) ↦ by
        rw [hψf y (by linarith), (hCfix 1 y (hU₁ y hy).1).2.2]
      have h := hSt.eq_of_restrictOpen hS (U := U₁) (fun y hy ↦ hO (hU₁ y hy).2)
        (fun y hy ↦ hJG' y (hfG' (hU₁ y hy).2)) (fun y hy ↦ (hCfix 1 y (hU₁ y hy).1).1)
        (fun y hy ↦ (hCfix 1 y (hU₁ y hy).1).2.1) (fun y hy ↦ (hCfix 1 y (hU₁ y hy).1).2.2)
        hψ x hx
      exact ⟨h.1, h.2, hψ hx⟩
    · set U₂ : TopologicalSpace.Opens M :=
        ⟨V' ∩ W₁ ∩ (N' \ K₁), (hV'o.inter W₁.isOpen).inter (hN'.sdiff hK₁.isClosed)⟩
      have hψ : Set.EqOn ψ' (ft 1) U₂ := fun y hy ↦ by
        rw [hV'ψ hy.1.1, hφ'W₁ hy.1.2, hΓf y (Or.inl hy.2)]
      have h := hSt.eq_of_restrictOpen hSW₁ (U := U₂) (fun y hy ↦ hy.1.2) (fun _ _ ↦ rfl)
        (fun y hy ↦ (hN'fix y hy.2.1).1.trans (hK₁fix y hy.2.2).1)
        (fun y hy ↦ (hN'fix y hy.2.1).2.1.trans (hK₁fix y hy.2.2).2.1)
        (fun y hy ↦ hΓf y (Or.inl hy.2)) hψ x ⟨⟨hx, hx₁⟩, hx₂⟩
      exact ⟨h.1, h.2, hψ ⟨⟨hx, hx₁⟩, hx₂⟩⟩
    · set U₃ : TopologicalSpace.Opens M := ⟨V' ∩ W₂, hV'o.inter hW₂o⟩
      have hψ : Set.EqOn ψ' (ft 1) U₃ := fun y hy ↦ by rw [hV'ψ hy.1, hφ'W₂ hy.2]
      have h := hSt.eq_of_restrictOpen hSU' (U := U₃)
        (fun y hy ↦ (hclW₂ (subset_closure hy.2)).1.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ x ⟨hx, hx₁⟩
      exact ⟨h.1, h.2, hψ ⟨hx, hx₁⟩⟩
  have hcritq := hE.mem_criticalPoints_and_stableSet_subset (W := W) (c₀ := c₀)
    (fun x hx hxc hxl ↦ (hψcrit x (hWO₇ hx) hxc hxl).imp (fun h ↦ h.trans hι'0)
      fun h ↦ ⟨h.2.1, h.2.2.1⟩) hndE.mem_criticalPoints hS₁E hC.isClosed
    (fun y hy ↦ (hCim 1 ⟨y, hy, rfl⟩).1) (fun y hy ↦ (hCfix 1 y hy).2.2) hCf hc hp ha ha₂ hε
    (fun y hy ↦ hO₈sub (Or.inl (Or.inl hy))) (fun y hy ↦ hO₈sub (Or.inl (Or.inr hy)))
    (fun y hy ↦ hO₈sub (Or.inr (hιc ▸ hy))) fun y hy ↦ hff₁ y fun h ↦ by linarith [hK₁f₁ y h]
  refine ⟨ψ', c₀, hc₀p, W, σS, XS, hSt, hWK, O₈, hO₈o, hO₈W, hO₈sub, hagree,
    hlev, hcritq⟩

end SymplecticGeometry

end
