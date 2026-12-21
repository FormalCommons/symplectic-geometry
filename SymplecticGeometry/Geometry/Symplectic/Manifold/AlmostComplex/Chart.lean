/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward

/-!
# The chart pushforward of a smooth almost complex structure

Tau Ceti's `SmoothAlmostComplexStructure.chartPushforward` pushes a smooth almost complex
structure `J` on `M` forward along a chart `ψ : M → G` into a normed space: at `p` it is
`dψ ∘ J ∘ dψ⁻¹`, taken at `ψ⁻¹ p`. This file gives its evaluation lemma, the counterpart of Tau
Ceti's `ContMDiffAlmostComplexStructure.chartPushforward_apply`. For a smooth chart
`ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞` it identifies the chart pushforward with Tau Ceti's
`PartialDiffeomorph.pushforwardEndomorphism`, whose lemmas then apply to it, and adds the facts
that the pushforward squares to `-1` on the target of `ψ`, that the derivative of the
inverse of `ψ` intertwines the pushforward with `J` and the derivative of `ψ` intertwines `J` with
the pushforward, that the derivative of the transition
between two smooth charts intertwines the pushforwards along them, and that the pushforward is
smooth on the target of `ψ` when `M` has no boundary. Tau Ceti's
`PartialDiffeomorph.pushforwardAt`, the pushforward at a point of the target as an almost complex
structure on `G`, then depends continuously on the point in the operator norm; and if `ψ` pulls a
symplectic form `σ₀` on `G` back to a two-form compatible with `J`, then `σ₀` is compatible with
it. Along finitely many partial diffeomorphisms with disjoint images, pushforwards of compatible
structures extend to one compatible structure that keeps a given background structure off the
images; the proof follows Tau Ceti's `PartialDiffeomorph.exists_compatible_mfderiv_apply_eq`,
for several maps at once and with a background structure. Applied to the inverses of charts
that pull constant symplectic forms back to `σ`, it gives a compatible structure whose
pushforward along each chart is a prescribed constant compatible structure. Finally, a chart
into `StdSpace ι` that pushes `J` forward to the standard structure `J₀` at the image of a point,
read in `ι → ℂ` through `complexToRealEuclidean` and followed by a continuous complex-linear map
into a complex normed space, is pseudoholomorphic at that point for multiplication by `i` on the
target; and the inverse of such a chart, precomposed with a real dilation, is pseudoholomorphic
from the constant structure `J₀` to `J`. The file also reads `J` in Tau Ceti's chart expression
`SmoothAlmostComplexStructure.inChart` at the image of any point of the chart source.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_apply`: the value of the pushforward.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_toOpenPartialHomeomorph`: along a smooth
  chart, the pushforward is `PartialDiffeomorph.pushforwardEndomorphism`.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_apply_chartPushforward_apply`: along a
  smooth chart, the pushforward squares to `-1` on its target, evaluated at a vector; the
  smooth-chart counterpart of Tau Ceti's
  `ContMDiffAlmostComplexStructure.chartPushforward_apply_chartPushforward_apply`, proved from
  Tau Ceti's `PartialDiffeomorph.pushforwardEndomorphism_apply_pushforwardEndomorphism`.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_mul_self`: the same as an equation of
  continuous linear maps; Tau Ceti's
  `ContMDiffAlmostComplexStructure.chartPushforward_mul_self_of_contMDiffOn` applied to the
  smoothness of the chart and of its inverse.
* `TauCeti.SmoothAlmostComplexStructure.mfderiv_symm_apply_chartPushforward_apply`: the
  derivative of the inverse of a smooth chart intertwines the pushforward with `J`.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_apply_mfderiv` and
  `TauCeti.SmoothAlmostComplexStructure.chartPushforward_apply_mvfderiv`: the derivative of a
  smooth chart intertwines `J` with the pushforward; Tau Ceti's
  `PartialDiffeomorph.pushforwardEndomorphism_mfderiv_apply` for the chart pushforward.
* `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_comp_of_fderiv`: a smooth chart
  followed by a map into a complex normed space whose derivative carries the pushforward of `J`
  to multiplication by `i` is pseudoholomorphic.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_symm_trans_comp_fderiv`: the derivative
  of the transition between two smooth charts intertwines the pushforwards along them.
* `TauCeti.SmoothAlmostComplexStructure.forall_chartPushforward_apply_eq_iff`: a chart pushes `J`
  forward to a fixed map exactly when its derivative intertwines `J` with that map.
* `TauCeti.SmoothAlmostComplexStructure.chartPushforward_eq_of_almostComplexStructureAt_eq`: if
  `J` is the pushforward of `J₁` along the inverse of a chart at `ψ⁻¹ p`, then the chart pushes
  `J` forward to `J₁` at `p`.
* `PartialDiffeomorph.exists_compatible_eq_pushforwardAt`: a compatible structure that is the
  pushforward along each of finitely many partial diffeomorphisms with disjoint images on
  compact sets, and a given background structure off the images.
* `PartialDiffeomorph.exists_compatible_chartPushforward_apply_eq`: its form for finitely many
  charts that pull constant symplectic forms back to `σ`: a compatible structure whose
  pushforward along each chart is a given constant compatible structure on a compact set.
* `TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartPushforward_toOpenPartialHomeomorph` and
  `TauCeti.SmoothAlmostComplexStructure.contDiffAt_chartPushforward`: on a boundaryless manifold,
  the pushforward along a smooth chart is smooth on its target, and at each point of it; Tau
  Ceti's `TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartPushforward` applied to the
  smoothness of the chart and of its inverse.
* `TauCeti.SmoothAlmostComplexStructure.inChart_extChartAt`: at the chart image of `y`, the
  chart expression of `J` is `J y` read in the tangent coordinates of the chart.
* `PartialDiffeomorph.continuous_toContinuousLinearMap_pushforwardAt`: the continuity of
  `PartialDiffeomorph.pushforwardAt` in the operator norm.
* `TauCeti.SmoothTwoForm.Compatible.compatible_pushforwardAt`: a chart that pulls a symplectic
  form `σ₀` back to a form compatible with `J` makes `σ₀` compatible with the pushforward of `J`
  at every point of its target. It is a corollary of Tau Ceti's
  `PartialDiffeomorph.compatible_pushforwardAt`, applied to the constant form `σ₀.constSmooth`.
* `SymplecticGeometry.isPseudoholomorphicAt_comp_complexToRealEuclidean_symm_comp`: a chart into
  `StdSpace ι` pushing `J` forward to `J₀` at `ψ y`, read in `ι → ℂ` and followed by a continuous
  complex-linear map `L` into a complex normed space, is pseudoholomorphic at `y`; the case
  `f = L ∘ (complexToRealEuclidean ι).symm` of
  `TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphicAt_comp_of_fderiv`.
* `PartialDiffeomorph.isPseudoholomorphicAt_symm_comp_smul`: if a chart into `StdSpace ι` pushes
  `J` forward to `J₀` at `c • z`, then `z ↦ χ⁻¹ (c • z)` is pseudoholomorphic at `z` from the
  constant structure `J₀` to `J`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 4.1, 4.2 and 7.4.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] (J : SmoothAlmostComplexStructure I M)

/-- The value of the pushforward of `J` along `ψ` at `p` on `w` is `dψ (J (dψ⁻¹ w))`, with the
derivatives of `ψ` at `ψ⁻¹ p` and of `ψ⁻¹` at `p`. -/
theorem chartPushforward_apply (ψ : OpenPartialHomeomorph M G) (p w : G) :
    J.chartPushforward ψ p w =
      mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p) (J (ψ.symm p) (mfderiv 𝓘(ℝ, G) I ψ.symm p w)) := by
  -- Tau Ceti does not expose `chartPushforward`; its finite-regularity version has this lemma.
  rw [← toContMDiff_chartPushforward J ⊤, ContMDiffAlmostComplexStructure.chartPushforward_apply,
    toContMDiff_apply]

/-- Along a smooth chart `ψ` into a normed space, the pushforward of `J` is Tau Ceti's pushforward
endomorphism field `ψ.pushforwardEndomorphism J` of `J` along the partial diffeomorphism `ψ`. -/
theorem chartPushforward_toOpenPartialHomeomorph (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) :
    J.chartPushforward ψ.toOpenPartialHomeomorph = ψ.pushforwardEndomorphism J := by
  funext p
  ext w
  rw [chartPushforward_apply, ψ.coe_toOpenPartialHomeomorph_symm, ψ.toFun'_toOpenPartialHomeomorph]
  exact (ψ.pushforwardEndomorphism_apply J p w).symm

/-- On the target of a smooth chart `ψ` into a normed space, the pushforward of `J` along `ψ`
squares to `-1`: `(ψ_* J)_p ((ψ_* J)_p w) = -w`. -/
theorem chartPushforward_apply_chartPushforward_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    {p : G} (hp : p ∈ ψ.target) (w : G) :
    J.chartPushforward ψ.toOpenPartialHomeomorph p
        (J.chartPushforward ψ.toOpenPartialHomeomorph p w) = -w := by
  rw [chartPushforward_toOpenPartialHomeomorph]
  exact ψ.pushforwardEndomorphism_apply_pushforwardEndomorphism J hp w

/-- On the target of a smooth chart `ψ` into a normed space, the pushforward of `J` along `ψ`
squares to `-1` as a continuous linear map: `(ψ_* J)_p * (ψ_* J)_p = -1`. -/
theorem chartPushforward_mul_self (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) {p : G}
    (hp : p ∈ ψ.target) :
    J.chartPushforward ψ.toOpenPartialHomeomorph p *
        J.chartPushforward ψ.toOpenPartialHomeomorph p = -1 := by
  rw [← toContMDiff_chartPushforward J 1]
  exact (J.toContMDiff 1).chartPushforward_mul_self_of_contMDiffOn _ ψ.contMDiffOn
    ψ.symm.contMDiffOn (by simp) hp

/-- The derivative of the inverse of a smooth chart `ψ` into a normed space intertwines the
pushforward of `J` along `ψ` with `J`: `dψ⁻¹_p ((ψ_* J)_p w) = J (dψ⁻¹_p w)` at every point `p`
of the target of `ψ`. -/
theorem mfderiv_symm_apply_chartPushforward_apply (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    {p : G} (hp : p ∈ ψ.target) (w : G) :
    mfderiv 𝓘(ℝ, G) I ψ.symm p (J.chartPushforward ψ.toOpenPartialHomeomorph p w) =
      J (ψ.symm p) (mfderiv 𝓘(ℝ, G) I ψ.symm p w) := by
  rw [chartPushforward_apply, ψ.coe_toOpenPartialHomeomorph_symm, ψ.toFun'_toOpenPartialHomeomorph]
  exact ψ.mfderiv_symm_apply_mfderiv_apply_of_mem_target (by simp) hp _

/-- The derivative of a smooth chart `ψ` into a normed space intertwines `J` with the pushforward
of `J` along `ψ`: `(ψ_* J)_{ψ y} (dψ_y v) = dψ_y (J v)` at every point `y` of the source of `ψ`. -/
theorem chartPushforward_apply_mfderiv (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) {y : M}
    (hy : y ∈ ψ.source) (v : TangentSpace I y) :
    J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y) (mfderiv I 𝓘(ℝ, G) ψ y v) =
      mfderiv I 𝓘(ℝ, G) ψ y (J y v) := by
  rw [chartPushforward_toOpenPartialHomeomorph]
  exact ψ.pushforwardEndomorphism_mfderiv_apply J hy v

/-- `chartPushforward_apply_mfderiv` for Tau Ceti's vector-valued derivative `mvfderiv`:
`(ψ_* J)_{ψ y} (dψ_y v) = dψ_y (J v)` at every point `y` of the source of `ψ`. -/
theorem chartPushforward_apply_mvfderiv (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) {y : M}
    (hy : y ∈ ψ.source) (v : TangentSpace I y) :
    J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y) (mvfderiv I ψ y v) =
      mvfderiv I ψ y (J y v) := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
  mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact J.chartPushforward_apply_mfderiv ψ hy v

/-- Let `ψ` be a smooth chart from `M` into a real normed space `G`, `y` a point of its source,
and `f : G → F` a map into a complex normed space, differentiable at `ψ y`, whose derivative at
`ψ y` carries the pushforward of `J` along `ψ` at `ψ y` to multiplication by `i`. Then `f ∘ ψ`
is pseudoholomorphic at `y` from `J` to multiplication by `i` on `F`. -/
theorem isPseudoholomorphicAt_comp_of_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) {y : M} (hy : y ∈ ψ.source)
    {f : G → F} (hf : DifferentiableAt ℝ f (ψ y))
    (hJ : ∀ w, fderiv ℝ f (ψ y) (J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y) w) =
      Complex.I • fderiv ℝ f (ψ y) w) :
    IsPseudoholomorphicAt J (ofComplexManifold F F) (f ∘ ψ) y := by
  have hψ : MDifferentiableAt I 𝓘(ℝ, G) ψ y := ψ.mdifferentiableAt (by simp) hy
  refine isPseudoholomorphicAt_iff_mfderiv.2 ⟨hf.mdifferentiableAt.comp y hψ, fun v ↦ ?_⟩
  refine Eq.trans ?_ (ofComplexManifold_apply (E := F) _ _).symm
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
  NormedSpace.fromTangentSpace_symm_apply, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
  NormedSpace.fromTangentSpace_symm_apply,
    mvfderiv_comp_apply_of_differentiableAt hf hψ, mvfderiv_comp_apply_of_differentiableAt hf hψ,
    ← J.chartPushforward_apply_mvfderiv ψ hy]
  exact hJ _

/-- **Transitions intertwine the pushforwards.** For smooth charts `Φ : M → G` and `Ψ : M → G'`
into normed spaces and `w` in the source of the transition `τ = Ψ ∘ Φ⁻¹`, the derivative of `τ`
at `w` carries the pushforward of `J` along `Φ` at `w` to its pushforward along `Ψ` at `τ w`. -/
theorem chartPushforward_symm_trans_comp_fderiv {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (Φ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    (Ψ : PartialDiffeomorph I 𝓘(ℝ, G') M G' ∞) {w : G}
    (hw : w ∈ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph).source) :
    (J.chartPushforward Ψ.toOpenPartialHomeomorph
          ((Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w)).comp
        (fderiv ℝ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w) =
      (fderiv ℝ (Φ.toOpenPartialHomeomorph.symm ≫ₕ Ψ.toOpenPartialHomeomorph) w).comp
        (J.chartPushforward Φ.toOpenPartialHomeomorph w) := by
  have hw' : w ∈ Φ.target ∧ Φ.symm w ∈ Ψ.source := by simpa using hw
  have h := (J.toContMDiff ⊤).chartPushforward_symm_trans_comp_fderiv hw
    (Φ.mdifferentiableAt (by simp) (Φ.map_target hw'.1))
    (by
      rw [PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm]
      exact Ψ.symm.mdifferentiableAt (by simp) (Ψ.map_source hw'.2))
    (Φ.differentiableAt_symm_trans Ψ (by simp) hw)
  rwa [toContMDiff_chartPushforward, toContMDiff_chartPushforward] at h

/-- A smooth chart `ψ` into a normed space carries `J` to a fixed map `J₀` on its target exactly
when its derivative intertwines `J` with `J₀` at every point of its source. -/
theorem forall_chartPushforward_apply_eq_iff (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    (J₀ : G → G) :
    (∀ p ∈ ψ.target, ∀ w : G, J.chartPushforward ψ.toOpenPartialHomeomorph p w = J₀ w) ↔
      ∀ y ∈ ψ.source, ∀ v : TangentSpace I y,
        mfderiv I 𝓘(ℝ, G) ψ y (J y v) = J₀ (mfderiv I 𝓘(ℝ, G) ψ y v) := by
  refine ⟨fun h y hy v ↦ ?_, fun h p hp w ↦ ?_⟩
  · exact (J.chartPushforward_apply_mfderiv ψ hy v).symm.trans (h _ (ψ.map_source hy) _)
  · rw [chartPushforward_apply]
    exact (h _ (ψ.map_target hp) _).trans
      (congrArg J₀ (ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hp w))

/-- If, at the point `ψ⁻¹ p`, `J` is the pushforward of a structure `J₁` on `G` along the
inverse of a smooth chart `ψ` into `G`, then the pushforward of `J` along `ψ` at `p` is
`J₁ p`. -/
theorem chartPushforward_eq_of_almostComplexStructureAt_eq
    (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, G) G)
    {p : G} (hp : p ∈ ψ.target) {hy : ψ.symm p ∈ ψ.symm.target}
    (h : J.almostComplexStructureAt (ψ.symm p) = ψ.symm.pushforwardAt J₁ hy) :
    J.chartPushforward ψ.toOpenPartialHomeomorph p = (J₁.toEndomorphism p : G →L[ℝ] G) := by
  have hps : p ∈ ψ.symm.source := by simpa using hp
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [chartPushforward_apply, ψ.coe_toOpenPartialHomeomorph_symm,
    ψ.toFun'_toOpenPartialHomeomorph, ← almostComplexStructureAt_apply, h,
    PartialDiffeomorph.pushforwardAt_apply]
  refine (congrArg (mfderiv I 𝓘(ℝ, G) ψ (ψ.symm p))
    (ψ.symm.pushforwardEndomorphism_mfderiv_apply J₁ hps w)).trans ?_
  exact ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hp _

/-- On a boundaryless manifold, the pushforward of `J` along a smooth chart `ψ` into a normed
space is smooth on the target of `ψ`. -/
theorem contDiffOn_chartPushforward_toOpenPartialHomeomorph [I.Boundaryless]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) :
    ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target :=
  J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn

/-- On a boundaryless manifold, the pushforward of `J` along a smooth chart `ψ` into a normed
space is smooth at every point of the target of `ψ`. -/
theorem contDiffAt_chartPushforward [I.Boundaryless] (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    {p : G} (hp : p ∈ ψ.target) :
    ContDiffAt ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) p :=
  (J.contDiffOn_chartPushforward_toOpenPartialHomeomorph ψ).contDiffAt
    (ψ.open_target.mem_nhds hp)

/-- At the image of a point `y` of the extended chart at `x`, the structure read in the chart at
`x` is `J y` read in the tangent coordinates at `x`. Tau Ceti has this at the centre
(`inChart_extChartAt_self`) and evaluated at a vector (`inChart_extChartAt_apply`). -/
theorem inChart_extChartAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    J.inChart x (extChartAt I x y) =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x y x y
        (J.toEndomorphism y) := by
  rw [inChart_def, (extChartAt I x).left_inv hy]

end SmoothAlmostComplexStructure

/-! ### Compatibility of the pushforward at a point -/

namespace SmoothTwoForm.Compatible

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Let `ψ` be a smooth chart into a finite-dimensional normed space `G` that pulls a symplectic
form `σ₀` on `G` back to the two-form `σ` on its source. If `σ` is compatible with `J`, then at
every point `p` of the target of `ψ`, `σ₀` is compatible with the pushforward of `J` along `ψ` at
`p`. -/
theorem compatible_pushforwardAt {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hσ : σ.Compatible J) {σ₀ : SymplecticForm G} (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    (hψ : ∀ x ∈ ψ.source, ∀ v w : TangentSpace I x,
      σ.eval₂ x v w = σ₀ (mvfderiv I ψ x v) (mvfderiv I ψ x w))
    {p : G} (hp : p ∈ ψ.target) :
    σ₀.Compatible (ψ.pushforwardAt J hp) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ ψ.source, ψ x = p :=
    ⟨ψ.symm p, ψ.map_target hp, ψ.right_inv hp⟩
  have h := ψ.compatible_pushforwardAt J (SymplecticForm.isNondegenerate_constSmooth σ₀) hx
    (hσ.compatibleAt x) fun v w ↦ by
      rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq,
        SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, hψ x hx]
  rwa [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt] at h

end SmoothTwoForm.Compatible

end TauCeti

/-! ### The pushforward at a point in the operator norm -/

namespace PartialDiffeomorph

open TauCeti

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (ψ : PartialDiffeomorph I 𝓘(ℝ, G) M G ∞) (J : SmoothAlmostComplexStructure I M)

/-- The almost complex structure `ψ.pushforwardAt J hp` on `G` acts as the pushforward of `J` along
the chart `ψ` at `p`. -/
theorem pushforwardAt_apply_eq_chartPushforward_apply {p : G} (hp : p ∈ ψ.target) (w : G) :
    ψ.pushforwardAt J hp w = J.chartPushforward ψ.toOpenPartialHomeomorph p w := by
  rw [SmoothAlmostComplexStructure.chartPushforward_toOpenPartialHomeomorph]
  exact ψ.pushforwardAt_apply J hp w

/-- In finite dimension, the continuous linear map of the almost complex structure
`ψ.pushforwardAt J hp` on `G` is the pushforward of `J` along the chart `ψ` at `p`. -/
theorem toContinuousLinearMap_pushforwardAt [FiniteDimensional ℝ G] {p : G} (hp : p ∈ ψ.target) :
    LinearMap.toContinuousLinearMap (ψ.pushforwardAt J hp).toLinearMap =
      J.chartPushforward ψ.toOpenPartialHomeomorph p := by
  ext w
  exact ψ.pushforwardAt_apply_eq_chartPushforward_apply J hp w

/-- On a boundaryless manifold, the almost complex structures `ψ.pushforwardAt J hp` on a
finite-dimensional normed space `G` depend continuously, in the operator norm, on the point `p`
of the target of the smooth chart `ψ`. -/
theorem continuous_toContinuousLinearMap_pushforwardAt [I.Boundaryless] [FiniteDimensional ℝ G] :
    Continuous fun p : ψ.target ↦
      (LinearMap.toContinuousLinearMap (ψ.pushforwardAt J p.property).toLinearMap :
        G →L[ℝ] G) :=
  (continuousOn_iff_continuous_domRestrict.1
    (J.contDiffOn_chartPushforward_toOpenPartialHomeomorph ψ).continuousOn).congr fun p ↦
      (toContinuousLinearMap_pushforwardAt ψ J p.property).symm

end PartialDiffeomorph

/-! ### Extending pushforwards along finitely many partial diffeomorphisms -/

namespace PartialDiffeomorph

open TauCeti Bundle Set

variable {E H M E' H' M' G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- **Relative extension of pushforwards along finitely many partial diffeomorphisms.** Let `σ`
be a two-form on a Hausdorff σ-compact manifold `M`, compatible with a smooth almost complex
structure `J₀`, and let `φ i : M' → M`, `i ∈ S`, be finitely many partial diffeomorphisms with
open sets `W i` in their sources whose images are pairwise disjoint. Suppose that on `W i` the
map `φ i` pulls `σ` back to forms `τ i x` compatible with a smooth almost complex structure
`J' i` on `M'`. Then for compact sets `K i ⊆ W i` there is a smooth almost complex structure
`J` compatible with `σ` that is the pushforward of `J' i` along `φ i` at every point of
`φ i '' K i`, and that is `J₀` at every point outside the images `φ i '' W i`. -/
theorem exists_compatible_eq_pushforwardAt [T2Space M] [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : σ.Compatible J₀)
    {κ : Type*} (S : Finset κ) (φ : κ → PartialDiffeomorph I' I M' M ∞)
    (J' : κ → SmoothAlmostComplexStructure I' M') {W K : κ → Set M'}
    (hW : ∀ i ∈ S, IsOpen (W i)) (hWs : ∀ i ∈ S, W i ⊆ (φ i).source)
    (hS : (S : Set κ).PairwiseDisjoint fun i ↦ φ i '' W i)
    (τ : κ → ∀ x : M', SymplecticForm (TangentSpace I' x))
    (hτ : ∀ i ∈ S, ∀ x ∈ W i, (τ i x).Compatible ((J' i).almostComplexStructureAt x))
    (hφ : ∀ i ∈ S, ∀ x ∈ W i, ∀ v w,
      σ.eval₂ (φ i x) (mfderiv I' I (φ i) x v) (mfderiv I' I (φ i) x w) = τ i x v w)
    (hK : ∀ i ∈ S, IsCompact (K i)) (hKW : ∀ i ∈ S, K i ⊆ W i) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      (∀ i ∈ S, ∀ y (hy : y ∈ (φ i).target), y ∈ φ i '' K i →
        J.almostComplexStructureAt y = (φ i).pushforwardAt (J' i) hy) ∧
      ∀ y ∉ ⋃ i ∈ S, φ i '' W i, J.almostComplexStructureAt y = J₀.almostComplexStructureAt y := by
  classical
  have hσ := hJ₀.isNondegenerate
  have hUo {i : κ} (hi : i ∈ S) : IsOpen (φ i '' W i) :=
    (φ i).toOpenPartialHomeomorph.isOpen_image_of_subset_source (hW i hi) (hWs i hi)
  have hUt {i : κ} (hi : i ∈ S) : φ i '' W i ⊆ (φ i).target :=
    (image_mono (hWs i hi)).trans (φ i).image_source_subset
  -- The pushforward along the `φ i` whose image contains the point, and `J₀` elsewhere.
  let L : M → AlmostComplexStructure E := fun y ↦
    if h : ∃ i ∈ S, y ∈ φ i '' W i then (φ h.choose).pushforwardAt (J' h.choose)
      (hUt h.choose_spec.1 h.choose_spec.2)
    else J₀.almostComplexStructureAt y
  have hL {i : κ} (hi : i ∈ S) {y : M} (hy : y ∈ φ i '' W i) :
      L y = (φ i).pushforwardAt (J' i) (hUt hi hy) := by
    have h : ∃ i ∈ S, y ∈ φ i '' W i := ⟨i, hi, hy⟩
    obtain rfl : h.choose = i := hS.elim_set h.choose_spec.1 hi y h.choose_spec.2 hy
    exact dite_eq_left h
  have hLc : ∀ y ∈ ⋃ i ∈ S, φ i '' W i, (hσ.symplecticFormAt y).Compatible (L y) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨i, hi, hy⟩ := hy
    rw [hL hi hy]
    obtain ⟨x, hx, rfl⟩ := hy
    exact (φ i).compatible_pushforwardAt (J' i) hσ (hWs i hi hx) (hτ i hi x hx) (hφ i hi x hx)
  have hLs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        (LinearMap.toContinuousLinearMap (L y).toLinearMap)) (⋃ i ∈ S, φ i '' W i) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨i, hi, hy⟩ := hy
    refine (ContMDiffOn.contMDiffAt ?_ ((hUo hi).mem_nhds hy)).contMDiffWithinAt
    refine (((φ i).contMDiffOn_pushforwardEndomorphism (J' i)).mono (hUt hi)).congr
      fun y' hy' ↦ ?_
    rw [hL hi hy', pushforwardAt_toLinearMap]
    -- Converting a continuous linear map to a linear map and back gives the original map.
    congr 1
  have hA : IsClosed (⋃ i ∈ S, φ i '' K i) := isClosed_biUnion_finset fun i hi ↦
    ((hK i hi).image_of_continuousOn
      ((φ i).contMDiffOn.continuousOn.mono ((hKW i hi).trans (hWs i hi)))).isClosed
  obtain ⟨J, hJ, hJA, hJU, -⟩ := hJ₀.exists_compatible_eqOn L hLc
    (isOpen_biUnion fun i hi ↦ hUo hi) hA
    (biUnion_mono subset_rfl fun i hi ↦ image_mono (hKW i hi)) hLs
  refine ⟨J, hJ, fun i hi y hy hyK ↦ ?_, hJU⟩
  rw [hJA y (mem_biUnion hi hyK), hL hi (image_mono (hKW i hi) hyK)]

variable [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Constant compatible structures in finitely many Darboux charts.** Let `σ` be a two-form on
a Hausdorff σ-compact manifold `M`, compatible with a smooth almost complex structure `J₁`, and
let `χ i : M → G`, `i ∈ S`, be finitely many smooth charts into a finite-dimensional normed space
that pull symplectic forms `form₀ i` on `G` back to `σ` on their sources. Let `J₀ i` be a linear
complex structure on `G` compatible with `form₀ i`, and `K i ⊆ W i ⊆ (χ i).target` sets with
`K i` compact and `W i` open, such that the images `(χ i).symm '' W i` are pairwise disjoint. Then
there is a smooth almost complex structure `J` compatible with `σ` whose pushforward along `χ i`
is `J₀ i` at every point of `K i`, and which is `J₁` at every point outside the images
`(χ i).symm '' W i`. -/
theorem exists_compatible_chartPushforward_apply_eq [T2Space M] [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} {J₁ : SmoothAlmostComplexStructure I M} (hJ₁ : σ.Compatible J₁)
    {κ : Type*} (S : Finset κ) (χ : κ → PartialDiffeomorph I 𝓘(ℝ, G) M G ∞)
    (form₀ : κ → SymplecticForm G) (J₀ : κ → AlmostComplexStructure G)
    (hJ₀ : ∀ i ∈ S, (form₀ i).Compatible (J₀ i))
    (hχ : ∀ i ∈ S, ∀ y ∈ (χ i).source, ∀ u v : TangentSpace I y,
      σ.eval₂ y u v = form₀ i (mvfderiv I (χ i) y u) (mvfderiv I (χ i) y v))
    {W K : κ → Set G} (hW : ∀ i ∈ S, IsOpen (W i)) (hWt : ∀ i ∈ S, W i ⊆ (χ i).target)
    (hS : (S : Set κ).PairwiseDisjoint fun i ↦ (χ i).symm '' W i)
    (hK : ∀ i ∈ S, IsCompact (K i)) (hKW : ∀ i ∈ S, K i ⊆ W i) :
    ∃ J : SmoothAlmostComplexStructure I M, σ.Compatible J ∧
      (∀ i ∈ S, ∀ z ∈ K i, ∀ w : G,
        J.chartPushforward (χ i).toOpenPartialHomeomorph z w = J₀ i w) ∧
      ∀ y ∉ ⋃ i ∈ S, (χ i).symm '' W i,
        J.almostComplexStructureAt y = J₁.almostComplexStructureAt y := by
  obtain ⟨J, hJ, hJK, hJU⟩ := exists_compatible_eq_pushforwardAt hJ₁ S (fun i ↦ (χ i).symm)
    (fun i ↦ (J₀ i).constSmooth) hW (fun i hi ↦ by simpa using hWt i hi) hS (fun i _ ↦ form₀ i)
    (fun i hi _ _ ↦ by
      rw [AlmostComplexStructure.constSmooth_almostComplexStructureAt]
      exact hJ₀ i hi)
    (fun i hi p hp v w ↦ by
      have hpt := hWt i hi hp
      exact (hχ i hi _ ((χ i).map_target hpt) _ _).trans (congrArg₂ (form₀ i)
        ((χ i).mvfderiv_apply_mfderiv_symm_apply (by simp) hpt v)
        ((χ i).mvfderiv_apply_mfderiv_symm_apply (by simp) hpt w)))
    hK hKW
  refine ⟨J, hJ, fun i hi z hz w ↦ ?_, hJU⟩
  have hzt := hWt i hi (hKW i hi hz)
  have hy := (χ i).symm.map_source (by simpa using hzt)
  rw [J.chartPushforward_eq_of_almostComplexStructureAt_eq (χ i) _ hzt
    (hJK i hi _ hy (mem_image_of_mem _ hz))]
  exact AlmostComplexStructure.constSmooth_apply _ z w

end PartialDiffeomorph

/-! ### Charts that carry `J` to the standard structure -/

namespace SymplecticGeometry

open TauCeti

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Fintype ι]

/-- Let `ψ` be a smooth chart from `M` into `StdSpace ι` and `y` a point of its source at which
`ψ` pushes `J` forward to the standard complex structure `J₀`, and let `L` be a continuous
complex-linear map from `ι → ℂ` to a complex normed space `F`. Then `ψ`, followed by the
identification `(complexToRealEuclidean ι).symm` of `StdSpace ι` with `ι → ℂ` and then by `L`,
is pseudoholomorphic at `y` from `J` to multiplication by `i` on `F`. -/
theorem isPseudoholomorphicAt_comp_complexToRealEuclidean_symm_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞) {y : M} (hy : y ∈ ψ.source)
    (hJ : J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y) = stdComplexStructureCLM ι)
    (L : (ι → ℂ) →L[ℂ] F) :
    IsPseudoholomorphicAt J (SmoothAlmostComplexStructure.ofComplexManifold F F)
      (L ∘ (complexToRealEuclidean ι).symm ∘ ψ) y := by
  set L' : StdSpace ι →L[ℝ] F :=
    (L.restrictScalars ℝ).comp (complexToRealEuclidean ι).symm.toContinuousLinearMap
  have h : ⇑L ∘ ⇑(complexToRealEuclidean ι).symm = ⇑L' :=
    funext fun v ↦ by simp [L']
  rw [← Function.comp_assoc, h]
  refine J.isPseudoholomorphicAt_comp_of_fderiv ψ hy L'.differentiableAt fun w ↦ ?_
  simp [L'.fderiv, hJ, L']

/-- Let `χ` be a smooth chart from `M` into `StdSpace ι`, `c` a real number, and `z` a point
with `c • z` in the target of `χ`, at which `χ` pushes `J` forward to the standard structure
`J₀`. Then `z ↦ χ⁻¹ (c • z)` is pseudoholomorphic at `z` from the constant structure `J₀` to
`J`. -/
theorem _root_.PartialDiffeomorph.isPseudoholomorphicAt_symm_comp_smul
    (χ : PartialDiffeomorph I 𝓘(ℝ, StdSpace ι) M (StdSpace ι) ∞)
    {J : SmoothAlmostComplexStructure I M} (c : ℝ) {z : StdSpace ι}
    (hz : c • z ∈ χ.target)
    (hJ : J.chartPushforward χ.toOpenPartialHomeomorph (c • z) = stdComplexStructureCLM ι) :
    IsPseudoholomorphicAt (stdComplexStructure ι).constSmooth J
      (fun z ↦ χ.symm (c • z)) z := by
  have h₁ : IsPseudoholomorphicAt (stdComplexStructure ι).constSmooth J χ.symm (c • z) := by
    refine isPseudoholomorphicAt_of_hasMFDerivAt
      ((χ.symm.mdifferentiableAt (by simp) hz).hasMFDerivAt) fun w ↦ ?_
    have h := J.mfderiv_symm_apply_chartPushforward_apply χ hz w
    rw [hJ] at h
    refine (congrArg _ ?_).trans h
    exact (AlmostComplexStructure.constSmooth_apply _ (c • z) w).trans
      (stdComplexStructureCLM_apply (ι := ι) w).symm
  have h₂ : IsPseudoholomorphicAt (stdComplexStructure ι).constSmooth
      (stdComplexStructure ι).constSmooth (fun z : StdSpace ι ↦ c • z) z := by
    have hd :
        HasFDerivAt (fun z : StdSpace ι ↦ c • z) (c • ContinuousLinearMap.id ℝ (StdSpace ι)) z :=
      (hasFDerivAt_id z).const_smul c
    refine isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_iff_hasFDerivAt.2 hd) fun w ↦ ?_
    have e (x v : StdSpace ι) :
        (stdComplexStructure ι).constSmooth x v = stdComplexStructure ι v :=
      AlmostComplexStructure.constSmooth_apply _ x v
    refine (congrArg (⇑(c • ContinuousLinearMap.id ℝ (StdSpace ι))) (e z w)).trans
      (Eq.trans ?_ (e (c • z) _).symm)
    exact (map_smul (stdComplexStructure ι).toLinearMap c w).symm
  exact h₁.comp h₂

end SymplecticGeometry

end
