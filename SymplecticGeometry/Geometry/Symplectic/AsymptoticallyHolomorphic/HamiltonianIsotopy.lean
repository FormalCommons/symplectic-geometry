/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
public import SymplecticGeometry.Geometry.Symplectic.Flux.CompactSupport
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Isotopy
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Homotopy
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.SymplecticSubmanifold
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Topology.VectorBundle.ZeroSet
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic

/-!
# A Hamiltonian isotopy between the zero sets of a uniformly transverse homotopy

Let `s₀` and `s₁` be asymptotically holomorphic sequences of sections of the powers
`PowerBundle P k` over a closed manifold `M` of dimension `2 (n + 1)`, with `σ` closed and
compatible with `J`, and suppose that the transversality quantity of every section
`s₀ k + t • (s₁ k - s₀ k)`, `t ∈ [0, 1]`, of their linear homotopy is at least `η > 0` everywhere
once `k` is large, with one threshold in `k` for all `t`. Then for every large `k` there is a
compactly supported Hamiltonian diffeotopy `Φ` of `M` whose slice at each time `t` carries the
zero set of `s₀ k` onto that of `s₀ k + t • (s₁ k - s₀ k)`
(`IsAsymptoticallyHolomorphic.eventually_exists_isCompactlySupportedHamiltonian_image_zeroSet`,
in the namespace `SymplecticGeometry.RescaledUnitaryCharts`).
At `t = 1` it carries the zero set of `s₀ k` onto that of `s₁ k`.

The proof puts together three results. For `k` large, the homotopy is jointly smooth and, at
every time, dominated by its complex-linear part at its zeros
(`eventually_homotopy_contMDiff_and_norm_complexAntilinearPart_lt_norm_complexLinearPart`),
hence transverse to the zero section. Its zero sets are then the images of the slices of one
smooth isotopy starting at the inclusion of `{s₀ k = 0}`
(`TauCeti.SmoothEmbedding.exists_smoothIsotopy_ofTransverseSection`). Each slice differs from
the inclusion of the zero set at its time by a diffeomorphism
(`Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`), and that inclusion is a symplectic
submanifold embedding
(`SymplecticGeometry.isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt`),
so every slice pulls `σ` back to a nondegenerate form. The isotopy is then followed by a
Hamiltonian diffeotopy of `M`
(`TauCeti.SmoothIsotopy.exists_isCompactlySupportedHamiltonian_image_range_eq`).

This is the isotopy of Remark 3 of [Giroux2017]: the uniqueness up to isotopy of the zero sets
of asymptotically holomorphic sections in [Auroux1997], with the isotopy made Hamiltonian.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Remark 3
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
-/

public section

open Bundle Function Module Set
open scoped Manifold ContDiff
open TauCeti

namespace SymplecticGeometry

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

namespace RescaledUnitaryCharts

namespace IsAsymptoticallyHolomorphic

/-- **A Hamiltonian isotopy between the zero sets of a uniformly transverse homotopy.** Let `M`
be a closed boundaryless manifold of dimension `2 (n + 1)`, with a closed two-form `σ` compatible
with `J` and the metric `g(v, w) = σ(v, J w)`, let `α` be a circle connection form and `D` rescaled
unitary charts of radius `ρ₀ > 0`. Let `s₀`, `s₁` be asymptotically holomorphic for `D`, and
suppose that for `k` large, for every `t ∈ [0, 1]` and every point `x`, the transversality
quantity of `s₀ k + t • (s₁ k - s₀ k)` at `x` is at least `η > 0`. Then for `k` large there is a
compactly supported Hamiltonian diffeotopy `Φ` of `M` for `σ` whose slice at every time
`t ∈ [0, 1]` maps the zero set of `s₀ k` onto the zero set of `s₀ k + t • (s₁ k - s₀ k)`. -/
theorem eventually_exists_isCompactlySupportedHamiltonian_image_zeroSet
    [T2Space M] [I.Boundaryless]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hσ : σ.IsClosed) (hc : σ.Compatible J) (hα : IsCircleConnectionForm α)
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : finrank ℝ E = 2 * (n + 1))
    {s₀ s₁ : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs₀ : D.IsAsymptoticallyHolomorphic s₀) (hs₁ : D.IsAsymptoticallyHolomorphic s₁)
    (ht : ∀ᶠ k in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M,
      η ≤ transversalityQuantity J α k (s₀ k + (t : ℂ) • (s₁ k - s₀ k)) x) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ Φ : Diffeotopy I ∞ M,
      Φ.IsCompactlySupportedHamiltonian σ ∧
      ∀ t : unitInterval, Φ.timeSlice t '' {x | s₀ k x = 0} =
        {x | (s₀ k + ((t : ℝ) : ℂ) • (s₁ k - s₀ k)) x = 0} := by
  obtain rfl := hc.eq_riemannianBundle hg
  let := hc.riemannianBundle
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne
  filter_upwards
    [eventually_homotopy_contMDiff_and_norm_complexAntilinearPart_lt_norm_complexLinearPart D hc
      hα hρ₀ hη hs₀ hs₁ ht] with k ⟨hjoint, hslice⟩
  -- Step 1: the homotopy, smooth and transverse at every time.
  let s : unitInterval → Π y, PowerBundle P k y := fun t ↦ s₀ k + ((t : ℝ) : ℂ) • (s₁ k - s₀ k)
  have hsl (t : unitInterval) := (hslice t t.property).1
  have hdom (t : unitInterval) := (hslice t t.property).2
  have htr (t : unitInterval) :
      ∀ x, s t x = 0 → Surjective
        (sectionLinearization (F := CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))) I
          _root_.id (s t) x) :=
    isTransverse_of_norm_dbar_lt (PowerBundle.finrank_eq_one (P := P) k) (powerConnection α k)
      (fun x _ ↦ (hsl t x).mdifferentiableAt (by simp)) (hdom t)
  let E' := EuclideanSpace ℝ (Fin (2 * n))
  have hE : finrank ℝ E' + finrank ℝ (CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))) =
      finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, CharacterLine.finrank_real_eq_two, hn]
    ring
  -- Step 2: the zero sets move by a smooth isotopy `e` from the inclusion of `{s 0 = 0}`.
  let _ : ChartedSpace E' {x | s 0 x = 0} := transverseZeroSetChartedSpace (by simp) (hsl 0)
    (htr 0) hE
  have : IsManifold 𝓘(ℝ, E') ∞ {x | s 0 x = 0} :=
    isManifold_transverseZeroSet (by simp) (hsl 0) (htr 0) hE
  have : CompactSpace {x | s 0 x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) (hsl 0).continuous
  obtain ⟨f₁, e, he⟩ := SmoothEmbedding.exists_smoothIsotopy_ofTransverseSection hjoint htr hE
  -- Step 3: every slice of `e` pulls `σ` back to a nondegenerate form.
  have hnd (t : unitInterval) : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ) := by
    let _ : ChartedSpace E' {x | s t x = 0} := zeroSetChartedSpaceOfNormDbarLt hc
      (PowerBundle.finrank_eq_one (P := P) k) (powerConnection α k) (hsl t) (hdom t) hE
    have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one (P := P) k)
      (powerConnection α k) (hsl t) (hdom t) hE
    have hi := isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt (E' := E') hc
      (PowerBundle.finrank_eq_one (P := P) k) (powerConnection α k) (hsl t) (hdom t) hE
    obtain ⟨φ, hφ⟩ := (e.timeSlice t).isSmoothEmbedding.exists_diffeomorph_of_range_eq
      hi.isSmoothEmbedding
        (by rw [he t, SmoothEmbedding.coe_ofNormDbarLt, Subtype.range_coe])
    have hcomp : ⇑(e.timeSlice t) = ⇑(SmoothEmbedding.ofNormDbarLt (E' := E') hc
        (PowerBundle.finrank_eq_one (P := P) k) (powerConnection α k) (hsl t) (hdom t) hE) ∘ φ :=
      funext fun x ↦ (hφ x).symm
    have hφi := (φ.isSymplecticSubmanifoldEmbedding_comp_diffeomorph_iff).2 hi
    rw [← hcomp] at hφi
    exact hφi.isNondegenerate_mpullback
  -- Step 4: a Hamiltonian diffeotopy follows `e`.
  obtain ⟨Φ, hΦ, hΦe⟩ := SmoothIsotopy.exists_isCompactlySupportedHamiltonian_image_range_eq
    ⟨hσ, hc.tames.isNondegenerate⟩ _ e hnd
  refine ⟨Φ, hΦ, fun t ↦ ?_⟩
  have h := hΦe t
  rw [he t, SmoothEmbedding.range_ofTransverseSection] at h
  simpa only [s, Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, add_zero] using h

end IsAsymptoticallyHolomorphic

end RescaledUnitaryCharts

end SymplecticGeometry

end
