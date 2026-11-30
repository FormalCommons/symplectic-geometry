/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The orthogonal complement of a nowhere-zero section of a real Riemannian bundle

Let `E` be a `C^n` real vector bundle with a `C^n` fibre metric, and `s` a nowhere-zero `C^n`
section. The orthogonal projections onto the complements `(ℝ ∙ s x)ᗮ`,
`v ↦ v - (⟪s x, v⟫ / ‖s x‖²) • s x`, form a `C^n` map of the total space of `E` to itself
(`Bundle.contMDiff_starProjection_orthogonal_span_singleton`), of constant rank `rank E - 1`. So
Tau Ceti's constant-rank criterion
`TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range` gives the complements
`C^n` local frames (`Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton`): they
form a `C^n` subbundle `s^⊥` of `E`.

This is the real case of Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.contMDiff_starProjection_orthogonal_span_singleton` and
`Bundle.ContMDiffRiemannianMetric.hasLocalContMDiffSubbundleFrames_orthogonalSpan`, stated there
for the Hermitian complement of a section of a complex bundle; the proofs follow theirs.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 10.32,
  for the local frame criterion that Tau Ceti proves.
-/

public section

open Bundle Module
open scoped Manifold ContDiff InnerProductSpace

namespace Bundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffRiemannianBundle IB n F E]
  {s : ∀ x, E x}

/-- **The orthogonal projection onto the complement of a nowhere-zero section is smooth.** For a
`C^n` Riemannian bundle `E` and a nowhere-zero `C^n` section `s`, the orthogonal projections onto
the complements `(ℝ ∙ s x)ᗮ` form a `C^n` map from the total space of `E` to itself. -/
theorem contMDiff_starProjection_orthogonal_span_singleton
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x))
    (hne : ∀ x, s x ≠ 0) :
    ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n fun p : TotalSpace F E ↦
      (⟨p.proj, (ℝ ∙ s p.proj)ᗮ.starProjection p.snd⟩ : TotalSpace F E) := by
  have hsp := hs.comp (Bundle.contMDiff_proj E (F := F) (IB := IB) (n := n))
  have hc := ((hsp.inner_bundle hsp).inv₀ fun p ↦ inner_self_ne_zero.mpr (hne p.proj)).smul
    (hsp.inner_bundle contMDiff_id)
  have hP : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n fun p : TotalSpace F E ↦
      TotalSpace.mk' F p.proj (((⟪s p.proj, s p.proj⟫_ℝ)⁻¹ * ⟪s p.proj, p.snd⟫_ℝ) • s p.proj) :=
    hc.smul_totalSpace hsp
  refine (ContMDiff.sub_sectionAlong (b := TotalSpace.proj) (s := fun p : TotalSpace F E ↦ p.snd)
    contMDiff_id hP).congr fun p ↦ congrArg (TotalSpace.mk p.proj) ?_
  rw [Submodule.starProjection_orthogonal', sub_apply, Submodule.starProjection_singleton,
    real_inner_self_eq_norm_sq]
  simp [div_eq_inv_mul]

/-- **Smooth frames of the orthogonal complement of a nowhere-zero section.** In a `C^n`
Riemannian bundle `E` of rank `k + 1`, the orthogonal complements `(ℝ ∙ s x)ᗮ` of a nowhere-zero
`C^n` section `s` have `C^n` local frames of size `k`, so they form a `C^n` subbundle of `E`
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). -/
theorem hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton [ContMDiffVectorBundle n F E IB]
    [FiniteDimensional ℝ F] {k : ℕ}
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x))
    (hne : ∀ x, s x ≠ 0) (hk : finrank ℝ F = k + 1) :
    TauCeti.HasLocalContMDiffSubbundleFrames IB n F (Fin k) fun x ↦ (ℝ ∙ s x)ᗮ :=
  TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (fun x ↦ ((ℝ ∙ s x)ᗮ.starProjection : E x →ₗ[ℝ] E x))
    (contMDiff_starProjection_orthogonal_span_singleton hs hne)
    (fun _ ↦ Submodule.range_starProjection _) fun x ↦
      have : Fact (finrank ℝ (E x) = k + 1) := ⟨(VectorBundle.finrank_eq ℝ F E x).trans hk⟩
      Submodule.finrank_orthogonal_span_singleton (hne x)

end Bundle

end
