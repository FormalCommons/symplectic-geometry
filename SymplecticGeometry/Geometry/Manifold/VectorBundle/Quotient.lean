/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Quotient
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Orthogonal

/-!
# Smooth complements of subbundles and splittings of quotient bundles

Let `V` be a `C^n` subbundle, with local frames of size `r`, of a real `C^n` vector bundle `E`
with finite-dimensional fibres over a σ-compact Hausdorff manifold. This file shows that `V` has
complements `C x` in the fibres such that the projections onto `V` along `C` and onto `C` along
`V` are `C^n` maps of total spaces. As a consequence, the identifications
`E x ⧸ V x ≃ C x` (`Submodule.quotientEquivOfIsCompl`) form a `C^n` map from the total space of
Tau Ceti's quotient bundle `E ⧸ V` (`TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle`)
to that of `E`: a smooth linear splitting of the quotient map.

The complements are the orthogonal complements of `V` for a `C^n` Riemannian metric on `E`, which
exists by Tau Ceti's `TauCeti.nonempty_contMDiffRiemannianMetric`; the two projections are smooth
by `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_orthogonal` and
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_orthogonal_projectionOnto`. Near a
point of `E ⧸ V`, a class is the class of a `C^n` family of vectors of `E`
(`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffAt_mk_eq`), and its image in `C` is
the projection of that family onto `C`.

## Main results

* `TauCeti.HasLocalContMDiffSubbundleFrames.exists_isCompl_contMDiff_projectionOnto`: a `C^n`
  subbundle over a σ-compact Hausdorff base has a complement with `C^n` projections.
* `TauCeti.HasLocalContMDiffSubbundleFrames.exists_isCompl_contMDiff_quotientEquivOfIsCompl`:
  the quotient map of such a subbundle has a `C^n` linear splitting.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10,
  for subbundles and their orthogonal complements for a bundle metric.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {r : ℕ} {V : Π x, Submodule ℝ (E x)}

/-- **Smooth subbundles have smooth complements.** Let `V` be a family of subspaces of the fibres
of a real `C^n` vector bundle `E` with finite-dimensional fibres over a σ-compact Hausdorff
manifold, with `C^n` local frames of size `r`. Then there are complements `C x` of the `V x` such
that the projection of `E` onto `V` along `C` is a `C^n` map from the total space of `E` to that
of the subbundle `V`, and the projection of `E` onto `C` along `V` is a `C^n` map from the total
space of `E` to itself. -/
theorem exists_isCompl_contMDiff_projectionOnto
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V) :
    letI := subbundleTopology F (F' := Fin r → ℝ) V
    letI := hV.fiberBundle
    ∃ (C : Π x, Submodule ℝ (E x)) (hC : ∀ x, IsCompl (V x) (C x)),
      ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, Fin r → ℝ)) n
        (fun w : TotalSpace F E ↦ (⟨w.proj, (V w.proj).projectionOnto _ (hC w.proj) w.snd⟩ :
          TotalSpace (Fin r → ℝ) fun x ↦ V x)) ∧
      ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
        (fun w : TotalSpace F E ↦ (⟨w.proj, ((C w.proj).projectionOnto _ (hC w.proj).symm
          w.snd : E w.proj)⟩ : TotalSpace F E)) := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := IB) (n := n) (F := F) (E := E)
  -- A metric is positive definite, so `V x` meets its orthogonal only in `0`.
  have hd (x : B) :
      Disjoint (V x) (LinearMap.BilinForm.orthogonal (g.inner x).toLinearMap₁₂ (V x)) := by
    refine Submodule.disjoint_def.2 fun v hv hv' ↦ ?_
    by_contra h0
    exact (g.pos x v h0).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.1 hv') v hv)
  have hc (x : B) :
      IsCompl (V x) (LinearMap.BilinForm.orthogonal (g.inner x).toLinearMap₁₂ (V x)) :=
    have := VectorBundle.finiteDimensional ℝ F E x
    LinearMap.BilinForm.isCompl_orthogonal_of_disjoint (hd x)
  have hW := hV.orthogonal_of_disjoint g.contMDiff hd
  let := subbundleTopology F (F' := Fin (finrank ℝ F - r) → ℝ)
    fun x ↦ LinearMap.BilinForm.orthogonal (g.inner x).toLinearMap₁₂ (V x)
  let := hW.fiberBundle
  exact ⟨fun x ↦ LinearMap.BilinForm.orthogonal (g.inner x).toLinearMap₁₂ (V x), hc,
    hV.contMDiff_totalSpace_projectionOnto_orthogonal g.contMDiff hd,
    hW.contMDiff_totalSpace_inclusion.comp
      (hV.contMDiff_totalSpace_orthogonal_projectionOnto g.contMDiff hd)⟩

/-- **Quotient bundles split smoothly.** Let `V` be a family of subspaces of the fibres of a real
`C^n` vector bundle `E` with finite-dimensional fibres over a σ-compact Hausdorff manifold, with
`C^n` local frames of size `r`. Then there are complements `C x` of the `V x` such that
`⟨x, y⟩ ↦ ⟨x, Submodule.quotientEquivOfIsCompl (V x) (C x) _ y⟩`, which sends the class of `v`
to the projection of `v` onto `C x` along `V x`, is a `C^n` map from the total space of the
quotient bundle `E ⧸ V` (`TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle`) to that
of `E`. -/
theorem exists_isCompl_contMDiff_quotientEquivOfIsCompl {κ : Type*} [Fintype κ]
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V)
    (hκ : Fintype.card (Fin r) + Fintype.card κ = finrank ℝ F) :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    ∃ (C : Π x, Submodule ℝ (E x)) (hC : ∀ x, IsCompl (V x) (C x)),
      ContMDiff (IB.prod 𝓘(ℝ, κ → ℝ)) (IB.prod 𝓘(ℝ, F)) n
        (fun p : TotalSpace (κ → ℝ) (fun x ↦ E x ⧸ V x) ↦
          (⟨p.proj, ((V p.proj).quotientEquivOfIsCompl (C p.proj) (hC p.proj) p.snd :
            E p.proj)⟩ : TotalSpace F E)) := by
  let := subbundleTopology F (F' := Fin r → ℝ) V
  let := hV.fiberBundle
  obtain ⟨C, hC, -, hP⟩ := hV.exists_isCompl_contMDiff_projectionOnto
  refine ⟨C, hC, ?_⟩
  let := (hV.quotientPrebundle hκ).totalSpaceTopology
  let := (hV.quotientPrebundle hκ).toFiberBundle
  -- Near `p₀`, classes are classes of a smooth family `s` of vectors; project it onto `C`.
  intro p₀
  obtain ⟨s, hs, hsp⟩ := hV.exists_contMDiffAt_mk_eq hκ p₀
  refine (hP.contMDiffAt.comp p₀ hs).congr_of_eventuallyEq ?_
  filter_upwards [hsp] with p hp
  rw [← hp, Submodule.quotientEquivOfIsCompl_apply_mk]
  -- What remains is the composite `hP ∘ s` at `p`, up to beta reduction.
  rfl

end TauCeti.HasLocalContMDiffSubbundleFrames

end
