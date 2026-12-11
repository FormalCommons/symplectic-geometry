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
# Smooth complements of subbundles and smooth splittings of quotient bundles

Let `V` be a `C^n` subbundle, with local frames, of a real `C^n` vector bundle `E` with
finite-dimensional fibres. This file proves two facts.

* Over a σ-compact Hausdorff manifold, `V` has complements `C x` in the fibres which again have
  `C^n` local frames. They are the orthogonal complements of `V` for a `C^n` Riemannian metric on
  `E`, which exists by Tau Ceti's `TauCeti.nonempty_contMDiffRiemannianMetric`; their frames come
  from `TauCeti.HasLocalContMDiffSubbundleFrames.orthogonal_of_disjoint`.
* For any complement `C` of `V` with `C^n` local frames, over any base, the identifications
  `E x ⧸ V x ≃ C x` (`Submodule.quotientEquivOfIsCompl`) form a `C^n` map from the total space of
  Tau Ceti's quotient bundle `E ⧸ V` (`TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle`)
  to that of `E`: a smooth linear splitting of the quotient map. Near a point of `E ⧸ V`, a class
  is the class of a `C^n` family of vectors of `E`
  (`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffAt_mk_eq`), and its image is the
  projection of that family onto `C` along `V`, which is smooth by Tau Ceti's
  `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projectionOnto_of_isCompl`.

## Main results

* `TauCeti.HasLocalContMDiffSubbundleFrames.exists_isCompl_hasLocalContMDiffSubbundleFrames`: a
  `C^n` subbundle over a σ-compact Hausdorff base has a complement with `C^n` local frames.
* `TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_quotientEquivOfIsCompl`: a
  complementary `C^n` subbundle gives a `C^n` linear splitting of the quotient map.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10,
  for subbundles and their orthogonal complements for a bundle metric.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {V : Π x, Submodule ℝ (E x)}

section Complement

variable [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [SigmaCompactSpace B] {r : ℕ}

/-- **Smooth subbundles have smooth complements.** Let `V` be a family of subspaces of the fibres
of a real `C^n` vector bundle `E` with finite-dimensional fibres over a σ-compact Hausdorff
manifold, with `C^n` local frames of size `r`. Then there are complements `C x` of the `V x` in
the fibres with `C^n` local frames of size `dim F - r`. -/
theorem exists_isCompl_hasLocalContMDiffSubbundleFrames
    (hV : HasLocalContMDiffSubbundleFrames IB n F (Fin r) V) :
    ∃ C : Π x, Submodule ℝ (E x), (∀ x, IsCompl (V x) (C x)) ∧
      HasLocalContMDiffSubbundleFrames IB n F (Fin (finrank ℝ F - r)) C := by
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := IB) (n := n) (F := F) (E := E)
  -- A metric is positive definite, so `V x` meets its orthogonal only in `0`.
  have hd (x : B) :
      Disjoint (V x) (LinearMap.BilinForm.orthogonal (g.inner x).toLinearMap₁₂ (V x)) := by
    refine Submodule.disjoint_def.2 fun v hv hv' ↦ ?_
    by_contra h0
    exact (g.pos x v h0).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.1 hv') v hv)
  refine ⟨_, fun x ↦ ?_, hV.orthogonal_of_disjoint g.contMDiff hd⟩
  have := VectorBundle.finiteDimensional ℝ F E x
  exact LinearMap.BilinForm.isCompl_orthogonal_of_disjoint (hd x)

end Complement

variable [∀ x, IsTopologicalAddGroup (E x)] {ι ι' κ : Type*} [Fintype ι] [Finite ι'] [Fintype κ]
  {C : Π x, Submodule ℝ (E x)}

/-- **Quotient bundles split along complementary subbundles.** Let `V` and `C` be families of
subspaces of the fibres of a real `C^n` vector bundle `E` with finite-dimensional fibres, each with
`C^n` local frames, and complementary in every fibre. Then
`⟨x, y⟩ ↦ ⟨x, Submodule.quotientEquivOfIsCompl (V x) (C x) _ y⟩`, which sends the class of `v`
to the projection of `v` onto `C x` along `V x`, is a `C^n` map from the total space of the
quotient bundle `E ⧸ V` (`TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle`) to that
of `E`. -/
theorem contMDiff_totalSpace_quotientEquivOfIsCompl
    (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)
    (hC : HasLocalContMDiffSubbundleFrames IB n F ι' C) (hVC : ∀ x, IsCompl (V x) (C x))
    (hκ : Fintype.card ι + Fintype.card κ = finrank ℝ F) :
    letI := (hV.quotientPrebundle hκ).totalSpaceTopology
    letI := (hV.quotientPrebundle hκ).toFiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, κ → ℝ)) (IB.prod 𝓘(ℝ, F)) n
      (fun p : TotalSpace (κ → ℝ) (fun x ↦ E x ⧸ V x) ↦
        (⟨p.proj, ((V p.proj).quotientEquivOfIsCompl (C p.proj) (hVC p.proj) p.snd :
          E p.proj)⟩ : TotalSpace F E)) := by
  have := Fintype.ofFinite ι'
  let := subbundleTopology F (F' := ι' → ℝ) C
  let := hC.fiberBundle
  -- The projection of `E` onto `C` along `V`, read in `E`.
  have hP := hC.contMDiff_totalSpace_inclusion.comp
    (hC.contMDiff_totalSpace_projectionOnto_of_isCompl hV fun x ↦ (hVC x).symm)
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
