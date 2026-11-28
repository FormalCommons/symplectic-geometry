/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Symplectic.Manifold.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# The relative Moser theorem with prescribed first derivative

Consider closed two-forms `σ₀`, `σ₁` on a boundaryless Hausdorff second-countable manifold `M`, and
let `f : Q → M` be an embedding. Suppose that at every point `f q` the two forms coincide as forms
on the whole tangent space `T_{f q} M`, and that `σ₀` is nondegenerate there. Then
`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_eq_along` gives open sets `U₀`, `U₁`
containing `f(Q)` and a diffeomorphism `φ : U₀ → U₁` with `φ^* σ₁ = σ₀`, which fixes every point
of `f(Q)` and whose differential at each of them is the identity of `T_{f q} M`
([McDuffSalamon2017], Lemma 3.2.1, with the first-order conclusion of
[McDuffSalamon2019Errata], p. 109; [CannasdaSilva2001Lectures], Theorem 7.4). The source `Q` need
not be compact, and the image `f(Q)` need not be closed.

The proof is Moser's argument along a flow that is only partially defined.

1. Tau Ceti's relative Poincaré lemma
   (`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`, in the form of
   `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub`) gives, on a tube `W`
   around `f(Q)`, a primitive `β` of `σ₁ - σ₀` that vanishes along `f(Q)`. Since `σ₁ - σ₀`
   vanishes at the points of `f(Q)` as a form on the ambient tangent spaces, the coordinate
   expressions of `β` also have zero derivative there.
2. The tube is chosen inside the open set of points at which every form `σ₀ + s (σ₁ - σ₀)` with
   `s ∈ [0, 1]` is nondegenerate
   (`TauCeti.SmoothTwoForm.isOpen_setOfPred_forall_mem_Icc_nondegenerate`).
   This set contains `f(Q)`, where all these forms equal `σ₀`.
3. Tau Ceti's Moser theorem on the domain of the flow, on an open subset
   (`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens`), applied to
   `W` and `β`, gives a partial diffeomorphism of `M` whose source contains the zeros of `β`,
   hence `f(Q)`. It pulls `σ₁` back to `σ₀` on its source, fixes `f(Q)`, and has the identity
   as its differential there, where `β` has zero first jet.
4. Read as a diffeomorphism between its source and its target
   (`PartialDiffeomorph.toDiffeomorphSourceTarget`), it is the diffeomorphism of the theorem.

The proof adapts Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq` and
`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_of_eq_along` from a compactly supported cut-off
flow to the local flow.

## Main results

* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub_of_eq_along`: steps 1 and 2,
  a tube around `f(Q)` on which the segment is nondegenerate, with a primitive of `σ₁ - σ₀` that
  vanishes with its first jet along `f(Q)`.
* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_eq_along`: the relative Moser theorem with
  prescribed first derivative, for an embedding with a source that need not be compact and an
  image that need not be closed.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [D. McDuff and D. Salamon, *Errata*][McDuffSalamon2019Errata]
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures]
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace SmoothEmbedding

variable [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]

open TopologicalSpace SmoothTwoForm in
/-- Steps 1 and 2 of the relative Moser theorem. Let `σ₀`, `σ₁` be closed two-forms that agree at
every point `f q` as forms on the whole tangent space `T_{f q} M`, with `σ₀` nondegenerate there.
Then there is an open `W` containing `f(Q)` on which every form `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`,
is nondegenerate, and a one-form `β` on `W` with `dβ = σ₁ - σ₀` there, which vanishes at every
point `f q` and whose coordinate expression in the chart at `f q` has zero derivative there. -/
theorem exists_smoothForm_relative_primitive_sub_of_eq_along (f : SmoothEmbedding J I ∞ Q M)
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) (h₁ : σ₁.IsClosed)
    (hnd : ∀ q, (σ₀.bilinFormAt (f q)).Nondegenerate)
    (heq : ∀ q, σ₁.val (f q) = σ₀.val (f q)) :
    ∃ (W : Opens M) (_ : (W : Set M) ⊆
        {x | ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate})
      (hfW : range f ⊆ W) (β : SmoothForm I W ℝ 1),
      mextDeriv β.val =
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ₁ -
          SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ₀).val ∧
      (∀ q, β.val ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
      ∀ q, HasFDerivAt (RoughForm.inChartAt β.val ⟨f q, hfW (mem_range_self q)⟩)
        (0 : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
        (extChartAt I (⟨f q, hfW (mem_range_self q)⟩ : W) ⟨f q, hfW (mem_range_self q)⟩) := by
  -- Along `f(Q)`, every form of the segment from `σ₀` to `σ₁` is `σ₀`.
  have hfO : range f ⊆
      {x | ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate} := by
    rintro _ ⟨q, rfl⟩ s -
    exact bilinFormAt_add_smul_sub_of_eq (heq q) s ▸ hnd q
  have hf : SmoothForm.mpullback f f.contMDiff σ₁ = SmoothForm.mpullback f f.contMDiff σ₀ :=
    (SmoothForm.mpullback_eq_iff _).2 (funext fun q ↦ by
      rw [SmoothForm.coe_mpullback, mpullback_apply_congr (heq q)])
  obtain ⟨W, hWO, hfW, β, hdβ, hβ0, hβ1⟩ := f.exists_smoothForm_relative_primitive_sub h₀ h₁
    hf (isOpen_setOfPred_forall_mem_Icc_nondegenerate σ₀ σ₁) hfO
  exact ⟨W, hWO, hfW, β, hdβ, hβ0, fun q ↦ hβ1 q (heq q)⟩

open TopologicalSpace in
/-- **The relative Moser theorem with prescribed first derivative.** Consider closed two-forms
`σ₀`, `σ₁` on a boundaryless Hausdorff second-countable manifold `M`, and let `f : Q → M` be a
smooth embedding. Suppose that at every point `f q` the forms `σ₁` and `σ₀` agree on the whole
tangent space `T_{f q} M`, and that `σ₀` is nondegenerate there. Then there are open sets `U₀`,
`U₁` of `M` containing `f(Q)` and a diffeomorphism `φ : U₀ → U₁` which pulls the restriction of
`σ₁` to `U₁` back to the restriction of `σ₀` to `U₀`, fixes every point `f q`, and has the
identity of `T_{f q} M` as its differential there.

This generalizes Tau Ceti's `TauCeti.SmoothTwoForm.exists_diffeomorph_opens_of_eq_along`: the
source `Q` need not be compact, and the image `f(Q)` need not be closed in `M`.

Milestone: *Relative Moser theorem with prescribed first derivative*. -/
theorem exists_diffeomorph_opens_of_eq_along (f : SmoothEmbedding J I ∞ Q M)
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed) (h₁ : σ₁.IsClosed)
    (hnd : ∀ q, (σ₀.bilinFormAt (f q)).Nondegenerate)
    (heq : ∀ q, σ₁.val (f q) = σ₀.val (f q)) :
    ∃ (U₀ U₁ : Opens M) (φ : U₀ ≃ₘ⟮I, I⟯ U₁),
      (∀ q, ∃ h : f q ∈ U₀, (φ ⟨f q, h⟩ : M) = f q ∧
        mfderiv I I φ ⟨f q, h⟩ = ContinuousLinearMap.id ℝ (TangentSpace I (⟨f q, h⟩ : U₀))) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → M) contMDiff_subtypeVal σ₁) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal σ₀ := by
  -- A primitive of `σ₁ - σ₀` on a tube `W` around `f(Q)` on which the segment is nondegenerate,
  -- vanishing with its first jet along `f(Q)`.
  obtain ⟨W, hWO, hfW, β, hdβ, hβ0, hβ1⟩ :=
    f.exists_smoothForm_relative_primitive_sub_of_eq_along h₀ h₁ hnd heq
  -- Moser's argument along the local flow on `W`, read in `M`.
  obtain ⟨Φ, -, -, hΦf, hΦ, hΦ1, -⟩ :=
    SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens
      W h₀ (β := β) (by rw [hdβ, ← map_sub, SmoothForm.coe_mpullback])
      fun x hx s hs ↦ hWO hx s hs
  refine ⟨⟨Φ.source, Φ.open_source⟩, ⟨Φ.target, Φ.open_target⟩, Φ.toDiffeomorphSourceTarget,
    fun q ↦ ?_, (SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff Φ).2 hΦ⟩
  obtain ⟨hq, -, hfix⟩ := hΦf ⟨f q, hfW (mem_range_self q)⟩ (hβ0 q)
  refine ⟨hq, by rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe]; exact hfix, ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [Φ.mfderiv_toDiffeomorphSourceTarget_apply _ v, hΦ1 _ (hβ0 q) (hβ1 q)]
  -- The two identities differ only in how the point `f q` of the source is written.
  rfl

end SmoothEmbedding

end TauCeti

end
