/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Sets.Opens

/-!
# Diffeomorphisms of neighbourhoods with a prescribed derivative that pull back a closed form

Let `f₀ : Q → M₀` and `f₁ : Q → M₁` be smooth embeddings of the same manifold, let `ω₀` and `ω₁`
be closed two-forms on `M₀` and `M₁` with `ω₀` nondegenerate at the points of `f₀ (Q)`, and let
`A q : T_{f₀ q} M₀ ≃ T_{f₁ q} M₁` be a smooth family of linear isomorphisms with
`A q ∘ df₀ q = df₁ q` that carry `ω₁` at `f₁ q` to `ω₀` at `f₀ q`. Then
`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_and_mpullback_eq` gives open
neighbourhoods `U₀` of `f₀ (Q)` and `U₁` of `f₁ (Q)` and a diffeomorphism `ψ : U₀ ≃ U₁` with
`ψ ∘ f₀ = f₁`, `dψ (f₀ q) = A q` and `ψ^* ω₁ = ω₀`. Neither compactness of `Q` nor closedness of
the images is assumed. For symplectic `ω₀` and `ω₁` the maps `A q` are linear symplectomorphisms
of the tangent spaces, and `ψ` is a symplectomorphism.

This is the common step of the neighbourhood theorems of McDuff–Salamon, §3.4
([McDuffSalamon2017], proofs of Theorems 3.4.10 and 3.4.13), with the conclusion on the first
derivative that the errata [McDuffSalamon2019Errata] add to the relative Moser lemma.

## Proof

`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq` gives a diffeomorphism
`ψ' : U₀ ≃ U₁` with `ψ' ∘ f₀ = f₁` and derivative `A q` at `f₀ q`. Read as a partial
diffeomorphism `Ψ` from `M₀` to `M₁` with source `U₀`, its differential at each point `f₀ q` is
`A q`, which carries `ω₁` to `ω₀`. Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`, which asks for second
countability of the source `M₀` only, then corrects `Ψ` by the relative Moser theorem to a
diffeomorphism of neighbourhoods that pulls `ω₁` back to `ω₀` and agrees with `Ψ` to first order
along `f₀ (Q)`. Its statement for a given family `A`, Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`, also asks `M₁` to be second
countable; the theorem here does not.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_mfderiv_eq_and_mpullback_eq`: the
  diffeomorphism of open neighbourhoods with prescribed derivative along the embedded manifold
  that pulls one closed form back to the other.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4.
* [D. McDuff and D. Salamon, *Errata*][McDuffSalamon2019Errata]
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Bundle

namespace TauCeti.SmoothEmbedding

variable {EQ E₀ E₁ HQ H₀ H₁ Q M₀ M₁ : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace HQ] [TopologicalSpace H₀] [TopologicalSpace H₁]
  {J : ModelWithCorners ℝ EQ HQ} {I₀ : ModelWithCorners ℝ E₀ H₀}
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  [J.Boundaryless] [I₀.Boundaryless] [I₁.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold J ∞ Q]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀]
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]

/-- **Diffeomorphisms of neighbourhoods with a prescribed derivative that pull back a closed
form.** Let `f₀ : Q → M₀` and
`f₁ : Q → M₁` be smooth embeddings into Hausdorff manifolds without boundary, `M₀` second
countable, with closed two-forms `ω₀` and `ω₁`, `ω₀` nondegenerate at each point `f₀ q`, and let
`A q : T_{f₀ q} M₀ ≃L[ℝ] T_{f₁ q} M₁` be linear isomorphisms forming a smooth section over `Q`
of the bundle of linear maps between the pull-backs `f₀ *ᵖ TM₀` and `f₁ *ᵖ TM₁`, with
`A q (df₀ q v) = df₁ q v` and `ω₁ (A q v, A q w) = ω₀ (v, w)` at `f₁ q` and `f₀ q`. Then
there are open sets `U₀ ⊆ M₀` and `U₁ ⊆ M₁` and a diffeomorphism `ψ : U₀ ≃ U₁` such that, for
every `q`, `f₀ q ∈ U₀`, `ψ (f₀ q) = f₁ q` and the derivative of `ψ` at `f₀ q` is `A q`, and `ψ`
pulls the restriction of `ω₁` to `U₁` back to the restriction of `ω₀` to `U₀`. Neither
compactness of `Q` nor closedness of the images is assumed. -/
theorem exists_diffeomorph_opens_mfderiv_eq_and_mpullback_eq [SecondCountableTopology M₀]
    (f₀ : SmoothEmbedding J I₀ ∞ Q M₀) (f₁ : SmoothEmbedding J I₁ ∞ Q M₁)
    {ω₀ : SmoothTwoForm I₀ M₀} {ω₁ : SmoothTwoForm I₁ M₁}
    (hω₀ : ω₀.IsClosed) (hnd : ∀ q, (ω₀.bilinFormAt (f₀ q)).Nondegenerate) (hω₁ : ω₁.IsClosed)
    (A : ∀ q, TangentSpace I₀ (f₀ q) ≃L[ℝ] TangentSpace I₁ (f₁ q))
    (hA : ContMDiff J (J.prod 𝓘(ℝ, E₀ →L[ℝ] E₁)) ∞ (fun q ↦ TotalSpace.mk' (E₀ →L[ℝ] E₁)
      (E := fun q ↦ ((f₀ : Q → M₀) *ᵖ (TangentSpace I₀)) q →L[ℝ]
        ((f₁ : Q → M₁) *ᵖ (TangentSpace I₁)) q) q
        (A q : TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ q))))
    (hAf : ∀ q v, A q (mfderiv J I₀ f₀ q v) = mfderiv J I₁ f₁ q v)
    (hAω : ∀ q v w, ω₁.eval₂ (f₁ q) (A q v) (A q w) = ω₀.eval₂ (f₀ q) v w) :
    ∃ (U₀ : Opens M₀) (U₁ : Opens M₁) (ψ : U₀ ≃ₘ⟮I₀, I₁⟯ U₁),
      (∀ q, ∃ h : f₀ q ∈ U₀, (ψ ⟨f₀ q, h⟩ : M₁) = f₁ q ∧
        mfderiv I₀ I₁ ψ ⟨f₀ q, h⟩ =
          (A q : TangentSpace I₀ (f₀ q) →L[ℝ] TangentSpace I₁ (f₁ q))) ∧
      SmoothForm.mpullback ψ ψ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → M₁) contMDiff_subtypeVal ω₁) =
        SmoothForm.mpullback (Subtype.val : U₀ → M₀) contMDiff_subtypeVal ω₀ := by
  obtain ⟨U₀, U₁, ψ', hψ'⟩ := exists_diffeomorph_opens_mfderiv_eq f₀ f₁ A hA hAf
  choose hfU hψ'f hψ'd using hψ'
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · -- Without points to work along, the empty open sets will do.
    exact ⟨⊥, ⊥, Diffeomorph.ofIsEmpty, fun q ↦ (hQ.false q).elim, Subsingleton.elim _ _⟩
  have hU₀ : Nonempty U₀ := ⟨⟨f₀ q₀, hfU q₀⟩⟩
  -- `ψ'`, read as a partial diffeomorphism from `M₀` to `M₁` with source `U₀`.
  let Ψ : PartialDiffeomorph I₀ I₁ M₀ M₁ ∞ := ψ'.toPartialDiffeomorph.liftOpens hU₀
  have hsrc (q : Q) : f₀ q ∈ Ψ.source := by
    rw [ψ'.toPartialDiffeomorph_liftOpens_source hU₀]
    exact hfU q
  have hΨf (q : Q) : Ψ (f₀ q) = f₁ q :=
    (congrFun (ψ'.toPartialDiffeomorph.liftOpens_comp_subtypeVal hU₀) ⟨f₀ q, hfU q⟩).trans <| by
      rw [Function.comp_apply, Diffeomorph.coe_toPartialDiffeomorph]
      exact hψ'f q
  have hΨd (q : Q) (v : TangentSpace I₀ (f₀ q)) : mfderiv I₀ I₁ Ψ (f₀ q) v = A q v := by
    have h := ψ'.toPartialDiffeomorph.mfderiv_liftOpens_apply_coe (⟨f₀ q, hfU q⟩ : U₀) v
    rw [Diffeomorph.coe_toPartialDiffeomorph, hψ'd q] at h
    exact h
  -- Since each `A q` carries `ω₁` to `ω₀`, so does the differential of `Ψ` along `f₀ (Q)`, and
  -- Tau Ceti's relative Moser theorem with prescribed differential corrects `Ψ`.
  obtain ⟨V₀, V₁, φ, hφ, hpull⟩ := SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq_of_eval₂_eq
    f₀ hω₀ hnd hω₁ Ψ hsrc fun q v w ↦ by
      rw [hΨd, hΨd]
      exact (SmoothForm.eval₂_congr_basePoint ω₁ (hΨf q) (A q v) (A q w)).trans (hAω q v w)
  refine ⟨V₀, V₁, φ, fun q ↦ ?_, hpull⟩
  obtain ⟨h, hφf, hφd⟩ := hφ q
  exact ⟨h, hφf.trans (hΨf q), ContinuousLinearMap.ext fun v ↦ (hφd v).trans (hΨd q v)⟩

end TauCeti.SmoothEmbedding

end
