/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import SymplecticGeometry.Geometry.Symplectic.Cotangent.Bundle.WeinsteinChart
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Chern
import SymplecticGeometry.Topology.VectorBundle.Basic

/-!
# Neighbourhoods of Lagrangian submanifolds

Let `f : L → M` be a Lagrangian embedding into a symplectic manifold `(M, σ)`. Then a
neighbourhood of the zero section of the cotangent bundle `T^*L`, with its canonical symplectic
form `TauCeti.CotangentBundle.symplecticForm`, which is `-dλ` for the Liouville form `λ`, is
symplectomorphic to a neighbourhood of `f (L)` by a map `ψ` with `ψ (0_q) = f q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianMap.exists_symplectomorphism_cotangent`).
Neither compactness of `L` nor closedness of its image is needed. Composed with the fibrewise
negation of `T^*L`, such a `ψ` becomes a diffeomorphism `ι` with `ι (0_q) = f q` that pulls `σ`
back to `-CotangentBundle.symplecticForm = dλ`, the form that the sources of the Dehn twist
(Seidel) take as canonical
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianMap.exists_symplectomorphism_cotangent_neg`).

## Proof

Tau Ceti's form of Weinstein's theorem,
`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`,
holds for noncompact `L` and gives a symplectomorphism `φ` from a neighbourhood of `f (L)` to
one of the zero section with `φ (f q) = 0_q`. Its inverse is `ψ`. Since `ψ ∘ 0 = f` on all of
`L`, the chain rule gives `dψ ∘ d0 = df` along the zero section, which Tau Ceti's statement does
not record.

The fibrewise negation `N` of `T^*L` is Tau Ceti's `TauCeti.CotangentBundle.fiberNeg`. It pulls
the canonical form back to its negative
(`TauCeti.CotangentBundle.mpullback_fiberNeg_symplecticForm`) and fixes the zero section
(`TauCeti.CotangentBundle.fiberNeg_apply`), so `ψ ∘ N` is the diffeomorphism for the form `dλ`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianMap.exists_symplectomorphism_cotangent`: the
  Lagrangian neighbourhood theorem.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianMap.exists_symplectomorphism_cotangent_neg`:
  a diffeomorphism from an open set of `T^*L` onto an open set of `M` that pulls `σ` back to
  `-CotangentBundle.symplecticForm = dλ` and maps the zero covector at `q` to `f q`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 3.4.13, and the remarks on non-compact submanifolds on p. 124.
-/

public section

open Bundle Manifold Module TopologicalSpace
open scoped ContDiff Manifold Bundle

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {EL E HL H L M : Type*}
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HL] [TopologicalSpace H]
  {J : ModelWithCorners ℝ EL HL} {I : ModelWithCorners ℝ E H}
  [J.Boundaryless] [I.Boundaryless]
  [TopologicalSpace L] [ChartedSpace HL L] [IsManifold J ∞ L]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- **The Lagrangian neighbourhood theorem.** Let `f : L → M` be a smooth Lagrangian embedding into
a second countable Hausdorff manifold without boundary with a symplectic form `σ`. Then there are
open sets `U` of the cotangent bundle `T^*L` and `V ⊆ M` and a diffeomorphism `ψ : U ≃ V` pulling
the restriction of `σ` back to that of the canonical symplectic form
`TauCeti.CotangentBundle.symplecticForm`, which is `-dλ`, such that for every `q`, the zero
covector at `q` lies in `U`, `ψ` maps it to `f q`, and `dψ` composed with the differential of the
zero section at `q` is `df` at `q`. Neither compactness of `L` nor closedness of `f (L)` is
assumed.

Milestone: *Lagrangian neighbourhood theorem*. -/
theorem IsLagrangianMap.exists_symplectomorphism_cotangent {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {f : SmoothEmbedding J I ∞ L M}
    (hf : hσ.isNondegenerate.IsLagrangianMap J f) :
    ∃ (U : Opens (CotangentBundle J L)) (V : Opens M)
      (ψ : U ≃ₘ⟮J.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V),
      (∀ q, ∃ h : zeroSection (EL →L[ℝ] ℝ) (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ) q ∈ U,
        (ψ ⟨_, h⟩ : M) = f q ∧
        ∀ v, mfderiv (J.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) I ψ ⟨_, h⟩
          (mfderiv J (J.prod 𝓘(ℝ, EL →L[ℝ] ℝ))
            (zeroSection (EL →L[ℝ] ℝ) (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ)) q v) =
            mfderiv J I f q v) ∧
      SmoothForm.mpullback ψ ψ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal σ) =
        SmoothForm.mpullback (Subtype.val : U → CotangentBundle J L) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm J L) := by
  obtain ⟨W, V, φ, hφ0, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding
    ((isLagrangianEmbedding_iff_of_isSmoothEmbedding f.isSmoothEmbedding).2 hf)
  -- The zero section, with values in the open set `V`, and `f` read through `φ⁻¹` on it.
  set ζ := zeroSection (EL →L[ℝ] ℝ) (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ)
  have hV (q : L) : ζ q ∈ V := by
    obtain ⟨h, hq⟩ := hφ0 q
    exact hq ▸ (φ ⟨f q, h⟩).property
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hcoe := _root_.Bundle.coe_zeroSectionSmoothEmbedding (I := J) (F := EL →L[ℝ] ℝ)
    (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ) hn
  set g : L → V := fun q ↦ ⟨ζ q, hV q⟩
  have hg : ContMDiff J (J.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) ∞ g := by
    convert ((_root_.Bundle.zeroSectionSmoothEmbedding (I := J) (F := EL →L[ℝ] ℝ)
      (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ) hn).isImmersion.codRestrict V
      fun q ↦ by rw [hcoe]; exact hV q).contMDiff using 1
    exact funext fun q ↦ Subtype.ext (congrFun hcoe q).symm
  have hφg (q : L) : ∃ h : f q ∈ W, φ.symm (g q) = ⟨f q, h⟩ := by
    obtain ⟨h, hq⟩ := hφ0 q
    exact ⟨h, φ.symm_apply_eq.2 (Subtype.ext hq.symm)⟩
  have hfg : (Subtype.val : W → M) ∘ (φ.symm ∘ g) = f := by
    ext q
    obtain ⟨h, hq⟩ := hφg q
    simp [hq]
  refine ⟨V, W, φ.symm, fun q ↦ ⟨hV q, ?_, fun v ↦ ?_⟩, ?_⟩
  · obtain ⟨h, hq⟩ := hφg q
    exact congrArg Subtype.val hq
  · -- `f = φ⁻¹ ∘ ζ` on `L`, so the chain rule gives the differential.
    rw [← hfg, TauCeti.Manifold.mfderiv_subtype_val_comp_apply, mfderiv_comp_apply q
      (φ.symm.contMDiff.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
      ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := g)]
    -- By the definition of `g`: `g q = ⟨ζ q, _⟩`, so `Subtype.val ∘ g` is `ζ`.
    rfl
  · exact SmoothForm.mpullback_symm_eq_of_mpullback_eq hφσ

/-- **The Lagrangian neighbourhood theorem, for the form `dλ`.** Let `f : L → M` be a smooth
Lagrangian embedding into a second countable Hausdorff manifold without boundary with a symplectic
form `σ`. Then there are open sets `U` of the cotangent bundle `T^*L` and `V ⊆ M` and a
diffeomorphism `ι : U ≃ V` that is a Weinstein chart of `f` for `σ`
(`SymplecticGeometry.CotangentBundle.IsWeinsteinChart`): it is a symplectomorphism from the
restriction of `-TauCeti.CotangentBundle.symplecticForm`, which is `dλ` for the Liouville form
`λ`, to that of `σ`, and for every `q`, the zero covector at `q` lies in `U` and `ι` maps it to
`f q`. -/
theorem IsLagrangianMap.exists_symplectomorphism_cotangent_neg {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {f : SmoothEmbedding J I ∞ L M}
    (hf : hσ.isNondegenerate.IsLagrangianMap J f) :
    ∃ (U : Opens (CotangentBundle J L)) (V : Opens M)
      (ι : U ≃ₘ⟮J.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V),
      SymplecticGeometry.CotangentBundle.IsWeinsteinChart σ f ι := by
  obtain ⟨U, V, ψ, hψ0, hψσ⟩ := hf.exists_symplectomorphism_cotangent hσ
  -- The fibrewise negation `N` of `T^*L`, which fixes the zero section.
  let N := CotangentBundle.fiberNeg J L
  have hN0 (q : L) : N (zeroSection _ _ q) = zeroSection _ _ q := by
    simp [N, zeroSection_def]
  let U' : Opens (CotangentBundle J L) := ⟨N ⁻¹' U, U.isOpen.preimage N.continuous⟩
  let N' : U' ≃ₘ⟮J.prod 𝓘(ℝ, EL →L[ℝ] ℝ), J.prod 𝓘(ℝ, EL →L[ℝ] ℝ)⟯ U :=
    N.subtype fun _ ↦ Iff.rfl
  have hψ : SymplecticGeometry.CotangentBundle.AgreesOnZeroSection f ψ :=
    ⟨fun q ↦ (hψ0 q).imp fun _ h ↦ h.1⟩
  refine ⟨U', V, N'.trans ψ, hψ.subtype_trans (a := id) (fun _ ↦ Iff.rfl) hN0, ?_⟩
  exact ((isSymplectomorphism_iff_mpullback_eq.2
    (CotangentBundle.mpullback_fiberNeg_symplecticForm (I := J) (M := L))).subtype
    fun _ ↦ Iff.rfl).trans (isSymplectomorphism_iff_mpullback_eq.2 hψσ) (by simp)

end TauCeti.SmoothTwoForm.IsNondegenerate

end
