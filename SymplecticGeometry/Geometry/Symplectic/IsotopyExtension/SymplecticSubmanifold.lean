/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Velocity
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import SymplecticGeometry.Geometry.Symplectic.Flux.CompactSupport
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.Family
import SymplecticGeometry.Geometry.Symplectic.Moser.Family
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Submanifold
import SymplecticGeometry.Geometry.Symplectic.IsotopyExtension.Flow
import SymplecticGeometry.Geometry.Manifold.DeRham.FamilyPrimitive
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
import TauCeti.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Geometry.Manifold.IsManifold.SecondCountable

/-!
# Isotopies of symplectic submanifolds

Let `σ` be a closed two-form on a boundaryless manifold `M`, `i : Q → M` an embedding of a
compact boundaryless manifold, and `e` a smooth isotopy of embeddings from `i` along which every
slice `e_t` pulls `σ` back to a nondegenerate form on `Q`. Then a diffeotopy `Ψ` of `Q` can be
chosen so that the isotopy `e'_t = e_t ∘ Ψ_t` has zero velocity form and keeps the pullback of
`σ` fixed: `e'_t^* σ = i^* σ` for every `t`
(`TauCeti.SmoothIsotopy.exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero`). The second
conclusion is the hypothesis of
`TauCeti.SmoothIsotopy.exists_isSymplectic_extension_of_mpullback_eq`
(`IsotopyExtension/Submanifold.lean`) for `e'`.

When `σ` is symplectic, the isotopy `e` is then carried by an ambient Hamiltonian flow: there are
a compactly supported Hamiltonian diffeotopy `Φ` of `M` and a diffeotopy `Ψ` of `Q` with
`Φ_t ∘ i = e_t ∘ Ψ_t` (`TauCeti.SmoothIsotopy.exists_isCompactlySupportedHamiltonian_apply_eq`),
so that `Φ_t` maps `i(Q)` onto `e_t(Q)`
(`TauCeti.SmoothIsotopy.exists_isCompactlySupportedHamiltonian_image_range_eq`). The
reparametrization `Ψ` cannot be dropped: for a Hamiltonian `Φ` the velocity form of
`t ↦ Φ_t ∘ i` is exact, while an isotopy of `Q` can have closed velocity forms that are not exact.

## The proof

1. Isotopy extension at every time
   (`TauCeti.SmoothIsotopy.exists_contMDiff_diffeomorph_forall_apply_eq`) gives a jointly smooth
   family `ψ_t` of diffeomorphisms of `M` over all real times with `ψ_t ∘ i = e_t` for
   `t ∈ [0, 1]`. Let `τ` be the pullback of `σ` to `ℝ × Q` by `(t, q) ↦ ψ_t (i q)` and
   `γ = ι_{∂_t} τ`. As `τ` is closed, Cartan's formula gives `∂_t τ_t = dγ_t`
   (`TauCeti.SmoothForm.mpullback_prodMk_mlieDerivForm_eq_mextDeriv_timeInterior`).
   For `t ∈ [0, 1]` the slice `τ_t` is `e_t^* σ`, and `γ_t` is the slice of the velocity form
   of `e` (`TauCeti.SmoothIsotopy.mpullback_prodMk_velocityForm_eq_timeInterior`).
2. Moser's argument along a family
   (`TauCeti.SmoothForm.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv`), with the compact set
   all of `Q`, gives a diffeotopy `Ψ` of `Q` with `Ψ_t^* τ_t = τ_0 = i^* σ` and whose velocity
   `X_t` satisfies `ι_{X_t} τ_t = -γ_t` for `t ∈ [0, 1]`.
3. The slice of the velocity form of `e'` is `Ψ_t^* (γ_t + ι_{X_t} e_t^* σ)`
   (`TauCeti.SmoothIsotopy.mpullback_prodMk_velocityForm_precompDiffeotopy`), which is `0`, and a
   velocity form whose slices vanish is zero (`TauCeti.SmoothIsotopy.velocityForm_eq_zero_iff`).

## The Hamiltonian extension

With `Ψ` as above and `e' = e ∘ Ψ`:

1. The neighbourhood extension
   `TauCeti.SmoothIsotopy.exists_isSymplectic_extension_of_mpullback_eq`
   gives a symplectic isotopy `F` of an open `U ⊇ i(Q)` with `F_t ∘ i = e'_t`.
2. The slices `α_t` of the velocity form of `F` are closed
   (`TauCeti.SmoothIsotopy.IsSymplectic.mextDeriv_mpullback_prodMk_velocityForm`), and by the
   chain rule (`TauCeti.SmoothIsotopy.mpullback_prodMk_velocityForm_of_forall_apply_eq`) their
   pullbacks along `i` are the slices of the velocity form of `e'`, which vanish.
3. The relative Poincaré lemma near `i(Q)`
   (`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`) gives one open `V` with
   `i(Q) ⊆ V ⊆ U` on which every `α_t` is exact, and the primitives can be chosen jointly smooth
   in `t` (`SymplecticGeometry.exists_contMDiff_mextDeriv_eq_of_forall_mem_exactForms`).
4. The restriction of `F` to `V` has exact velocity forms, so on the compact set `i(Q)` it is
   the restriction of a compactly supported Hamiltonian diffeotopy
   (`TauCeti.SmoothIsotopy.exists_hasHamiltonian_forall_apply_eq`).

## Main results

* `TauCeti.SmoothIsotopy.exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero`: a diffeotopy
  of the source that makes the velocity form of the isotopy zero and its pullbacks of `σ`
  constant.
* `TauCeti.SmoothIsotopy.exists_isCompactlySupportedHamiltonian_apply_eq`: an isotopy of a compact
  symplectic submanifold is, after a diffeotopy of the source, the restriction of a compactly
  supported Hamiltonian diffeotopy.
* `TauCeti.SmoothIsotopy.exists_isCompactlySupportedHamiltonian_image_range_eq`: the images of the
  submanifold along the isotopy are its images under a compactly supported Hamiltonian
  diffeotopy.

## Implementation notes

The form on `M` is called `σ` and its pullback to `ℝ × Q` is called `τ`, since `ω` is a token
once the scope `ContDiff` is open.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.2
  (Moser's argument), §3.3 (velocity forms, Theorem 3.3.2) and Exercise 3.4.20.
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures], §6.2.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothIsotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q] [CompactSpace Q]

/-- **A diffeotopy of the source that makes the velocity form zero.** Let `σ` be a closed
two-form on a finite-dimensional, Hausdorff, σ-compact, boundaryless manifold `M`, let
`i : Q → M` be an embedding of a compact boundaryless manifold, and let `e` be a smooth isotopy
of embeddings from `i` whose slices `e_t` pull `σ` back to nondegenerate forms on `Q`. Then there
is a diffeotopy `Ψ` of `Q` such that the isotopy `(t, q) ↦ e (t, Ψ (t, q))` has zero velocity
form for `σ`, and each of its slices pulls `σ` back to `i^* σ`. -/
theorem exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsClosed) (i : SmoothEmbedding J I ∞ Q M)
    {f₁ : C^∞⟮J, Q; I, M⟯} (e : SmoothIsotopy i.toContMDiffMap f₁)
    (he : ∀ t, SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ)) :
    ∃ Ψ : Diffeotopy J ∞ Q, (e.precompDiffeotopy Ψ).velocityForm σ = 0 ∧
      ∀ t, TauCeti.mpullback J I (fun q ↦ e (t, Ψ (t, q))) σ.val =
        TauCeti.mpullback J I i σ.val := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨Diffeotopy.refl J ∞ Q, SmoothBundleForm.ext_eval₁ fun p ↦ isEmptyElim p.2,
      fun t ↦ funext fun q ↦ isEmptyElim q⟩
  -- The model of `Q` is finite-dimensional, since `i` is an immersion into `M`.
  have : FiniteDimensional ℝ E' := finiteDimensional_of_injective_mfderiv
    (i.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary Q))
  have : T2Space Q := i.isEmbedding.t2Space
  obtain ⟨ψ, hψ, -, -, -, -, hψe⟩ :=
    e.exists_contMDiff_diffeomorph_forall_apply_eq (isCompact_univ (X := Q))
  set A : ℝ × Q → M := fun p ↦ ψ p.1 (i p.2)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ A :=
    hψ.comp (contMDiff_fst.prodMk (i.contMDiff.comp contMDiff_snd))
  have hAe (p : unitInterval × Q) : e p = A (p.1, p.2) := (hψe p.1 p.2 (mem_univ _)).symm
  set τ := SmoothForm.mpullback A hA σ
  have hτ : τ.IsClosed := hσ.mpullback A hA
  have hslice (t : unitInterval) :
      SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) τ =
        SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_mpullback_iff]
    congr 1
    funext q
    simp [A, hAe, SmoothIsotopy.timeSlice_apply]
  obtain ⟨Ψ, -, -, U, -, hU, hX, hΨ⟩ := τ.exists_diffeotopy_mpullback_apply_eq_of_timeDeriv
    (fun t _ ↦ hτ.mpullback _ _) τ.timeInterior isCompact_univ (Eventually.of_forall fun p ↦ by
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv]
      exact congrFun
        (SmoothForm.mpullback_prodMk_mlieDerivForm_eq_mextDeriv_timeInterior hτ p.1) p.2)
    (fun t ht x _ ↦ by rw [hslice ⟨t, ht⟩]; exact (he _).nondegenerate_bilinFormAt x)
  have hUt (t : unitInterval) (x : Q) : ((t : ℝ), x) ∈ U := hU ⟨t.property, mem_univ x⟩
  refine ⟨Ψ, (velocityForm_eq_zero_iff σ _).2 fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [mpullback_prodMk_velocityForm_precompDiffeotopy,
      mpullback_prodMk_velocityForm_eq_timeInterior σ e hA hAe t, ← hslice t]
    have hι : SmoothForm.interiorProduct (Ψ.smoothVelocity t)
        (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) τ) =
        -SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id)
          τ.timeInterior :=
      Subtype.ext (funext fun x ↦ by
        rw [SmoothForm.coe_interiorProduct, Diffeotopy.coe_smoothVelocity, hX t x (hUt t x)]
        exact (SmoothBundleForm.neg_apply _ x).symm)
    rw [hι, add_neg_cancel, map_zero]
  · -- `Ψ_t^* e_t^* σ = Ψ_t^* τ_t = τ_0 = i^* σ`.
    have h₀ : SmoothForm.mpullback (e.timeSlice 0) (e.timeSlice 0).contMDiff σ =
        SmoothForm.mpullback i i.contMDiff σ := by
      rw [SmoothForm.mpullback_eq_mpullback_iff]
      congr 1
      funext q
      simp [SmoothIsotopy.timeSlice_apply, SmoothIsotopy.apply_zero]
    have h : SmoothForm.mpullback (Ψ.timeSlice t) (Ψ.timeSlice t).contMDiff
        (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ) =
        SmoothForm.mpullback i i.contMDiff σ := by
      refine Subtype.ext (funext fun x ↦ ?_)
      rw [← hslice t, hΨ t x fun s _ ↦ hUt s _, ← h₀, ← hslice 0, Set.Icc.coe_zero]
    have hf : (fun q ↦ e (t, Ψ (t, q))) = ⇑(e.timeSlice t) ∘ ⇑(Ψ.timeSlice t) :=
      funext fun q ↦ by simp [SmoothIsotopy.timeSlice_apply, Diffeotopy.timeSlice_apply]
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_mpullback_iff] at h
    rw [hf]
    exact h

/-- **An isotopy of a compact symplectic submanifold followed by a Hamiltonian isotopy.** Let `σ`
be a symplectic form on a finite-dimensional, Hausdorff, σ-compact, boundaryless manifold `M`, let
`i : Q → M` be an embedding of a compact boundaryless manifold, and let `e` be a smooth isotopy of
embeddings from `i` whose slices `e_t` pull `σ` back to nondegenerate forms on `Q`. Then there are
a compactly supported Hamiltonian diffeotopy `Φ` of `M` and a diffeotopy `Ψ` of `Q` with
`Φ_t (i q) = e_t (Ψ_t q)` for every `t` and every `q`. -/
theorem exists_isCompactlySupportedHamiltonian_apply_eq [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (i : SmoothEmbedding J I ∞ Q M)
    {f₁ : C^∞⟮J, Q; I, M⟯} (e : SmoothIsotopy i.toContMDiffMap f₁)
    (he : ∀ t, SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ)) :
    ∃ (Φ : Diffeotopy I ∞ M) (Ψ : Diffeotopy J ∞ Q), Φ.IsCompactlySupportedHamiltonian σ ∧
      ∀ t q, Φ (t, i q) = e (t, Ψ (t, q)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨Diffeotopy.refl I ∞ M, Diffeotopy.refl J ∞ Q,
      Diffeotopy.isCompactlySupportedHamiltonian_refl, fun _ q ↦ isEmptyElim q⟩
  -- The model of `Q` is finite-dimensional, since `i` is an immersion into `M`.
  have : FiniteDimensional ℝ E' := finiteDimensional_of_injective_mfderiv
    (i.isImmersion.mfderiv_injective (by simp) (Classical.arbitrary Q))
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have := I.secondCountableTopology_of_sigmaCompact M
  -- Step 1: the isotopy `e' = e ∘ Ψ` with zero velocity form, and its symplectic extension `F`.
  obtain ⟨Ψ, hΨ0, hΨσ⟩ :=
    exists_diffeotopy_velocityForm_precompDiffeotopy_eq_zero hσ.isClosed i e he
  set e' := e.precompDiffeotopy Ψ
  obtain ⟨U, hU, g₀, g₁, hg₀, F, hF, hFe⟩ := exists_isSymplectic_extension_of_mpullback_eq hσ i e'
    fun t ↦ by simpa only [e', precompDiffeotopy_apply] using hΨσ t
  -- Step 2: the slices `α_t` of the velocity form of `F` are closed and vanish along `i`.
  set j := i.codRestrict U fun q ↦ hU ⟨q, rfl⟩
  have hj (q : Q) : j q = ⟨i q, hU ⟨q, rfl⟩⟩ := Subtype.ext (i.val_codRestrict_apply U _ q)
  set α : unitInterval → SmoothForm I U ℝ 1 := fun t ↦
    SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) (F.velocityForm σ)
  have hαcl (t : unitInterval) : mextDeriv (α t).val = 0 :=
    hF.mextDeriv_mpullback_prodMk_velocityForm hσ.isClosed t
  have hαj (t : unitInterval) : SmoothForm.mpullback j j.contMDiff (α t) = 0 := by
    refine SmoothBundleForm.ext_eval₁ fun q v ↦ ?_
    have h := mpullback_prodMk_velocityForm_of_forall_apply_eq σ F e' (χ := fun p ↦ j p.2)
      (t := t) (x := q)
      (fun p ↦ by rw [hj, hFe]) ((j.contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)) v
    -- The time derivative of `(s, q) ↦ j q` is zero, so the correction term vanishes.
    have h0 : mfderiv (𝓡∂ 1) I (fun _ : unitInterval ↦ j q) t 1 = 0 := by
      rw [mfderiv_const, zero_apply]
    rw [h0, map_zero, (σ.val _).map_coord_zero 0 rfl, add_zero, hΨ0, map_zero] at h
    rw [SmoothForm.mpullback_apply_one, SmoothBundleForm.zero_apply]
    exact h.symm
  -- Step 3: on a neighbourhood `V ⊆ U` of `i(Q)`, every `α_t` is exact, with a jointly smooth
  -- primitive `h`.
  obtain ⟨W, -, hjW, hW⟩ := j.exists_isSmoothForm_relative_primitive (F := ℝ) isOpen_univ
    (subset_univ _)
  set V : Opens M := Opens.imageVal W
  have hVU : V ≤ U := Opens.imageVal_le W
  have hiV (q : Q) : i q ∈ V :=
    Opens.mem_imageVal.2 ⟨hU ⟨q, rfl⟩, by rw [← hj]; exact hjW ⟨q, rfl⟩⟩
  have hex (t : unitInterval) : SmoothForm.mpullback (Opens.inclusion hVU)
      (contMDiff_inclusion hVU) (α t) ∈ exactForms I V 1 := by
    obtain ⟨β, hβ, hdβ, -⟩ := hW (k := 0) (r := ⊤) le_top (α t).isSmoothForm (hαcl t)
      (by rw [← SmoothForm.coe_mpullback _ j.contMDiff, hαj t, ZeroMemClass.coe_zero])
    set D := Opens.diffeomorphImageVal (I := I) (n := ∞) W
    refine (exactForms_succ (I := I) (M := V) 0).symm ▸
      ⟨SmoothForm.mpullback D.symm D.symm.contMDiff ⟨β, hβ.mem_smoothBundleForms⟩, ?_⟩
    rw [SmoothForm.mextDerivₗ_mpullback]
    have hβ' : mextDerivₗ I 0 ⟨β, hβ.mem_smoothBundleForms⟩ =
        SmoothForm.mpullback Subtype.val contMDiff_subtypeVal (α t) :=
      Subtype.ext (by rw [mextDerivₗ_apply, SmoothForm.coe_mpullback]; exact hdβ)
    have hD : Subtype.val ∘ ⇑D.symm = Opens.inclusion hVU :=
      Opens.subtypeVal_comp_diffeomorphImageVal_symm W
    rw [hβ', SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_mpullback_iff, hD]
  obtain ⟨h, hh, hdh⟩ := SymplecticGeometry.exists_contMDiff_mextDeriv_eq_of_forall_mem_exactForms
    ((SymplecticGeometry.isSmoothFamily_mpullback_prodMk (F.velocityForm σ)).mpullback _
      (contMDiff_inclusion hVU)) hex
  -- Step 4: the extension by a Hamiltonian flow of the restriction of `F` to `V`.
  set k : Q → V := fun q ↦ ⟨i q, hiV q⟩
  have hk : Continuous k := i.contMDiff.continuous.subtype_mk _
  obtain ⟨Φ, -, -, -, hΦ, -, -, -, hΦk⟩ := (F.restrict hVU).exists_hasHamiltonian_forall_apply_eq
    hσ rfl (isCompact_range hk) hh fun t ↦ by
      rw [mpullback_prodMk_velocityForm_restrict, hdh t]
  refine ⟨Φ, Ψ, hΦ, fun t q ↦ ?_⟩
  have := hΦk t (k q) ⟨q, rfl⟩
  have h1 : g₀.comp (SmoothEmbedding.inclusion hVU).toContMDiffMap (k q) = i q := by
    rw [ContMDiffMap.comp_apply, hg₀]
    simp [k]
  have h2 : Opens.inclusion hVU (k q) = ⟨i q, hU ⟨q, rfl⟩⟩ := Set.inclusion_mk (i q) (hiV q)
  rw [h1, restrict_apply, h2, hFe, precompDiffeotopy_apply] at this
  exact this

/-- **A Hamiltonian isotopy carrying a compact symplectic submanifold along an isotopy.** Let `σ`
be a symplectic form on a finite-dimensional, Hausdorff, σ-compact, boundaryless manifold `M`, let
`i : Q → M` be an embedding of a compact boundaryless manifold, and let `e` be a smooth isotopy of
embeddings from `i` whose slices `e_t` pull `σ` back to nondegenerate forms on `Q`. Then there is
a compactly supported Hamiltonian diffeotopy `Φ` of `M` with `Φ_t (i(Q)) = e_t(Q)` for every
`t`. -/
theorem exists_isCompactlySupportedHamiltonian_image_range_eq [SigmaCompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (i : SmoothEmbedding J I ∞ Q M)
    {f₁ : C^∞⟮J, Q; I, M⟯} (e : SmoothIsotopy i.toContMDiffMap f₁)
    (he : ∀ t, SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (e.timeSlice t) (e.timeSlice t).contMDiff σ)) :
    ∃ Φ : Diffeotopy I ∞ M, Φ.IsCompactlySupportedHamiltonian σ ∧
      ∀ t, Φ.timeSlice t '' range i = range (e.timeSlice t) := by
  obtain ⟨Φ, Ψ, hΦ, hΦΨ⟩ := exists_isCompactlySupportedHamiltonian_apply_eq hσ i e he
  refine ⟨Φ, hΦ, fun t ↦ ?_⟩
  have h : ⇑(Φ.timeSlice t) ∘ i = ⇑(e.timeSlice t) ∘ ⇑(Ψ.timeSlice t) := funext fun q ↦ by
    rw [Function.comp_apply, Function.comp_apply, Diffeotopy.timeSlice_apply,
      Diffeotopy.timeSlice_apply, SmoothIsotopy.timeSlice_apply, hΦΨ]
  rw [← range_comp, h]
  exact (Ψ.timeSlice t).surjective.range_comp _

end TauCeti.SmoothIsotopy
