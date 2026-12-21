/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.MorseBoundary
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange

/-!
# The sublevel complex of a self-indexing Morse function is its integral Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` whose value at each critical
point is its Morse index, let `X` be a Morse–Smale pseudo-gradient adapted to `f`, and let
`𝔬 : TauCeti.MorseOrientation f X` be orientation data. Cut `M` at the regular values
`j + 1/2`, `j : ℤ`. The sublevel complex `TauCeti.sublevelChainComplex` of this filtration, with
integer coefficients, has `Hₙ(M_{n+1/2}, M_{n-1/2}; ℤ)` in degree `n` and the connecting maps of
the triples of consecutive sublevels as differentials. This file identifies it with the integral
Morse complex of Tau Ceti.

In degree `n`, the oriented cell basis `TauCeti.MorseOrientation.bandCellEquiv` of the band
`f⁻¹[n - 1/2, n + 1/2]` identifies the chain group with the free abelian group on the critical
points of index `n` on the level `n`, which are all the critical points of index `n`
(`TauCeti.MorseOrientation.sublevelCellEquiv`). Under these identifications the differential is
`(-1) ^ n` times the graded integral Morse boundary of `𝔬`
(`TauCeti.MorseOrientation.conj_singularHomologyδ_eq_neg_one_pow_smul_signedMorseBoundaryAt`),
which is the graded boundary of the orientation data `𝔬.reverse {p | Odd (ind p / 2)}`
(`TauCeti.IsAdaptedPseudoGradient.neg_one_pow_smul_signedMorseBoundaryAt`).

## Main definitions

* `TauCeti.MorseOrientation.sublevelCellEquiv`: the identification of the chain group of the
  sublevel complex in degree `n` with the free abelian group on the critical points of index `n`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.sublevelChainComplexIsoSignedMorseComplexReverse`:
  the isomorphism of the sublevel complex with the integral Morse complex of
  `𝔬.reverse {p | Odd (ind p / 2)}`; in each degree it is `sublevelCellEquiv`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.sublevelChainComplexIsoSignedMorseComplex`: the
  isomorphism of the sublevel complex with the integral Morse complex of `𝔬`, the previous one
  followed by Tau Ceti's change of orientation data
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.sublevelCellEquiv_d_symm_apply`: in the cell bases,
  the differential of the sublevel complex is the graded boundary of
  `𝔬.reverse {p | Odd (ind p / 2)}`.
* `TauCeti.MorseOrientation.bandCellEquiv_eqToHom_apply`: the cell basis of a band is compatible
  with the transport along an equality of lower cut values, which matches the chain group in
  degree `n + 1`, cut at `((n + 1) - 1) + 1/2`, with the upper band of the triple in degree `n`.

The degree `0` needs no separate treatment: its band is `f⁻¹[-1/2, 1/2]`, and its lower sublevel
is empty.

Milnor (§7) compares the chain complex of the sublevels with a complex built from intersection
numbers of attaching and belt spheres, and Banyaga and Hurtubise compare it with the Morse complex;
here the comparison is with Tau Ceti's signed trajectory counts, which changes the sign
conventions, as explained in the module docstring of
`SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.MorseBoundary`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Banyaga and D. Hurtubise, *Lectures on Morse homology*][BanyagaHurtubise2004],
  Kluwer, 2004.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- If the value of `f` at each critical point is its Morse index, the only critical value of `f`
in `[(n - 1) + 1/2, n + 1/2]`, with the cut values written as casts of integers, is `n`. -/
theorem apply_eq_of_apply_eq_manifoldMorseIndex_intCast
    (hself : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p = manifoldMorseIndex 𝓘(ℝ, E) f p) (n : ℕ) :
    ∀ x ∈ criticalPoints 𝓘(ℝ, E) f,
      f x ∈ Icc ((((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) → f x = n :=
  fun x hx hfx ↦ apply_eq_of_apply_eq_manifoldMorseIndex hself n x hx
    (by push_cast at hfx ⊢; constructor <;> linarith [hfx.1, hfx.2])

namespace MorseOrientation

variable {𝔬 : MorseOrientation f X} (hf : IsMorse 𝓘(ℝ, E) f)

omit [CompactSpace M] in
/-- **The oriented cell basis does not see how the lower cut value is written.** For two equal
lower cut values `a = a'` of a band and choices `D` and `D'` for the two bands, the transport
from the homology of the first sublevel pair to that of the second, followed by the cell basis of
`D'`, is the cell basis of `D`. -/
theorem bandCellEquiv_eqToHom_apply {a a' b c : ℝ} (h : a = a') (m : ℕ)
    (D : 𝔬.BandCellChoice a b c) (D' : 𝔬.BandCellChoice a' b c)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (hcompact' : IsCompact (f ⁻¹' Icc a' b))
    (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c)
    (hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a' b → f x = c)
    (hP : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m =
      (sublevelPair f (D'.le_sub_ε.trans D'.sub_ε_le)).singularHomology (C := ModuleCat.{u} ℤ)
        (ModuleCat.of ℤ (ULift.{u} ℤ)) m)
    (x : (sublevelPair f (D.le_sub_ε.trans D.sub_ε_le)).singularHomology
        (C := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) m) :
    bandCellEquiv D' m hcompact' hcrit' hf ((eqToHom hP).hom x) =
      bandCellEquiv D m hcompact hcrit hf x := by
  subst h
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, bandCellEquiv_eq]

variable (𝔬)
variable (hself : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p = manifoldMorseIndex 𝓘(ℝ, E) f p)

/-- **The cell basis of the sublevel complex in degree `n`.** For a self-indexing Morse function,
the chain group `Hₙ(M_{n+1/2}, M_{(n-1)+1/2}; ℤ)` of the sublevel complex in degree `n` is
identified with the free abelian group on the critical points of index `n`: the oriented cell basis
`TauCeti.MorseOrientation.bandCellEquiv` of the band (for some choice of widths and charts, on
which it does not depend, `TauCeti.MorseOrientation.bandCellEquiv_eq`), followed by the
identification of the critical points of index `n` on the level `n` with all those of index
`n`. -/
def sublevelCellEquiv (n : ℕ) :
    (sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ))
        (ModuleCat.of ℤ (ULift.{u} ℤ))).X n ≃ₗ[ℤ]
      ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :=
  (eqToIso (filteredSpaceChainComplex_X _ _ n)).toLinearEquiv ≪≫ₗ
  bandCellEquiv
      (Classical.choice (BandCellChoice.nonempty (𝔬 := 𝔬)
        (a := (((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (b := ((n : ℤ) : ℝ) + 1 / 2) (c := (n : ℝ)) hf
        (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
        (by push_cast; linarith) (by push_cast; linarith)))
      n (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
      (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself n) hf ≪≫ₗ
    Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype
      (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = n)
      (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = n)
      fun {x} hx ↦ by rw [hself x x.property, hx])

end MorseOrientation

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X)
  (hself : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p = manifoldMorseIndex 𝓘(ℝ, E) f p)

include h hself in
/-- Under the cell bases `TauCeti.MorseOrientation.sublevelCellEquiv`, the differential of the
sublevel complex from degree `n + 1` to degree `n` is the graded integral Morse boundary of the
orientation data `𝔬.reverse {p | Odd (ind p / 2)}`. -/
theorem sublevelCellEquiv_d_symm_apply (n : ℕ)
    (y : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ ℤ) :
    MorseOrientation.sublevelCellEquiv 𝔬 hf hself n
        ((sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
          (Int.cast_mono.add_const (1 / 2 : ℝ))
          (ModuleCat.of ℤ (ULift.{u} ℤ))).d (n + 1) n
          ((MorseOrientation.sublevelCellEquiv 𝔬 hf hself (n + 1)).symm y)) =
      hX.signedMorseBoundaryAt
        (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}) hf ℤ n y := by
  rw [← neg_one_pow_smul_signedMorseBoundaryAt]
  -- The bands of degrees `n` and `n + 1` used by `sublevelCellEquiv`, and the band of the triple
  -- between `n + 1/2` and `(n + 1) + 1/2`, written with the lower cut value of degree `n`.
  let Dn : 𝔬.BandCellChoice ((((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) (n : ℝ) :=
    Classical.choice (MorseOrientation.BandCellChoice.nonempty hf
      (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
      (by push_cast; linarith) (by push_cast; linarith))
  let D : 𝔬.BandCellChoice (((n : ℤ) : ℝ) + 1 / 2) ((((n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2)
      ((n + 1 : ℕ) : ℝ) :=
    Classical.choice (MorseOrientation.BandCellChoice.nonempty hf
      (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
      (by push_cast; linarith) (by push_cast; linarith))
  have hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f,
      f x ∈ Icc (((n : ℤ) : ℝ) + 1 / 2) ((((n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2) →
        f x = ((n + 1 : ℕ) : ℝ) := fun x hx hfx ↦
    apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself (n + 1) x hx
      (by push_cast at hfx ⊢; constructor <;> linarith [hfx.1, hfx.2])
  have key := LinearMap.congr_fun
    (MorseOrientation.conj_singularHomologyδ_eq_neg_one_pow_smul_signedMorseBoundaryAt
      (m := n) Dn D hf (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself n)
      hcrit (fun x hx hm ↦ by rw [hself x hx, hm])
      (fun x hx hm ↦ by rw [hself x hx, hm]) hX h)
    ((Finsupp.domLCongr (M := ℤ) (R := ℤ) (Equiv.subtypeSubtypeEquivSubtype
      (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = ((n + 1 : ℕ) : ℝ))
      (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = n + 1)
      fun {x} hx ↦ (by rw [hself x x.property, hx]))).symm y)
  simp only [MorseOrientation.sublevelCellEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_symm, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  have hd := filteredSpaceChainComplex_d (ModuleCat.of ℤ (ULift.{u} ℤ)) (Y := TopCat.of M)
    (X := fun j : ℤ ↦ {x | f x ≤ (j : ℝ) + 1 / 2})
    (fun _ _ h ↦ sublevel_mono f (Int.cast_mono.add_const (1 / 2 : ℝ) h)) n
  erw [hd, filteredSpaceChainComplexD_def]
  simp only [Category.assoc, ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl]
  rw [← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl]
  simp only [ConcreteCategory.id_apply, eqToIso.hom]
  rw [((MorseOrientation.bandCellEquiv D (n + 1) _ hcrit hf).eq_symm_apply).2
    (MorseOrientation.bandCellEquiv_eqToHom_apply hf (by push_cast; ring) (n + 1) _ D
      (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
      (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
      (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself (n + 1)) hcrit _ _),
    LinearEquiv.apply_symm_apply]
  refine (congrArg (Finsupp.domLCongr _) key).trans ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, map_zsmul]


/-- **The sublevel complex of a self-indexing Morse function is an integral Morse complex.** Let
`f` be a Morse function on a compact manifold whose value at each critical point is its Morse
index, `X` a Morse–Smale pseudo-gradient adapted to `f` and `𝔬` orientation data. The sublevel
complex of `f` cut at the values `j + 1/2`, with coefficients in `ℤ`, is isomorphic to the integral
Morse complex of the orientation data `𝔬.reverse {p | Odd (ind p / 2)}`, which reverses `𝔬` at the
critical points of index `2` or `3` modulo `4`. In degree `n` the isomorphism is the cell basis
`TauCeti.MorseOrientation.sublevelCellEquiv`
(`sublevelChainComplexIsoSignedMorseComplexReverse_hom_f_apply`). -/
def sublevelChainComplexIsoSignedMorseComplexReverse :
    sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ)) ≅
      h.signedMorseComplex (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)})
        hf ℤ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (MorseOrientation.sublevelCellEquiv 𝔬 hf hself n).toModuleIso) <| by
    rintro _ n rfl
    rw [signedMorseComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    obtain ⟨y, rfl⟩ := (MorseOrientation.sublevelCellEquiv 𝔬 hf hself (n + 1)).symm.surjective c
    -- The terms of `signedMorseComplex` are the free modules only by definition, so the goal is
    -- stated on the underlying chains.
    change hX.signedMorseBoundaryAt _ hf ℤ n (MorseOrientation.sublevelCellEquiv 𝔬 hf hself (n + 1)
        ((MorseOrientation.sublevelCellEquiv 𝔬 hf hself (n + 1)).symm y)) =
      MorseOrientation.sublevelCellEquiv 𝔬 hf hself n
        ((sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
          (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ))).d (n + 1) n
          ((MorseOrientation.sublevelCellEquiv 𝔬 hf hself (n + 1)).symm y))
    rw [LinearEquiv.apply_symm_apply, sublevelCellEquiv_d_symm_apply h hf 𝔬 hself n y]

/-- In degree `n`, the isomorphism of the sublevel complex with the integral Morse complex of
`𝔬.reverse {p | Odd (ind p / 2)}` is the cell basis `TauCeti.MorseOrientation.sublevelCellEquiv`. -/
@[simp]
theorem sublevelChainComplexIsoSignedMorseComplexReverse_hom_f_apply (n : ℕ)
    (c : (sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ))).X n) :
    (h.sublevelChainComplexIsoSignedMorseComplexReverse hf 𝔬 hself).hom.f n c =
      MorseOrientation.sublevelCellEquiv 𝔬 hf hself n c :=
  (rfl)

/-- In degree `n`, the inverse isomorphism of the integral Morse complex of
`𝔬.reverse {p | Odd (ind p / 2)}` with the sublevel complex is the inverse of the cell basis
`TauCeti.MorseOrientation.sublevelCellEquiv`. -/
@[simp]
theorem sublevelChainComplexIsoSignedMorseComplexReverse_inv_f_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    (h.sublevelChainComplexIsoSignedMorseComplexReverse hf 𝔬 hself).inv.f n c =
      (MorseOrientation.sublevelCellEquiv 𝔬 hf hself n).symm c :=
  (rfl)

/-- **The sublevel complex of a self-indexing Morse function is its integral Morse complex.** Under
the hypotheses of `sublevelChainComplexIsoSignedMorseComplexReverse`, the sublevel complex of `f`
cut at the values `j + 1/2`, with coefficients in `ℤ`, is isomorphic to the integral Morse complex
of `𝔬`: the isomorphism with the complex of `𝔬.reverse {p | Odd (ind p / 2)}` followed by
Tau Ceti's change of orientation data
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso`
(`sublevelChainComplexIsoSignedMorseComplex_hom_f`). -/
def sublevelChainComplexIsoSignedMorseComplex
    [DecidablePred (· ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet
      𝔬)] :
    sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ)) ≅
      h.signedMorseComplex 𝔬 hf ℤ :=
  h.sublevelChainComplexIsoSignedMorseComplexReverse hf 𝔬 hself ≪≫
    h.signedMorseComplexIso _ 𝔬 hf ℤ

/-- In degree `n`, the isomorphism of the sublevel complex with the integral Morse complex of `𝔬`
is the cell basis `TauCeti.MorseOrientation.sublevelCellEquiv` followed by the negation of the
coefficients of the critical points where `𝔬.reverse {p | Odd (ind p / 2)}` and `𝔬` differ. -/
theorem sublevelChainComplexIsoSignedMorseComplex_hom_f
    [DecidablePred (· ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet
      𝔬)] (n : ℕ) :
    (h.sublevelChainComplexIsoSignedMorseComplex hf 𝔬 hself).hom.f n =
      (h.sublevelChainComplexIsoSignedMorseComplexReverse hf 𝔬 hself).hom.f n ≫
        (h.signedMorseComplexIso _ 𝔬 hf ℤ).hom.f n := by
  rw [sublevelChainComplexIsoSignedMorseComplex, Iso.trans_hom, HomologicalComplex.comp_f]

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti

end
