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
* `TauCeti.MorseOrientation.sublevelCellEquiv_apply`,
  `TauCeti.MorseOrientation.sublevelCellEquiv_symm_apply` and
  `TauCeti.MorseOrientation.sublevelCellEquiv_symm_single`: `sublevelCellEquiv` and its inverse
  computed with any choice of band data, and its basis vectors.
* `…IsMorseSmale.sublevelChainComplexIsoSignedMorseComplex_hom_f_apply` and `…_inv_f_apply`: the
  components of the isomorphism with the integral Morse complex of `𝔬`.

The degree `0` needs no separate treatment: its band is `f⁻¹[-1/2, 1/2]`, and its lower sublevel
is empty.

Milnor (§7) compares the chain complex of the sublevels with a complex built from intersection
numbers of attaching and belt spheres, and Banyaga and Hurtubise compare it with the Morse complex;
here the comparison is with Tau Ceti's signed trajectory counts, which changes the sign
conventions, as explained in the module docstring of
`SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.MorseBoundary`. The isomorphisms are
assembled from their components with `HomologicalComplex.Hom.isoOfComponents`, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso` is.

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

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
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

/-- `TauCeti.MorseOrientation.sublevelCellEquiv` may be computed with any choice `D` of a width
and of restrictions of the normalized Morse charts for the band of degree `n`: it is the cell basis
`TauCeti.MorseOrientation.bandCellEquiv` of `D`, followed by the identification of the critical
points of index `n` on the level `n` with all those of index `n`. -/
theorem sublevelCellEquiv_apply (n : ℕ)
    (D : 𝔬.BandCellChoice ((((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) n)
    (x : (sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ))).X n) :
    sublevelCellEquiv 𝔬 hf hself n x =
      Finsupp.domLCongr (M := ℤ) (R := ℤ) (Equiv.subtypeSubtypeEquivSubtype
          (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = n)
          (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = n)
          fun {x} hx ↦ by rw [hself x x.property, hx])
        (bandCellEquiv D n (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
          (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself n) hf
          (ConcreteCategory.hom (eqToHom (filteredSpaceChainComplex_X
            (ModuleCat.of ℤ (ULift.{u} ℤ))
            (monotone_setOfPred_le_intCast_add_half f) n)) x)) := by
  rw [sublevelCellEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    bandCellEquiv_eq _ _ _ _ D, Iso.toLinearEquiv_apply, eqToIso.hom]

/-- The inverse of `TauCeti.MorseOrientation.sublevelCellEquiv`, computed with any choice `D` for
the band of degree `n`: the inverse of the cell basis `TauCeti.MorseOrientation.bandCellEquiv`
of `D`, after the identification of the critical points of index `n` with those of index `n` on
the level `n`. -/
theorem sublevelCellEquiv_symm_apply (n : ℕ)
    (D : 𝔬.BandCellChoice ((((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) n)
    (y : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    (sublevelCellEquiv 𝔬 hf hself n).symm y =
      ConcreteCategory.hom (eqToHom (filteredSpaceChainComplex_X (ModuleCat.of ℤ (ULift.{u} ℤ))
          (monotone_setOfPred_le_intCast_add_half f) n).symm)
        ((bandCellEquiv D n (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
          (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself n) hf).symm
          ((Finsupp.domLCongr (M := ℤ) (R := ℤ) (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = n)
            (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = n)
            fun {x} hx ↦ by rw [hself x x.property, hx])).symm y)) := by
  rw [LinearEquiv.symm_apply_eq, sublevelCellEquiv_apply 𝔬 hf hself n D,
    ← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The basis vector of a critical point in the sublevel complex.** The inverse of
`TauCeti.MorseOrientation.sublevelCellEquiv` sends `Finsupp.single p 1` to the sign of `𝔬` at `p`
times the class of the cell of `p` (`TauCeti.MorseOrientation.bandCellClass`), for any choice `D`
for the band of degree `n`. -/
theorem sublevelCellEquiv_symm_single (n : ℕ)
    (D : 𝔬.BandCellChoice ((((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (((n : ℤ) : ℝ) + 1 / 2) n)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (sublevelCellEquiv 𝔬 hf hself n).symm (Finsupp.single p 1) =
      ConcreteCategory.hom (eqToHom (filteredSpaceChainComplex_X (ModuleCat.of ℤ (ULift.{u} ℤ))
          (monotone_setOfPred_le_intCast_add_half f) n).symm)
        (((𝔬.normalizedSign p.val : ℤˣ) : ℤ) •
          bandCellClass D n hf.contMDiff (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
            (apply_eq_of_apply_eq_manifoldMorseIndex_intCast hself n)
            ⟨⟨p.val, by rw [hself _ p.val.property, p.property]⟩, p.property⟩) := by
  rw [sublevelCellEquiv_symm_apply 𝔬 hf hself n D, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, bandCellEquiv_symm_single]
  rfl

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
  -- The bands of degrees `n` and `n + 1`, and the band of the triple between `n + 1/2` and
  -- `(n + 1) + 1/2`, written with the lower cut value of degree `n`.
  obtain ⟨Dn⟩ := MorseOrientation.BandCellChoice.nonempty (𝔬 := 𝔬)
    (a := (((n : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (b := ((n : ℤ) : ℝ) + 1 / 2) (c := (n : ℝ)) hf
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨Dn₁⟩ := MorseOrientation.BandCellChoice.nonempty (𝔬 := 𝔬)
    (a := ((((n + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1 / 2) (b := (((n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2)
    (c := ((n + 1 : ℕ) : ℝ)) hf (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨D⟩ := MorseOrientation.BandCellChoice.nonempty (𝔬 := 𝔬)
    (a := ((n : ℤ) : ℝ) + 1 / 2) (b := (((n + 1 : ℕ) : ℤ) : ℝ) + 1 / 2)
    (c := ((n + 1 : ℕ) : ℝ)) hf (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    (by push_cast; linarith) (by push_cast; linarith)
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
  rw [MorseOrientation.sublevelCellEquiv_symm_apply 𝔬 hf hself (n + 1) Dn₁,
    MorseOrientation.sublevelCellEquiv_apply 𝔬 hf hself n Dn, sublevelChainComplex_d]
  simp only [ConcreteCategory.comp_apply]
  rw [← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl]
  rw [← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl]
  simp only [ConcreteCategory.id_apply, eqToIso.hom]
  rw [((MorseOrientation.bandCellEquiv D (n + 1) _ hcrit hf).eq_symm_apply).2
    (MorseOrientation.bandCellEquiv_eqToHom_apply hf (by push_cast; ring) (n + 1) Dn₁ D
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
(`sublevelChainComplexIsoSignedMorseComplex_hom_f_apply`). -/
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
@[simp]
theorem sublevelChainComplexIsoSignedMorseComplex_hom_f_apply
    [DecidablePred (· ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet
      𝔬)] (n : ℕ)
    (c : (sublevelChainComplex f (a := fun j : ℤ ↦ (j : ℝ) + 1 / 2)
        (Int.cast_mono.add_const (1 / 2 : ℝ)) (ModuleCat.of ℤ (ULift.{u} ℤ))).X n) :
    (h.sublevelChainComplexIsoSignedMorseComplex hf 𝔬 hself).hom.f n c =
      Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet 𝔬}
        (MorseOrientation.sublevelCellEquiv 𝔬 hf hself n c) := by
  rw [sublevelChainComplexIsoSignedMorseComplex, Iso.trans_hom, HomologicalComplex.comp_f,
    CategoryTheory.comp_apply, sublevelChainComplexIsoSignedMorseComplexReverse_hom_f_apply]
  -- The terms of `signedMorseComplex` are the free modules only by definition, so the component
  -- of `signedMorseComplexIso` is applied to the chain `sublevelCellEquiv 𝔬 hf hself n c`.
  exact signedMorseComplexIso_hom_f_apply h n _

/-- In degree `n`, the inverse isomorphism of the integral Morse complex of `𝔬` with the sublevel
complex negates the coefficients of the critical points where `𝔬.reverse {p | Odd (ind p / 2)}`
and `𝔬` differ, and then applies the inverse of the cell basis
`TauCeti.MorseOrientation.sublevelCellEquiv`. -/
@[simp]
theorem sublevelChainComplexIsoSignedMorseComplex_inv_f_apply
    [DecidablePred (· ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet
      𝔬)] (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    (h.sublevelChainComplexIsoSignedMorseComplex hf 𝔬 hself).inv.f n c =
      (MorseOrientation.sublevelCellEquiv 𝔬 hf hself n).symm
        (Finsupp.signReversal ℤ
          {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
            ↑p ∈ (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}).reversalSet 𝔬}
          c) := by
  rw [sublevelChainComplexIsoSignedMorseComplex, Iso.trans_inv, HomologicalComplex.comp_f]
  -- The terms of `signedMorseComplex` are the free modules only by definition, so `c` is read as a
  -- chain of the Morse complex of `𝔬` to apply the components one after the other.
  refine (CategoryTheory.comp_apply (X := (h.signedMorseComplex 𝔬 hf ℤ).X n) _ _ c).trans ?_
  exact (sublevelChainComplexIsoSignedMorseComplexReverse_inv_f_apply h hf 𝔬 hself n _).trans
    (congrArg _ (signedMorseComplexIso_inv_f_apply h n c))

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti

end
