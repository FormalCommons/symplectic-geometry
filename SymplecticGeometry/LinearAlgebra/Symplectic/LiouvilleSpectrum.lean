/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ToLin
import SymplecticGeometry.LinearAlgebra.Eigenspace.Hyperbolic
import SymplecticGeometry.LinearAlgebra.SesquilinearForm.SpectralSubspace

/-!
# The spectral splitting of a linear Liouville field

Let `(V, ω)` be a real symplectic vector space. A linear Liouville field is an
endomorphism `A` with `A - ½ • 1` in the symplectic Lie algebra of `ω`, that is
`ω (A v) w = ω v ((1 - A) w)`: the flow of `A` expands `ω` by the factor `eᵗ`. The form `ω`
pairs the generalized eigenvectors of `A` for eigenvalues `λ` and `μ` to zero unless
`λ + μ = 1`. This file draws the consequences for the spectral subspaces
`Module.End.spectralSubspace` of `A` for the real parts `< 0`, in `(0, 1)` and `> 1`.

## Main results

* `TauCeti.SymplecticForm.isAdjointPair_one_sub`: `A` and `1 - A` are adjoint for `ω`; so, by
  `TauCeti.SymplecticForm.toMatrix_restrict_spectralSubspace_eq_one_sub_transpose`, if bases of two
  spectral subspaces are dual for `ω`, the matrices of `A` on them are `C` and `1 - Cᵀ`.
* `TauCeti.SymplecticForm.apply_eq_zero_of_mem_spectralSubspace`: `ω` vanishes between the
  spectral subspaces of `A` for `S` and `T` when no `λ ∈ S`, `μ ∈ T` have `λ + μ = 1`; for real
  generalized eigenvalues, `TauCeti.SymplecticForm.apply_eq_zero_of_mem_maxGenEigenspace`.
* `TauCeti.SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace`: for `S` stable under
  conjugation, `ω` pairs the spectral subspaces for `S` and `1 - S` nondegenerately.
* `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_re_neg`,
  `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_one_lt_re`,
  `TauCeti.SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace_re_neg`: the spectral
  subspaces for real part `< 0` and `> 1` are isotropic and paired nondegenerately by `ω`;
  `TauCeti.SymplecticForm.isSymplectic_spectralSubspace_re_mem_Ioo`: the one for real part in
  `(0, 1)` is symplectic, and
  `TauCeti.SymplecticForm.spectralSubspace_re_mem_Ioo_le_orthogonal`: it is `ω`-orthogonal to the
  other two.
* `TauCeti.SymplecticForm.spectralSubspace_re_eq_one_eq_bot` and
  `TauCeti.SymplecticForm.isInternal_spectralSubspace_re`: if `A` has no eigenvalue on the
  imaginary axis, it has none of real part `1`, and the three spectral subspaces form an internal
  direct sum.

For a normed space structure on `V` and hyperbolic `A`, the first of the three is the stable
subspace of the continuous map of `A`
(`ContinuousLinearMap.stableSubspace_eq_spectralSubspace_re_neg`, in
`SymplecticGeometry.Analysis.ODE.SpectralSubspace`).

The pairing comes from Tau Ceti's `LinearMap.IsAdjointPair.apply_eq_zero_of_isCoprime` and
follows its use for skew-adjoint maps in `TauCeti.SymplecticForm.isIsotropic_genEigenspace` and
`TauCeti.SymplecticForm.isSymplectic_maxGenEigenspace_aeval`, applied to the adjoint pair
`A`, `1 - A` instead of `A`, `-A`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12.
-/

public section

open Polynomial ComplexConjugate Matrix

-- `sp(V, ω)` is a Lie subalgebra of `Module.End ℝ V` for the commutator bracket, as in Mathlib's
-- `Mathlib.Algebra.Lie.SkewAdjoint`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V) {A : Module.End ℝ V}

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then `A` and `1 - A` are adjoint
for `ω`. -/
theorem isAdjointPair_one_sub (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    LinearMap.IsAdjointPair ω.toBilinForm ω.toBilinForm A ⇑(1 - A) := by
  intro x y
  have h := (LinearMap.mem_skewAdjointSubmodule _).1 hA x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
    map_neg, Pi.neg_apply, smul_eq_mul] at h ⊢
  linarith

variable {ω}

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, `e` is a basis of a spectral subspace
of `A` and `f` is a basis of another with `ω (eᵢ) (fⱼ) = δᵢⱼ`, then the matrix of `A` on the
second in `f` is `1 - Cᵀ`, where `C` is the matrix of `A` on the first in `e`. -/
theorem toMatrix_restrict_spectralSubspace_eq_one_sub_transpose
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {S T : Set ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (A.spectralSubspace S))
    (f : Module.Basis ι ℝ (A.spectralSubspace T))
    (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0) :
    LinearMap.toMatrix f f (A.restrict fun _ ↦ Module.End.apply_mem_spectralSubspace) =
      1 - (LinearMap.toMatrix e e (A.restrict fun _ ↦ Module.End.apply_mem_spectralSubspace))ᵀ := by
  beta_reduce at hef
  have hf (w : A.spectralSubspace T) (i : ι) : f.repr w i = ω (e i) w := by
    conv_rhs => rw [← f.sum_repr w]
    simp [-Module.Basis.sum_repr, map_sum, hef]
  have he (v : A.spectralSubspace S) (j : ι) : e.repr v j = ω v (f j) := by
    conv_rhs => rw [← e.sum_repr v]
    simp [-Module.Basis.sum_repr, map_sum, hef]
  ext i j
  have h := isAdjointPair_one_sub ω hA (e i) (f j)
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub] at h
  rw [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, hf, he, LinearMap.coe_restrict_apply,
    LinearMap.coe_restrict_apply, ← hef]
  linarith

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then `ω` vanishes between the
spectral subspaces of `A` for `S` and for `T` when no `λ ∈ S` and `μ ∈ T` have `λ + μ = 1`. -/
theorem apply_eq_zero_of_mem_spectralSubspace
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {S T : Set ℂ}
    (hST : ∀ z ∈ S, 1 - z ∉ T) {v w : V} (hv : v ∈ A.spectralSubspace S)
    (hw : w ∈ A.spectralSubspace T) : ω v w = 0 := by
  have hw' : w ∈ (1 - A).spectralSubspace ((fun z => 1 - z) ⁻¹' T) := by
    rw [← one_smul ℝ (1 : Module.End ℝ V), Module.End.spectralSubspace_smul_one_sub]
    simpa [Set.preimage_preimage] using hw
  exact (isAdjointPair_one_sub ω hA).apply_eq_zero_of_mem_spectralSubspace
    (Set.disjoint_left.2 hST) hv hw'

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then `ω` vanishes between the
generalized eigenspaces of `A` for real `μ` and `ν` with `μ + ν ≠ 1`. -/
theorem apply_eq_zero_of_mem_maxGenEigenspace
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {μ ν : ℝ}
    (hμν : μ + ν ≠ 1) {v w : V} (hv : v ∈ A.maxGenEigenspace μ) (hw : w ∈ A.maxGenEigenspace ν) :
    ω v w = 0 := by
  refine apply_eq_zero_of_mem_spectralSubspace hA (S := {(μ : ℂ)}) (T := {(ν : ℂ)})
    (fun z hz h => hμν ?_) (Module.End.maxGenEigenspace_le_spectralSubspace rfl hv)
    (Module.End.maxGenEigenspace_le_spectralSubspace rfl hw)
  rw [Set.mem_singleton_iff] at hz h
  subst hz
  exact_mod_cast (by linear_combination -h : (μ : ℂ) + ν = 1)

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, on a finite-dimensional space, and
`S` is stable under complex conjugation, then `ω` pairs the spectral subspace of `A` for `S`
nondegenerately with that for `1 - S`. -/
theorem nondegenerate_domRestrict₁₂_spectralSubspace [FiniteDimensional ℝ V]
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {S : Set ℂ}
    (hS : ∀ z ∈ S, conj z ∈ S) :
    (ω.toBilinForm.domRestrict₁₂ (A.spectralSubspace S)
      (A.spectralSubspace ((fun z => 1 - z) ⁻¹' S))).Nondegenerate := by
  have h := (isAdjointPair_one_sub ω hA).nondegenerate_domRestrict₁₂_spectralSubspace
    ω.nondegenerate hS
  rwa [← one_smul ℝ (1 : Module.End ℝ V), Module.End.spectralSubspace_smul_one_sub,
    Complex.ofReal_one] at h

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then the spectral subspace of `A`
for the open left half-plane is isotropic. -/
theorem isIsotropic_spectralSubspace_re_neg
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.IsIsotropic (A.spectralSubspace {z | z.re < 0}) :=
  isIsotropic_iff.2 fun _ hv _ hw => apply_eq_zero_of_mem_spectralSubspace hA
    (fun z (hz : z.re < 0) (h : (1 - z).re < 0) => by simp at h; linarith) hv hw

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then the spectral subspace of `A`
for the half-plane of real part `> 1` is isotropic. -/
theorem isIsotropic_spectralSubspace_one_lt_re
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.IsIsotropic (A.spectralSubspace {z | 1 < z.re}) :=
  isIsotropic_iff.2 fun _ hv _ hw => apply_eq_zero_of_mem_spectralSubspace hA
    (fun z (hz : 1 < z.re) (h : 1 < (1 - z).re) => by simp at h; linarith) hv hw

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, on a finite-dimensional space, then
`ω` pairs the spectral subspaces of `A` for real part `< 0` and `> 1` nondegenerately. -/
theorem nondegenerate_domRestrict₁₂_spectralSubspace_re_neg [FiniteDimensional ℝ V]
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    (ω.toBilinForm.domRestrict₁₂ (A.spectralSubspace {z | z.re < 0})
      (A.spectralSubspace {z | 1 < z.re})).Nondegenerate := by
  have h := nondegenerate_domRestrict₁₂_spectralSubspace hA (S := {z | z.re < 0}) fun z hz => by
    simpa using hz
  rwa [show (fun z : ℂ => 1 - z) ⁻¹' {z | z.re < 0} = {z | 1 < z.re} by ext; simp] at h

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, on a finite-dimensional space, then
the spectral subspace of `A` for real part in `(0, 1)` is symplectic. -/
theorem isSymplectic_spectralSubspace_re_mem_Ioo [FiniteDimensional ℝ V]
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.IsSymplectic (A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1}) := by
  have h := nondegenerate_domRestrict₁₂_spectralSubspace hA (S := {z | z.re ∈ Set.Ioo 0 1})
    fun z hz => by simpa using hz
  rw [show (fun z : ℂ => 1 - z) ⁻¹' {z | z.re ∈ Set.Ioo 0 1} = {z | z.re ∈ Set.Ioo 0 1} by
    ext; simp; grind] at h
  exact isSymplectic_iff_nondegenerate_restrict.2 h

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then the spectral subspace of `A`
for real part in `(0, 1)` is `ω`-orthogonal to those for real part `< 0` and `> 1`. -/
theorem spectralSubspace_re_mem_Ioo_le_orthogonal
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1} ≤
      ω.orthogonal (A.spectralSubspace {z | z.re < 0}) ⊓
        ω.orthogonal (A.spectralSubspace {z | 1 < z.re}) :=
  le_inf
    (fun _ hw => mem_orthogonal_iff.2 fun _ hv => apply_eq_zero_of_mem_spectralSubspace hA
      (fun z (hz : z.re < 0) (h : (1 - z).re ∈ Set.Ioo 0 1) => by simp at h; linarith) hv hw)
    (fun _ hw => mem_orthogonal_iff.2 fun _ hv => apply_eq_zero_of_mem_spectralSubspace hA
      (fun z (hz : 1 < z.re) (h : (1 - z).re ∈ Set.Ioo 0 1) => by simp at h; linarith) hv hw)

section Hyperbolic

variable [FiniteDimensional ℝ V]

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω` and no pair `v, w`, not both zero,
has `A v = -b • w` and `A w = b • v` (no eigenvalue of `A` on the imaginary axis), then the
spectral subspace of `A` for real part `1` is `⊥`. -/
theorem spectralSubspace_re_eq_one_eq_bot
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hhyp : ∀ (b : ℝ) (v w : V), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) :
    A.spectralSubspace {z | z.re = 1} = ⊥ := by
  have h := nondegenerate_domRestrict₁₂_spectralSubspace hA (S := {z | z.re = 1})
    fun z hz => by simpa using hz
  rw [show (fun z : ℂ => 1 - z) ⁻¹' {z | z.re = 1} = {z | z.re = 0} by ext; simp,
    Module.End.spectralSubspace_re_eq_zero_eq_bot hhyp] at h
  refine eq_bot_iff.2 fun v hv => ?_
  have := h.1 ⟨v, hv⟩ fun w => by
    rw [Subsingleton.elim w 0, map_zero]
  simpa using congrArg Subtype.val this

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω` and no pair `v, w`, not both zero,
has `A v = -b • w` and `A w = b • v` (no eigenvalue of `A` on the imaginary axis), then the
spectral subspaces of `A` for real part `< 0`, in `(0, 1)` and `> 1` form an internal direct
sum. -/
theorem isInternal_spectralSubspace_re
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hhyp : ∀ (b : ℝ) (v w : V), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) :
    DirectSum.IsInternal ![A.spectralSubspace {z | z.re < 0},
      A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1}, A.spectralSubspace {z | 1 < z.re}] := by
  have hN : A.spectralSubspace {z | z.re ≤ 0} = A.spectralSubspace {z | z.re < 0} := by
    rw [← Module.End.spectralSubspace_union_of_eq_bot (S := {z | z.re < 0})
        (fun z hz => by simpa using hz)
        (Module.End.spectralSubspace_re_eq_zero_eq_bot hhyp)]
    congr 1
    ext; simp [le_iff_lt_or_eq]
  have hP : A.spectralSubspace {z | 1 ≤ z.re} = A.spectralSubspace {z | 1 < z.re} := by
    rw [← Module.End.spectralSubspace_union_of_eq_bot (S := {z | 1 < z.re})
        (fun z hz => by simpa using hz)
        (spectralSubspace_re_eq_one_eq_bot hA hhyp)]
    congr 1
    ext; simp [le_iff_lt_or_eq, eq_comm]
  have h := A.isInternal_spectralSubspace
    (S := ![{z | z.re ≤ 0}, {z | z.re ∈ Set.Ioo 0 1}, {z | 1 ≤ z.re}])
    (fun i z hz => by fin_cases i <;> simpa using hz)
    (fun i j hij => Set.disjoint_left.2 fun z h₁ h₂ => by
      fin_cases i <;> fin_cases j <;> simp at hij h₁ h₂ <;> grind)
    (by
      ext z
      simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero]
      simp
      grind)
  convert h using 1
  funext i
  fin_cases i <;> simp [hN, hP]

end Hyperbolic

end TauCeti.SymplecticForm
