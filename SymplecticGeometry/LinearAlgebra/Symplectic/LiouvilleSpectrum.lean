/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import SymplecticGeometry.LinearAlgebra.Eigenspace.SpectralSubspace
import SymplecticGeometry.LinearAlgebra.Eigenspace.Hyperbolic
import TauCeti.Algebra.Lie.SkewAdjoint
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

* `TauCeti.SymplecticForm.sub_half_smul_one_mem_skewAdjointLieSubalgebra_iff`: `A - ½ • 1`
  lies in the symplectic Lie algebra of `ω` if and only if `ω (A u) v + ω u (A v) = ω u v`.
* `TauCeti.SymplecticForm.isAdjointPair_one_sub`: `A` and `1 - A` are adjoint for `ω`; so, by
  `TauCeti.SymplecticForm.toMatrix_restrict_eq_one_sub_transpose`, if bases of two `A`-invariant
  subspaces are dual for `ω`, the matrices of `A` on them are `C` and `1 - Cᵀ`.
* `TauCeti.SymplecticForm.apply_eq_zero_of_mem_spectralSubspace`: `ω` vanishes between the
  spectral subspaces of `A` for `S` and `T` when no `λ ∈ S`, `μ ∈ T` have `λ + μ = 1`; for real
  generalized eigenvalues, `TauCeti.SymplecticForm.apply_eq_zero_of_mem_maxGenEigenspace`.
* `TauCeti.SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace`: for `S` stable under
  conjugation, `ω` pairs the spectral subspaces for `S` and `1 - S` nondegenerately.
* `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_re_neg`,
  `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_one_lt_re`,
  `TauCeti.SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace_re_neg`: the spectral
  subspaces for real part `< 0` and `> 1` are isotropic and paired nondegenerately by `ω`;
  `TauCeti.SymplecticForm.isIsotropic_spectralSubspace_re_nonpos`: the one for real part `≤ 0`
  is isotropic too;
  `TauCeti.SymplecticForm.isSymplectic_spectralSubspace_re_mem_Ioo`: the one for real part in
  `(0, 1)` is symplectic, and
  `TauCeti.SymplecticForm.spectralSubspace_re_mem_Ioo_le_orthogonal`: it is `ω`-orthogonal to the
  other two.
* `TauCeti.SymplecticForm.IsSymplectomorphism.conj_sub_smul_one_mem_skewAdjointLieSubalgebra`:
  conjugation by a linear symplectomorphism carries linear Liouville fields to linear Liouville
  fields.
* `TauCeti.SymplecticForm.spectralSubspace_re_eq_one_eq_bot` and
  `TauCeti.SymplecticForm.isInternal_spectralSubspace_re`: if `A` has no eigenvalue on the
  imaginary axis, it has none of real part `1`, and the three spectral subspaces form an internal
  direct sum.
* `TauCeti.SymplecticForm.hyperbolicLiouvilleEnds ω k`: for finite-dimensional `V`, the
  endomorphisms `A` with `A - ½ • 1` in the symplectic Lie algebra of `ω`, no eigenvalue on the
  imaginary axis, and a spectral subspace of dimension `k` for real part `< 0`;
  `TauCeti.SymplecticForm.IsSymplectomorphism.conj_mem_hyperbolicLiouvilleEnds_iff`: conjugation
  by a linear symplectomorphism maps this set for one form onto the set for the other, and
  `TauCeti.SymplecticForm.two_mul_le_finrank_of_mem_hyperbolicLiouvilleEnds`: the set is empty
  unless `2 * k ≤ dim V`.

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

variable {ω} in
/-- `A - ½ • 1` lies in the symplectic Lie algebra of `ω` if and only if
`ω (A u) v + ω u (A v) = ω u v` for all `u`, `v`. -/
theorem sub_half_smul_one_mem_skewAdjointLieSubalgebra_iff :
    A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm ↔
      ∀ u v, ω (A u) v + ω u (A v) = ω u v := by
  rw [← LieSubalgebra.mem_toSubmodule, skewAdjointLieSubalgebra_toSubmodule,
    LinearMap.mem_skewAdjointSubmodule]
  refine ⟨fun hA u v => ?_, fun hA u v => ?_⟩
  · have h := hA u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      map_neg, Pi.neg_apply, smul_eq_mul] at h
    linarith
  · have h := hA u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      map_neg, Pi.neg_apply, smul_eq_mul]
    linarith

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then `A` and `1 - A` are adjoint
for `ω`. -/
theorem isAdjointPair_one_sub (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    LinearMap.IsAdjointPair ω.toBilinForm ω.toBilinForm A ⇑(1 - A) := by
  intro x y
  have h := sub_half_smul_one_mem_skewAdjointLieSubalgebra_iff.1 hA x y
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub]
  linarith

variable {ω}

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, `N` and `P` are `A`-invariant
subspaces, and bases `e` of `N` and `f` of `P` satisfy `ω (eᵢ) (fⱼ) = δᵢⱼ`, then the matrix of `A`
on `P` in `f` is `1 - Cᵀ`, where `C` is the matrix of `A` on `N` in `e`. -/
theorem toMatrix_restrict_eq_one_sub_transpose
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {N P : Submodule ℝ V}
    (hN : ∀ v ∈ N, A v ∈ N) (hP : ∀ v ∈ P, A v ∈ P)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ N) (f : Module.Basis ι ℝ P)
    (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0) :
    LinearMap.toMatrix f f (A.restrict hP) = 1 - (LinearMap.toMatrix e e (A.restrict hN))ᵀ := by
  set B := ω.toBilinForm.domRestrict₁₂ N P
  have hB : LinearMap.toMatrix₂ e f B = 1 := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, Matrix.one_apply]
    exact hef i j
  have h : B.compl₁₂ (A.restrict hN) LinearMap.id =
      B.compl₁₂ LinearMap.id (1 - A.restrict hP : Module.End ℝ P) :=
    LinearMap.ext₂ fun v w => isAdjointPair_one_sub ω hA v w
  have h' := congrArg (LinearMap.toMatrix₂ e f) h
  rw [LinearMap.toMatrix₂_compl₁₂ (b₁ := e) (b₂ := f), LinearMap.toMatrix₂_compl₁₂ (b₁ := e)
    (b₂ := f), hB, LinearMap.toMatrix_id, LinearMap.toMatrix_id, map_sub, LinearMap.toMatrix_one]
    at h'
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  simpa using h'

/-- If `A - ½ • 1` lies in the symplectic Lie algebra of `ω`, then `ω` vanishes between the
spectral subspaces of `A` for `S` and for `T` when no `λ ∈ S` and `μ ∈ T` have `λ + μ = 1`. -/
theorem apply_eq_zero_of_mem_spectralSubspace
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {S T : Set ℂ}
    (hST : ∀ z ∈ S, 1 - z ∉ T) {v w : V} (hv : v ∈ A.spectralSubspace S)
    (hw : w ∈ A.spectralSubspace T) : ω v w = 0 :=
  (isAdjointPair_one_sub ω hA).apply_eq_zero_of_mem_spectralSubspace_of_one_sub hST hv hw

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
for the closed left half-plane is isotropic. It is the sum of the spectral subspaces for real
part `< 0` and `= 0`, the stable and centre spaces of `A`. -/
theorem isIsotropic_spectralSubspace_re_nonpos
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    ω.IsIsotropic (A.spectralSubspace {z | z.re ≤ 0}) :=
  isIsotropic_iff.2 fun _ hv _ hw => apply_eq_zero_of_mem_spectralSubspace hA
    (fun z (hz : z.re ≤ 0) (h : (1 - z).re ≤ 0) => by simp at h; linarith) hv hw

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

/-- A linear symplectomorphism `Φ` from `ω` to `ω'` carries each endomorphism `A` with
`A - c • 1` in the symplectic Lie algebra of `ω` to an endomorphism `Φ ∘ A ∘ Φ⁻¹` with
`Φ ∘ A ∘ Φ⁻¹ - c • 1` in that of `ω'`. For `c = ½` these are the linear Liouville fields. -/
theorem IsSymplectomorphism.conj_sub_smul_one_mem_skewAdjointLieSubalgebra {W : Type*}
    [AddCommGroup W] [Module ℝ W] {ω' : SymplecticForm W} {Φ : V ≃ₗ[ℝ] W}
    (hΦ : ω.IsSymplectomorphism ω' Φ) {c : ℝ}
    (hA : A - c • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) :
    Φ.conj A - c • 1 ∈ skewAdjointLieSubalgebra ω'.toBilinForm := by
  have he : ω'.toBilinForm.compl₁₂ (Φ : V →ₗ[ℝ] W) Φ = ω.toBilinForm :=
    LinearMap.ext₂ fun v w => hΦ.apply v w
  have h := ((skewAdjointLieSubalgebraEquiv _ Φ) ⟨_, he ▸ hA⟩).property
  rwa [skewAdjointLieSubalgebraEquiv_apply, LinearEquiv.lieConj_apply, map_sub, map_smul,
    Module.End.one_eq_id, LinearEquiv.conj_id, ← Module.End.one_eq_id] at h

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

section HyperbolicLiouville

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω' : SymplecticForm W}

variable (ω) in
/-- The hyperbolic linear Liouville fields of index `k` of a finite-dimensional `(V, ω)`: the
endomorphisms `A` of `V` with `A - ½ • 1` in the symplectic Lie algebra of `ω`, with no eigenvalue
on the imaginary axis (no `v, w`, not both zero, with `A v = -b • w` and `A w = b • v`), and whose
spectral subspace for real part `< 0` has dimension `k`. -/
@[nolint unusedArguments]
def hyperbolicLiouvilleEnds [FiniteDimensional ℝ V] (k : ℕ) : Set (Module.End ℝ V) :=
  {A | A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm ∧
    (∀ (b : ℝ) (v w : V), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
    Module.finrank ℝ (A.spectralSubspace {z | z.re < 0}) = k}

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Membership in `hyperbolicLiouvilleEnds ω k`, unfolded. -/
theorem mem_hyperbolicLiouvilleEnds_iff {k : ℕ} :
    A ∈ ω.hyperbolicLiouvilleEnds k ↔
      A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm ∧
      (∀ (b : ℝ) (v w : V), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) ∧
      Module.finrank ℝ (A.spectralSubspace {z | z.re < 0}) = k :=
  Iff.rfl

/-- A hyperbolic linear Liouville field of index `k` of `ω` has `2 * k ≤ dim V`: its spectral
subspace for real part `< 0` is isotropic. -/
theorem two_mul_le_finrank_of_mem_hyperbolicLiouvilleEnds {k : ℕ}
    (hA : A ∈ ω.hyperbolicLiouvilleEnds k) : 2 * k ≤ Module.finrank ℝ V := by
  obtain ⟨hskew, -, hk⟩ := mem_hyperbolicLiouvilleEnds_iff.1 hA
  exact hk ▸ (isIsotropic_spectralSubspace_re_neg hskew).two_mul_finrank_le

/-- Conjugation by a linear symplectomorphism `Φ` from `ω` to `ω'` carries a hyperbolic linear
Liouville field of index `k` of `ω` to one of `ω'`. -/
theorem IsSymplectomorphism.conj_mem_hyperbolicLiouvilleEnds {Φ : V ≃ₗ[ℝ] W}
    (hΦ : ω.IsSymplectomorphism ω' Φ) {k : ℕ} (hA : A ∈ ω.hyperbolicLiouvilleEnds k) :
    Φ.conj A ∈ ω'.hyperbolicLiouvilleEnds k := by
  obtain ⟨hskew, hhyp, hk⟩ := mem_hyperbolicLiouvilleEnds_iff.1 hA
  exact mem_hyperbolicLiouvilleEnds_iff.2
    ⟨hΦ.conj_sub_smul_one_mem_skewAdjointLieSubalgebra hskew,
    Φ.eq_zero_of_conj_apply_eq_neg_smul_of_conj_apply_eq_smul hhyp,
    by rw [Module.End.spectralSubspace_conj, LinearEquiv.finrank_map_eq, hk]⟩

/-- Conjugation by a linear symplectomorphism `Φ` from `ω` to `ω'` maps the hyperbolic linear
Liouville fields of index `k` of `ω` onto those of `ω'`: `Φ ∘ A ∘ Φ⁻¹` is one for `ω'` if and
only if `A` is one for `ω`. -/
theorem IsSymplectomorphism.conj_mem_hyperbolicLiouvilleEnds_iff {Φ : V ≃ₗ[ℝ] W}
    (hΦ : ω.IsSymplectomorphism ω' Φ) {k : ℕ} :
    Φ.conj A ∈ ω'.hyperbolicLiouvilleEnds k ↔ A ∈ ω.hyperbolicLiouvilleEnds k :=
  ⟨fun h => Φ.conj_symm_conj A ▸ hΦ.symm.conj_mem_hyperbolicLiouvilleEnds h,
    hΦ.conj_mem_hyperbolicLiouvilleEnds⟩

end HyperbolicLiouville

end TauCeti.SymplecticForm
