/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.LiouvilleSpectrum
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Matrix
public import Mathlib.Algebra.Lie.Classical
import SymplecticGeometry.LinearAlgebra.Symplectic.Darboux
public import TauCeti.Geometry.Symplectic.Restrict
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# A symplectic basis adapted to the spectral splitting of a linear Liouville field

Let `(V, ω)` be a finite-dimensional real symplectic vector space and `A` a hyperbolic linear
Liouville field: `A - ½ • 1` lies in the symplectic Lie algebra of `ω` and `A` has no eigenvalue
on the imaginary axis. By `TauCeti.SymplecticForm.isInternal_spectralSubspace_re`, `V` splits
into the spectral subspaces `N`, `W`, `P` of `A` for real part `< 0`, in `(0, 1)` and `> 1`; the
first and the last are isotropic and paired by `ω`, and the middle one is symplectic and
`ω`-orthogonal to both. Let `k = dim N` and `2 m = dim W`.

This file chooses a basis `eᵢ` of `N`, the `ω`-dual basis `fᵢ` of `P` (`ω (eᵢ) (fⱼ) = δᵢⱼ`, by
Tau Ceti's `LinearMap.leftDualBasis` for the pairing of `P` with `N` by `ω`), and a Darboux basis
of `W` (`SymplecticGeometry.exists_isSymplectomorphism_stdForm`). Read in the standard model
`StdSpace (Fin k ⊕ Fin m)`, with the `eᵢ` on the `x₁`-axes, the `fᵢ` on the `y₁`-axes and the
Darboux basis on `(x₂, y₂)`, the form `ω` becomes `stdForm` and `A` becomes the block matrix
`Matrix.symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`: the block on `P` is
`1 - Cᵀ` because `A` and `1 - A` are adjoint for `ω`
(`TauCeti.SymplecticForm.toMatrix_restrict_eq_one_sub_transpose`).

## Main results

* `SymplecticGeometry.exists_isSymplectomorphism_stdForm_sum_apply`: if `V` is spanned by
  `N`, `W` and `P`, a basis of `N` and a basis of `P` satisfy the Darboux relations, and `W` is
  symplectic and `ω`-orthogonal to `N` and `P`, then these bases and a Darboux map of `W` give a
  linear symplectomorphism from the standard model onto `V`.
* `SymplecticGeometry.exists_isSymplectomorphism_conj_eq_symplecticSum`: the block form. There is
  a linear symplectomorphism `Φ : StdSpace (Fin k ⊕ Fin m) ≃ V` from `stdForm` to `ω` with
  `Φ⁻¹ A Φ` the map of `symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`, where all
  eigenvalues of `C` have negative real part and `B ∈ sp` has all eigenvalues of real part in
  `(-½, ½)`.
* `SymplecticGeometry.exists_mem_symplecticGroup_inv_mul_mul_eq_symplecticSum`: the same for a
  real matrix `M` whose map on `StdSpace (Fin k ⊕ Fin m)` is such a field of `stdForm`, with the
  conjugating matrix in `Matrix.symplecticGroup` (`mem_symplecticGroup_iff_isSymplectomorphism`).
  The middle part has dimension `2 m` because the dimensions add up to `2 (k + m)`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12.
-/

public section

open Module Matrix TauCeti

-- `sp(V, ω)` is a Lie subalgebra of `Module.End ℝ V` for the commutator bracket.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymplecticGeometry

section Splitting

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- A linear symplectomorphism from the standard model built from a splitting. Let `N`, `W`, `P`
span `V`, let `e` be a basis of `N` and `f` a basis of `P` with `ω (eᵢ) (eⱼ) = ω (fᵢ) (fⱼ) = 0`
and `ω (eᵢ) (fⱼ) = δᵢⱼ`, let `W` be symplectic and `ω`-orthogonal to `N` and `P`, and let
`φ : StdSpace ι ≃ W` be a linear symplectomorphism. Then the map from `StdSpace (κ ⊕ ι)` that
sends the coordinates `(x, y)` indexed by `κ` to `∑ᵢ (xᵢ eᵢ + yᵢ fᵢ)` and the coordinate pairs
indexed by `ι` through `φ` is a linear symplectomorphism from `stdForm` onto `(V, ω)`. -/
theorem exists_isSymplectomorphism_stdForm_sum_apply {N W P : Submodule ℝ V} (e : Basis κ ℝ N)
    (f : Basis κ ℝ P) (hee : ∀ i j, ω (e i) (e j) = 0) (hff : ∀ i j, ω (f i) (f j) = 0)
    (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0)
    (hW : (ω.toBilinForm.restrict W).Nondegenerate) {φ : StdSpace ι ≃ₗ[ℝ] W}
    (hφ : (stdForm ι).IsSymplectomorphism (ω.restrict W hW) φ) (hWN : W ≤ ω.orthogonal N)
    (hWP : W ≤ ω.orthogonal P) (hsup : N ⊔ W ⊔ P = ⊤) :
    ∃ Φ : StdSpace (κ ⊕ ι) ≃ₗ[ℝ] V, (stdForm (κ ⊕ ι)).IsSymplectomorphism ω Φ ∧
      ∀ z, Φ z = (e.equivFun.symm (StdSpace.sumEquiv κ ι z).1.x : V) +
        f.equivFun.symm (StdSpace.sumEquiv κ ι z).1.y + φ (StdSpace.sumEquiv κ ι z).2 := by
  have heW (i : κ) {w : V} (hw : w ∈ W) : ω (e i) w = 0 :=
    SymplecticForm.mem_orthogonal_iff.1 (hWN hw) _ (e i).property
  have hfW (i : κ) {w : V} (hw : w ∈ W) : ω (f i) w = 0 :=
    SymplecticForm.mem_orthogonal_iff.1 (hWP hw) _ (f i).property
  have hWe (i : κ) {w : V} (hw : w ∈ W) : ω w (e i) = 0 := by
    rw [← ω.neg_eq, heW i hw, neg_zero]
  have hWf (i : κ) {w : V} (hw : w ∈ W) : ω w (f i) = 0 := by
    rw [← ω.neg_eq, hfW i hw, neg_zero]
  have hφ' (a b : StdSpace ι) : stdForm ι a b = ω (φ a) (φ b) := by
    rw [← hφ.apply a b, SymplecticForm.restrict_apply]
  let Ψ₁ : StdSpace κ →ₗ[ℝ] V :=
    N.subtype ∘ₗ e.equivFun.symm.toLinearMap ∘ₗ StdSpace.x +
      P.subtype ∘ₗ f.equivFun.symm.toLinearMap ∘ₗ StdSpace.y
  have hΨ₁ (a : StdSpace κ) : Ψ₁ a = ∑ i, (a.x i • (e i : V) + a.y i • (f i : V)) := by
    simp [Ψ₁, Basis.equivFun_symm_apply, Finset.sum_add_distrib]
  let Ψ₂ : StdSpace ι →ₗ[ℝ] V := W.subtype ∘ₗ φ.toLinearMap
  let Ψ : StdSpace (κ ⊕ ι) →ₗ[ℝ] V :=
    Ψ₁.coprod Ψ₂ ∘ₗ (StdSpace.sumEquiv κ ι).toLinearEquiv.toLinearMap
  have hΨ (z : StdSpace (κ ⊕ ι)) :
      Ψ z = Ψ₁ (StdSpace.sumEquiv _ _ z).fst + Ψ₂ (StdSpace.sumEquiv _ _ z).snd := by
    simp only [Ψ, LinearMap.comp_apply, LinearMap.coprod_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  have hΨ₁₁ (a a' : StdSpace κ) : ω (Ψ₁ a) (Ψ₁ a') = stdForm κ a a' := by
    rw [hΨ₁, hΨ₁]
    exact (ω.isAlt.apply_sum_smul_add_smul_sum_smul_add_smul hee hff hef _ _ _ _).trans
      (stdForm_apply _ _).symm
  have hΨ₁₂ (a : StdSpace κ) (b : StdSpace ι) : ω (Ψ₁ a) (Ψ₂ b) = 0 := by
    simp [hΨ₁, map_sum, heW _ (φ b).property, hfW _ (φ b).property, Ψ₂]
  have hΨ₂₁ (a : StdSpace κ) (b : StdSpace ι) : ω (Ψ₂ b) (Ψ₁ a) = 0 := by
    simp [hΨ₁, map_sum, hWe _ (φ b).property, hWf _ (φ b).property, Ψ₂]
  have hΨform (z w : StdSpace (κ ⊕ ι)) : ω (Ψ z) (Ψ w) = stdForm _ z w := by
    rw [← (isSymplectomorphism_sumEquiv (ι := κ) (κ := ι)).apply z w,
      SymplecticForm.prod_apply, hΨ, hΨ]
    simp only [map_add, LinearMap.add_apply, hΨ₁₁, hΨ₁₂, hΨ₂₁, hφ']
    simp [Ψ₂]
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact (stdForm _).separatingLeft z fun w => (hΨform z w).symm.trans (by rw [hz]; simp)
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsup]
    refine sup_le (sup_le (fun v hv => ?_) (fun v hv => ?_)) (fun v hv => ?_)
    · refine ⟨(StdSpace.sumEquiv _ _).symm
        ((StdSpace.equivProd _).symm (e.equivFun ⟨v, hv⟩, 0), 0), ?_⟩
      simp [hΨ, Ψ₁, Ψ₂]
    · refine ⟨(StdSpace.sumEquiv _ _).symm (0, φ.symm ⟨v, hv⟩), ?_⟩
      simp [hΨ, Ψ₂]
    · refine ⟨(StdSpace.sumEquiv _ _).symm
        ((StdSpace.equivProd _).symm (0, f.equivFun ⟨v, hv⟩), 0), ?_⟩
      simp [hΨ, Ψ₁, Ψ₂]
  let Φ := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  have hΦ (z : StdSpace (κ ⊕ ι)) : Φ z = Ψ z := LinearEquiv.ofBijective_apply _ _
  refine ⟨Φ, SymplecticForm.isSymplectomorphism_iff.2 fun z w => by rw [hΦ, hΦ, hΨform],
    fun z => ?_⟩
  rw [hΦ, hΨ]
  simp [Ψ₁, Ψ₂]

end Splitting

section BlockForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {A : Module.End ℝ V}

omit [FiniteDimensional ℝ V] in
/-- The middle block: if `φ` is a Darboux map of the spectral subspace `W` of `A` for real part in
`(0, 1)`, and `D` is the matrix of `φ⁻¹ ∘ A ∘ φ`, then `D - ½ • 1` lies in `sp` and all its
eigenvalues have real part in `(-½, ½)`. -/
private theorem sub_mem_sp_and_spectralSubspace_eq_top
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm) {m : ℕ}
    (hW : (ω.toBilinForm.restrict (A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1})).Nondegenerate)
    {φ : StdSpace (Fin m) ≃ₗ[ℝ] A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1}}
    (hφ : (stdForm (Fin m)).IsSymplectomorphism (ω.restrict _ hW) φ)
    {D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hD : toEuclideanLin D =
      φ.symm.conj (A.restrict fun _ => Module.End.apply_mem_spectralSubspace)) :
    D - (1 / 2 : ℝ) • 1 ∈ LieAlgebra.Symplectic.sp (Fin m) ℝ ∧
      Module.End.spectralSubspace (toLin' (D - (1 / 2 : ℝ) • 1))
        {z | z.re ∈ Set.Ioo (-1 / 2) (1 / 2)} = ⊤ := by
  have hφ' (a b : StdSpace (Fin m)) : stdForm (Fin m) a b = ω (φ a) (φ b) := by
    rw [← hφ.apply a b, SymplecticForm.restrict_apply]
  refine ⟨?_, ?_⟩
  · rw [mem_sp_iff_forall_stdForm]
    intro v w
    have hB : toEuclideanLin (D - (1 / 2 : ℝ) • 1) =
        φ.symm.conj (A.restrict fun _ => Module.End.apply_mem_spectralSubspace) -
          (1 / 2 : ℝ) • LinearMap.id := by
      rw [map_sub, map_smul, hD, toLpLin_one]
    have hskew := (LinearMap.mem_skewAdjointSubmodule _).1 hA (φ v : V) (φ w : V)
    rw [hB]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      Pi.neg_apply, one_apply_eq_self, map_neg, hφ', LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearMap.coe_restrict_apply,
      smul_eq_mul, Submodule.coe_sub, Submodule.coe_smul] at hskew ⊢
    linarith
  · have h₁ : toLin' (D - (1 / 2 : ℝ) • 1) = (1 : ℝ) • toLin' D + (-1 / 2 : ℝ) • 1 := by
      rw [map_sub, map_smul, toLin'_one, one_smul, Module.End.one_eq_id]
      module
    have h₂ : (fun z : ℂ => ((1 : ℝ) : ℂ) * z + ((-1 / 2 : ℝ) : ℂ)) ⁻¹'
        {z | z.re ∈ Set.Ioo (-1 / 2) (1 / 2)} = {z | z.re ∈ Set.Ioo 0 1} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, Complex.add_re,
        Complex.ofReal_one, one_mul, Complex.ofReal_re]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have h₃ : toLin' D = (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin m → ℝ)).conj (toEuclideanLin D) := by
      ext v
      simp [LinearEquiv.conj_apply_apply]
    rw [h₁, Module.End.spectralSubspace_smul_add_smul_one _ one_ne_zero, h₂, h₃,
      Module.End.spectralSubspace_conj, hD, Module.End.spectralSubspace_conj,
      Module.End.spectralSubspace_restrict_spectralSubspace]
    simp

/-- The block form of a hyperbolic linear Liouville field. Let `A - ½ • 1` lie in the symplectic
Lie algebra of `ω`, let `A` have no eigenvalue on the imaginary axis, and let its spectral
subspaces for real part `< 0` and in `(0, 1)` have dimensions `k` and `2 m`. Then there are a
linear symplectomorphism `Φ : StdSpace (Fin k ⊕ Fin m) ≃ V` from `stdForm` to `ω`, a `k × k`
matrix `C` all of whose eigenvalues have negative real part, and `B ∈ sp(2m)` all of whose
eigenvalues have real part in `(-½, ½)`, such that `Φ⁻¹ ∘ A ∘ Φ` is the map of the block matrix
`symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`: `C` on the `x`-coordinates
indexed by `Fin k`, `1 - Cᵀ` on the `y`-coordinates indexed by `Fin k`, and `(1 / 2) • 1 + B` on
the coordinate pairs indexed by `Fin m`. -/
theorem exists_isSymplectomorphism_conj_eq_symplecticSum
    (hA : A - (1 / 2 : ℝ) • 1 ∈ skewAdjointLieSubalgebra ω.toBilinForm)
    (hhyp : ∀ (b : ℝ) (v w : V), A v = -b • w → A w = b • v → v = 0 ∧ w = 0) {k m : ℕ}
    (hk : finrank ℝ (A.spectralSubspace {z | z.re < 0}) = k)
    (hm : finrank ℝ (A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1}) = 2 * m) :
    ∃ (Φ : StdSpace (Fin k ⊕ Fin m) ≃ₗ[ℝ] V) (C : Matrix (Fin k) (Fin k) ℝ)
      (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      (stdForm (Fin k ⊕ Fin m)).IsSymplectomorphism ω Φ ∧
      Module.End.spectralSubspace (toLin' C) {z | z.re < 0} = ⊤ ∧
      B ∈ LieAlgebra.Symplectic.sp (Fin m) ℝ ∧
      Module.End.spectralSubspace (toLin' B) {z | z.re ∈ Set.Ioo (-1 / 2) (1 / 2)} = ⊤ ∧
      Φ.symm.conj A =
        toEuclideanLin (symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2 : ℝ) • 1 + B)) := by
  classical
  set N := A.spectralSubspace {z | z.re < 0}
  set W := A.spectralSubspace {z | z.re ∈ Set.Ioo 0 1}
  set P := A.spectralSubspace {z | 1 < z.re}
  /- A basis `e` of `N` and its `ω`-dual basis `f` of `P`. -/
  let e : Basis (Fin k) ℝ N := Module.finBasisOfFinrankEq ℝ N hk
  have hNP := SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace_re_neg hA
  have : (ω.toBilinForm.domRestrict₁₂ N P).IsPerfPair := LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hNP.1))
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingRight_iff_flip_ker_eq_bot.1 hNP.2))
  let f : Basis (Fin k) ℝ P := (ω.toBilinForm.domRestrict₁₂ N P).flip.leftDualBasis e
  have hef (i j : Fin k) : ω (e i) (f j) = if i = j then 1 else 0 := by
    simpa [LinearMap.domRestrict₁₂_apply] using
      (ω.toBilinForm.domRestrict₁₂ N P).flip.apply_leftDualBasis e j i
  /- A Darboux basis of the middle part, and the map from the standard model. -/
  have hWs := SymplecticForm.isSymplectic_spectralSubspace_re_mem_Ioo hA
  obtain ⟨φ, hφ⟩ := exists_isSymplectomorphism_stdForm (ι := Fin m)
    (ω.restrict W hWs.nondegenerate_restrict) (by rw [hm, Fintype.card_fin])
  have hWo := SymplecticForm.spectralSubspace_re_mem_Ioo_le_orthogonal hA
  have hsup : N ⊔ W ⊔ P = ⊤ := by
    refine eq_top_iff.2 ((SymplecticForm.isInternal_spectralSubspace_re hA
      hhyp).submodule_iSup_eq_top.symm.le.trans (iSup_le fun i => ?_))
    fin_cases i
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  obtain ⟨Φ, hΦ, hΦapply⟩ := exists_isSymplectomorphism_stdForm_sum_apply e f
    (fun i j => SymplecticForm.isIsotropic_iff.1
      (SymplecticForm.isIsotropic_spectralSubspace_re_neg hA) _ (e i).property _ (e j).property)
    (fun i j => SymplecticForm.isIsotropic_iff.1
      (SymplecticForm.isIsotropic_spectralSubspace_one_lt_re hA) _ (f i).property _ (f j).property)
    hef hWs.nondegenerate_restrict hφ (hWo.trans inf_le_left) (hWo.trans inf_le_right) hsup
  /- The matrices. -/
  let A₁ : Module.End ℝ N := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let A₂ : Module.End ℝ W := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let A₃ : Module.End ℝ P := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let C := LinearMap.toMatrix e e A₁
  let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := toEuclideanLin.symm (φ.symm.conj A₂)
  have hD : toEuclideanLin D = φ.symm.conj A₂ := LinearEquiv.apply_symm_apply _ _
  obtain ⟨hBsp, hBspec⟩ :=
    sub_mem_sp_and_spectralSubspace_eq_top hA hWs.nondegenerate_restrict hφ hD
  have hC₃ : LinearMap.toMatrix f f A₃ = 1 - Cᵀ :=
    SymplecticForm.toMatrix_restrict_eq_one_sub_transpose hA
      (fun _ ↦ Module.End.apply_mem_spectralSubspace)
      (fun _ ↦ Module.End.apply_mem_spectralSubspace) e f hef
  refine ⟨Φ, C, D - (1 / 2 : ℝ) • 1, hΦ,
    (Module.End.spectralSubspace_toLin'_toMatrix_eq_top_iff e A₁ _).2
      (Module.End.spectralSubspace_restrict_spectralSubspace A _), hBsp, hBspec,
    LinearMap.ext fun z => ?_⟩
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
  have h₁ := LinearMap.congr_fun (LinearMap.equivFun_symm_comp_toLin'_toMatrix e e A₁)
  have h₃ := LinearMap.congr_fun (LinearMap.equivFun_symm_comp_toLin'_toMatrix f f A₃)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, toLin'_apply] at h₁ h₃
  simp only [hΦapply, StdSpace.sumEquiv_toEuclideanLin_symplecticSum, add_sub_cancel, hD,
    StdSpace.x_toEuclideanLin_fromBlocks, StdSpace.y_toEuclideanLin_fromBlocks, ← hC₃, map_add]
  -- `C` is a local definition, unfolded to match `h₁`.
  rw [show C = LinearMap.toMatrix e e A₁ from rfl]
  simp [h₁, h₃, A₁, A₂, A₃, LinearEquiv.conj_apply_apply]

/-- **Block form of a hyperbolic linear Liouville matrix.** Let `M` be a real matrix indexed by
`(Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)` whose map on `StdSpace (Fin k ⊕ Fin m)` is a hyperbolic linear
Liouville field of `stdForm`: `toEuclideanLin M - ½ • 1` lies in the symplectic Lie algebra of
`stdForm` and `toEuclideanLin M` has no eigenvalue on the imaginary axis. If its spectral subspace
for real part `< 0` has dimension `k`, then there are `S ∈ Matrix.symplecticGroup`, a `k × k`
matrix `C` all of whose eigenvalues have negative real part, and `B ∈ sp(2m)` all of whose
eigenvalues have real part in `(-½, ½)`, such that `S⁻¹ * M * S` is the block matrix
`symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`. -/
theorem exists_mem_symplecticGroup_inv_mul_mul_eq_symplecticSum {k m : ℕ}
    {M : Matrix ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m)) ℝ}
    (hM : toEuclideanLin M - (1 / 2 : ℝ) • 1 ∈
      skewAdjointLieSubalgebra (stdForm (Fin k ⊕ Fin m)).toBilinForm)
    (hhyp : ∀ (b : ℝ) (v w : StdSpace (Fin k ⊕ Fin m)),
      toEuclideanLin M v = -b • w → toEuclideanLin M w = b • v → v = 0 ∧ w = 0)
    (hk : finrank ℝ (Module.End.spectralSubspace (toEuclideanLin M) {z | z.re < 0}) = k) :
    ∃ S ∈ symplecticGroup (Fin k ⊕ Fin m) ℝ, ∃ (C : Matrix (Fin k) (Fin k) ℝ)
      (B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ),
      Module.End.spectralSubspace (toLin' C) {z | z.re < 0} = ⊤ ∧
      B ∈ LieAlgebra.Symplectic.sp (Fin m) ℝ ∧
      Module.End.spectralSubspace (toLin' B) {z | z.re ∈ Set.Ioo (-1 / 2) (1 / 2)} = ⊤ ∧
      S⁻¹ * M * S = symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2 : ℝ) • 1 + B) := by
  obtain ⟨m', hm'⟩ := (SymplecticForm.isSymplectic_spectralSubspace_re_mem_Ioo hM).even_finrank
  obtain ⟨Φ, C, B, hΦ, hC, hB, hBspec, hconj⟩ :=
    exists_isSymplectomorphism_conj_eq_symplecticSum hM hhyp hk (m := m') (by omega)
  /- The middle part has dimension `2 m`, by the dimension count `2 (k + m') = 2 (k + m)`. -/
  obtain rfl : m' = m := by
    have := Φ.finrank_eq
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at this
    omega
  set S := toEuclideanLin.symm Φ.toLinearMap
  have hSinv : S⁻¹ = toEuclideanLin.symm Φ.symm.toLinearMap :=
    inv_eq_right_inv <| toEuclideanLin.injective <| by simp [S]
  refine ⟨S, (mem_symplecticGroup_iff_isSymplectomorphism Φ).2 hΦ, C, B, hC, hB, hBspec,
    toEuclideanLin.injective ?_⟩
  rw [← hconj, hSinv]
  exact LinearMap.ext fun z => by simp [S, LinearEquiv.conj_apply_apply]

end BlockForm

end SymplecticGeometry
