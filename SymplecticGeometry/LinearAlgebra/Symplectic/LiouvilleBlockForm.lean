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
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Geometry.Symplectic.Restrict
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Dual.Basis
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
Mathlib's `Module.Basis.dualBasis` and `LinearMap.toPerfPair`), and a Darboux basis of `W`
(`SymplecticGeometry.exists_isSymplectomorphism_stdForm`). Read in the standard model
`StdSpace (Fin k ⊕ Fin m)`, with the `eᵢ` on the `x₁`-axes, the `fᵢ` on the `y₁`-axes and the
Darboux basis on `(x₂, y₂)`, the form `ω` becomes `stdForm` and `A` becomes the block matrix
`Matrix.symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`: the block on `P` is
`1 - Cᵀ` because `A` and `1 - A` are adjoint for `ω`.

## Main results

* `SymplecticGeometry.mem_sp_iff_forall_stdForm`: a matrix lies in `LieAlgebra.Symplectic.sp`
  exactly when its map on `StdSpace ι` is skew for `stdForm`.
* `SymplecticGeometry.toEuclideanLin_fromBlocks_x` and
  `SymplecticGeometry.toEuclideanLin_fromBlocks_y`:
  a block-diagonal matrix acts on the `x`- and `y`-coordinates separately.
* `LinearMap.BilinForm.exists_basis_apply_eq_ite_of_nondegenerate_domRestrict₁₂`: a basis of one
  of two nondegenerately paired submodules has a dual basis of the other.
* `TauCeti.SymplecticForm.apply_sum_smul_add_smul_sum_smul_add_smul`: on the span of vectors with
  the Darboux relations, `ω` is the standard form of the coefficients.
* `SymplecticGeometry.exists_isSymplectomorphism_conj_eq_symplecticSum`: the block form. There is
  a linear symplectomorphism `Φ : StdSpace (Fin k ⊕ Fin m) ≃ V` from `stdForm` to `ω` with
  `Φ⁻¹ A Φ` the map of `symplecticSum (fromBlocks C 0 0 (1 - Cᵀ)) ((1 / 2) • 1 + B)`, where all
  eigenvalues of `C` have negative real part and `B ∈ sp` has all eigenvalues of real part in
  `(-½, ½)`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12.
-/

public section

open Module Matrix TauCeti

-- `sp(V, ω)` is a Lie subalgebra of `Module.End ℝ V` for the commutator bracket.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymplecticGeometry

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix `B` indexed by `ι ⊕ ι` lies in the symplectic Lie algebra
`LieAlgebra.Symplectic.sp ι ℝ` if and only if its map on `StdSpace ι` is skew for the standard
symplectic form: `ω₀(B v, w) = -ω₀(v, B w)`. -/
theorem mem_sp_iff_forall_stdForm {B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} :
    B ∈ LieAlgebra.Symplectic.sp ι ℝ ↔
      ∀ v w, stdForm ι (toEuclideanLin B v) w = -stdForm ι v (toEuclideanLin B w) := by
  have h₁ (v w : StdSpace ι) :
      stdForm ι (toEuclideanLin B v) w = v.ofLp ⬝ᵥ ((Bᵀ * -J ι ℝ) *ᵥ w.ofLp) := by
    have h := stdForm_toEuclideanLin_toEuclideanLin B 1 v w
    rwa [toLpLin_one, LinearMap.id_apply, Matrix.mul_one] at h
  have h₂ (v w : StdSpace ι) :
      -stdForm ι v (toEuclideanLin B w) = v.ofLp ⬝ᵥ ((J ι ℝ * B) *ᵥ w.ofLp) := by
    rw [stdForm_apply_toEuclideanLin, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  simp only [h₁, h₂, LieAlgebra.Symplectic.mem_sp]
  constructor
  · intro h v w
    rw [Matrix.mul_neg, h, neg_neg]
  · intro h
    have h' : Bᵀ * -J ι ℝ = J ι ℝ * B := by
      ext i j
      simpa [Matrix.mulVec_single, dotProduct_single, single_dotProduct] using
        h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [Matrix.mul_neg] at h'
    rw [← h', neg_neg]

/-- The `x`-coordinates of the image of `z` under a block-diagonal matrix `fromBlocks C 0 0 D`
are those of `z` under `C`. -/
@[simp]
theorem toEuclideanLin_fromBlocks_x (C D : Matrix ι ι ℝ) (z : StdSpace ι) :
    StdSpace.x (toEuclideanLin (fromBlocks C 0 0 D) z) = C *ᵥ z.x := by
  funext i
  rw [show z.x = fun j ↦ z (.inl j) from funext (StdSpace.x_apply z)]
  simp [StdSpace.x_apply, fromBlocks_mulVec, Function.comp_def]

/-- The `y`-coordinates of the image of `z` under a block-diagonal matrix `fromBlocks C 0 0 D`
are those of `z` under `D`. -/
@[simp]
theorem toEuclideanLin_fromBlocks_y (C D : Matrix ι ι ℝ) (z : StdSpace ι) :
    StdSpace.y (toEuclideanLin (fromBlocks C 0 0 D) z) = D *ᵥ z.y := by
  funext i
  rw [show z.y = fun j ↦ z (.inr j) from funext (StdSpace.y_apply z)]
  simp [StdSpace.y_apply, fromBlocks_mulVec, Function.comp_def]

end Matrix

/-- If `B` pairs the submodules `N` and `P` nondegenerately, with `N` finite-dimensional, then a
basis `e` of `N` has a `B`-dual basis `f` of `P`: `B (eᵢ) (fⱼ) = δᵢⱼ`. The coordinates of
`w ∈ P` in `f` are then `B (eⱼ) w`, and those of `v ∈ N` in `e` are `B v (fⱼ)`. -/
theorem _root_.LinearMap.BilinForm.exists_basis_apply_eq_ite_of_nondegenerate_domRestrict₁₂
    {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [Finite ι] [DecidableEq ι]
    {B : LinearMap.BilinForm K M} {N P : Submodule K M} [FiniteDimensional K N]
    (h : (B.domRestrict₁₂ N P).Nondegenerate) (e : Basis ι K N) :
    ∃ f : Basis ι K P, (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ w j, f.repr w j = B (e j) w) ∧ ∀ v j, e.repr v j = B v (f j) := by
  let p := B.domRestrict₁₂ N P
  have : p.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 h.1))
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingRight_iff_flip_ker_eq_bot.1 h.2))
  let f : Basis ι K P := e.dualBasis.map p.flip.toPerfPair.symm
  have hf (w : P) (j : ι) : f.repr w j = B (e j) w := by
    simp [f, p, LinearMap.domRestrict₁₂_apply]
  refine ⟨f, fun i j => ?_, hf, fun v j => ?_⟩
  · rw [← hf, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · have h := LinearMap.congr_fun (p.flip.apply_symm_toPerfPair_self (e.dualBasis j)) v
    rw [Basis.dualBasis_apply] at h
    rw [← h, LinearMap.flip_apply, LinearMap.domRestrict₁₂_apply]
    simp [f]

/-- Let `aᵢ`, `bᵢ` be vectors with the Darboux relations `ω(aᵢ, aⱼ) = ω(bᵢ, bⱼ) = 0` and
`ω(aᵢ, bⱼ) = δᵢⱼ`. Then `ω` pairs `∑ᵢ (cᵢ aᵢ + dᵢ bᵢ)` with `∑ᵢ (c'ᵢ aᵢ + d'ᵢ bᵢ)` to
`∑ᵢ (cᵢ d'ᵢ - dᵢ c'ᵢ)`, the standard form of the coefficients. -/
theorem _root_.TauCeti.SymplecticForm.apply_sum_smul_add_smul_sum_smul_add_smul {V κ : Type*}
    [AddCommGroup V] [Module ℝ V] [Fintype κ] [DecidableEq κ] (ω : SymplecticForm V)
    {a b : κ → V} (haa : ∀ i j, ω (a i) (a j) = 0) (hbb : ∀ i j, ω (b i) (b j) = 0)
    (hab : ∀ i j, ω (a i) (b j) = if i = j then 1 else 0) (c d c' d' : κ → ℝ) :
    ω (∑ i, (c i • a i + d i • b i)) (∑ i, (c' i • a i + d' i • b i)) =
      ∑ i, (c i * d' i - d i * c' i) := by
  have hba (i j : κ) : ω (b i) (a j) = -if j = i then 1 else 0 := by
    rw [← hab, ← ω.neg_eq]
  beta_reduce at haa hbb hab hba
  simp only [map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, haa, hbb, hab, hba]
  simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]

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
  obtain ⟨f, hef, hrepr_f, hrepr_e⟩ :=
    LinearMap.BilinForm.exists_basis_apply_eq_ite_of_nondegenerate_domRestrict₁₂
      (SymplecticForm.nondegenerate_domRestrict₁₂_spectralSubspace_re_neg hA) e
  have hee (i j : Fin k) : ω (e i) (e j) = 0 :=
    SymplecticForm.isIsotropic_iff.1 (SymplecticForm.isIsotropic_spectralSubspace_re_neg hA)
      _ (e i).property _ (e j).property
  have hff (i j : Fin k) : ω (f i) (f j) = 0 :=
    SymplecticForm.isIsotropic_iff.1 (SymplecticForm.isIsotropic_spectralSubspace_one_lt_re hA)
      _ (f i).property _ (f j).property
  /- The middle part is `ω`-orthogonal to the other two. -/
  have hWo := SymplecticForm.spectralSubspace_re_mem_Ioo_le_orthogonal hA
  have heW (i : Fin k) {w : V} (hw : w ∈ W) : ω (e i) w = 0 :=
    SymplecticForm.mem_orthogonal_iff.1 (hWo hw).left _ (e i).property
  have hfW (i : Fin k) {w : V} (hw : w ∈ W) : ω (f i) w = 0 :=
    SymplecticForm.mem_orthogonal_iff.1 (hWo hw).right _ (f i).property
  have hWe (i : Fin k) {w : V} (hw : w ∈ W) : ω w (e i) = 0 := by
    rw [← ω.neg_eq, heW i hw, neg_zero]
  have hWf (i : Fin k) {w : V} (hw : w ∈ W) : ω w (f i) = 0 := by
    rw [← ω.neg_eq, hfW i hw, neg_zero]
  beta_reduce at heW hfW hWe hWf
  /- A Darboux basis of the middle part. -/
  have hWs := SymplecticForm.isSymplectic_spectralSubspace_re_mem_Ioo hA
  obtain ⟨φ, hφ⟩ := exists_isSymplectomorphism_stdForm (ι := Fin m)
    (ω.restrict W hWs.nondegenerate_restrict) (by rw [hm, Fintype.card_fin])
  have hφ' (a b : StdSpace (Fin m)) : stdForm (Fin m) a b = ω (φ a) (φ b) := by
    rw [← hφ.apply a b, SymplecticForm.restrict_apply]
  /- The map from the standard model. -/
  let Ψ₁ : StdSpace (Fin k) →ₗ[ℝ] V :=
    N.subtype ∘ₗ e.equivFun.symm.toLinearMap ∘ₗ StdSpace.x +
      P.subtype ∘ₗ f.equivFun.symm.toLinearMap ∘ₗ StdSpace.y
  have hΨ₁ (a : StdSpace (Fin k)) :
      Ψ₁ a = ∑ i, (a.x i • (e i : V) + a.y i • (f i : V)) := by
    simp [Ψ₁, Basis.equivFun_symm_apply, Finset.sum_add_distrib]
  let Ψ₂ : StdSpace (Fin m) →ₗ[ℝ] V := W.subtype ∘ₗ φ.toLinearMap
  let Ψ : StdSpace (Fin k ⊕ Fin m) →ₗ[ℝ] V :=
    Ψ₁.coprod Ψ₂ ∘ₗ (StdSpace.sumEquiv (Fin k) (Fin m)).toLinearEquiv.toLinearMap
  have hΨ (z : StdSpace (Fin k ⊕ Fin m)) :
      Ψ z = Ψ₁ (StdSpace.sumEquiv _ _ z).fst + Ψ₂ (StdSpace.sumEquiv _ _ z).snd := by
    simp only [Ψ, LinearMap.comp_apply, LinearMap.coprod_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  have hΨ₁₁ (a a' : StdSpace (Fin k)) : ω (Ψ₁ a) (Ψ₁ a') = stdForm (Fin k) a a' := by
    rw [hΨ₁, hΨ₁, ω.apply_sum_smul_add_smul_sum_smul_add_smul hee hff hef, stdForm_apply]
  have hΨ₁₂ (a : StdSpace (Fin k)) (b : StdSpace (Fin m)) : ω (Ψ₁ a) (Ψ₂ b) = 0 := by
    simp [hΨ₁, map_sum, heW _ (φ b).property, hfW _ (φ b).property, Ψ₂]
  have hΨ₂₁ (a : StdSpace (Fin k)) (b : StdSpace (Fin m)) : ω (Ψ₂ b) (Ψ₁ a) = 0 := by
    simp [hΨ₁, map_sum, hWe _ (φ b).property, hWf _ (φ b).property, Ψ₂]
  have hΨform (z w : StdSpace (Fin k ⊕ Fin m)) : ω (Ψ z) (Ψ w) = stdForm _ z w := by
    rw [← (isSymplectomorphism_sumEquiv (ι := Fin k) (κ := Fin m)).apply z w,
      SymplecticForm.prod_apply, hΨ, hΨ]
    simp only [map_add, LinearMap.add_apply, hΨ₁₁, hΨ₁₂, hΨ₂₁, hφ']
    simp [Ψ₂]
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact (stdForm _).separatingLeft z fun w => (hΨform z w).symm.trans (by rw [hz]; simp)
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← (SymplecticForm.isInternal_spectralSubspace_re hA hhyp).submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    fin_cases i
    · intro v hv
      refine ⟨(StdSpace.sumEquiv _ _).symm
        ((StdSpace.equivProd _).symm (e.equivFun ⟨v, hv⟩, 0), 0), ?_⟩
      simp [hΨ, Ψ₁, Ψ₂]
    · intro v hv
      refine ⟨(StdSpace.sumEquiv _ _).symm (0, φ.symm ⟨v, hv⟩), ?_⟩
      simp [hΨ, Ψ₂]
    · intro v hv
      refine ⟨(StdSpace.sumEquiv _ _).symm
        ((StdSpace.equivProd _).symm (0, f.equivFun ⟨v, hv⟩), 0), ?_⟩
      simp [hΨ, Ψ₁, Ψ₂]
  let Φ := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  /- The matrices. -/
  let A₁ : Module.End ℝ N := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let A₂ : Module.End ℝ W := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let A₃ : Module.End ℝ P := A.restrict fun _ => Module.End.apply_mem_spectralSubspace
  let C := LinearMap.toMatrix e e A₁
  let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := toEuclideanLin.symm (φ.symm.conj A₂)
  have hD : toEuclideanLin D = φ.symm.conj A₂ := LinearEquiv.apply_symm_apply _ _
  obtain ⟨hBsp, hBspec⟩ :=
    sub_mem_sp_and_spectralSubspace_eq_top hA hWs.nondegenerate_restrict hφ hD
  have hC₃ : LinearMap.toMatrix f f A₃ = 1 - Cᵀ := by
    ext i j
    have h := SymplecticForm.isAdjointPair_one_sub ω hA (e i) (f j)
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub] at h
    rw [LinearMap.toMatrix_apply, hrepr_f, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.one_apply,
      ← hef]
    simp only [C, LinearMap.toMatrix_apply, hrepr_e]
    simp only [A₁, A₃, LinearMap.coe_restrict_apply]
    linarith
  have hΦ (z : StdSpace (Fin k ⊕ Fin m)) : Φ z = Ψ z := LinearEquiv.ofBijective_apply _ _
  refine ⟨Φ, C, D - (1 / 2 : ℝ) • 1, SymplecticForm.isSymplectomorphism_iff.2 fun z w => by
    rw [hΦ, hΦ, hΨform], ?_, ?_, ?_, ?_⟩
  · exact (Module.End.spectralSubspace_toLin'_toMatrix_eq_top_iff e A₁ _).2
      (Module.End.spectralSubspace_restrict_spectralSubspace A _)
  · exact hBsp
  · exact hBspec
  · refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
    simp only [hΦ, hΨ, StdSpace.sumEquiv_toEuclideanLin_symplecticSum,
      add_sub_cancel, hD, map_add]
    congr 1
    · simp only [Ψ₁, LinearMap.add_apply, LinearMap.comp_apply, map_add,
        toEuclideanLin_fromBlocks_x, toEuclideanLin_fromBlocks_y, ← hC₃, Submodule.subtype_apply,
        LinearEquiv.coe_coe]
      have h₁ := LinearMap.congr_fun (LinearMap.equivFun_symm_comp_toLin'_toMatrix e e A₁)
      have h₃ := LinearMap.congr_fun (LinearMap.equivFun_symm_comp_toLin'_toMatrix f f A₃)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, toLin'_apply] at h₁ h₃
      -- `C` is a local definition, unfolded to match `h₁`.
      rw [show C = LinearMap.toMatrix e e A₁ from rfl, h₁, h₃]
      simp [A₁, A₃]
    · simp [Ψ₂, A₂, LinearEquiv.conj_apply_apply]

end BlockForm

end SymplecticGeometry
