/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.RingTheory.Polynomial.ConjugationFactor
import Mathlib.Analysis.Convex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SymplecticGeometry.FieldTheory.IsAlgClosed.Basic
import SymplecticGeometry.LinearAlgebra.Matrix.ToLin

/-!
# Spectral subspaces of a real endomorphism for a set of complex eigenvalues

For an endomorphism `A` of a real vector space and a set `S ⊆ ℂ`, the spectral subspace
`A.spectralSubspace S` consists of the vectors killed by `p(A)` for some nonzero real
polynomial `p` all of whose complex roots lie in `S`. The non-real eigenvalues of a real
endomorphism come in conjugate pairs, so the splitting results take sets `S` stable under
complex conjugation.

## Main definitions

* `Module.End.spectralSubspace`: the spectral subspace of `A` for `S`.

## Main results

* `Module.End.mem_spectralSubspace_iff`: membership through a single polynomial.
* `Module.End.mapsTo_spectralSubspace_of_comm`: endomorphisms commuting with `A` preserve it.
* `Module.End.maxGenEigenspace_aeval_le_spectralSubspace` and
  `Module.End.maxGenEigenspace_le_spectralSubspace`: the vectors killed by a power of `p(A)`,
  for `p` with roots in `S`, and the generalized eigenspaces for real eigenvalues in `S`, lie
  in it.
* `Module.End.exists_spectralSubspace_eq_ker_aeval`: in finite dimension it is the kernel of
  `p(A)` for a single such `p`, and also the maximal generalized eigenspace of `p(A)` at `0`
  (`Module.End.exists_spectralSubspace_eq_maxGenEigenspace_aeval`).
* `Module.End.disjoint_spectralSubspace_maxGenEigenspace_aeval` and
  `Module.End.disjoint_spectralSubspace`: it meets the vectors killed by a power of `q(A)`, for
  `q` with no root in `S`, and the spectral subspace of a set disjoint from `S`, only in `0`.
* `Module.End.spectralSubspace_eq_sup`: for a set `T` stable under conjugation, the spectral
  subspace for `S` is the sum of those for `S ∩ T` and `S \ T`; hence
  `Module.End.isCompl_spectralSubspace_compl`, and, for a finite family of pairwise disjoint
  conjugation-stable sets covering `ℂ`, `Module.End.isInternal_spectralSubspace`.
* `Module.End.spectralSubspace_union_of_eq_bot`: a conjugation-stable set whose spectral
  subspace is `⊥` can be added to `S` without changing its spectral subspace.
* `Module.End.spectralSubspace_empty` and `Module.End.spectralSubspace_univ`.
* `Module.End.spectralSubspace_aeval_le`: for a real polynomial `q` of positive degree, the
  spectral subspace of `q(A)` for `T` lies in that of `A` for the preimage of `T` under `q`.
* `Module.End.spectralSubspace_neg`: the spectral subspace of `-A` for `S` is that of `A` for `-S`;
  `Module.End.spectralSubspace_smul_one_sub`: the same for `c • 1 - A` and `c - S`. Both are
  cases of `Module.End.spectralSubspace_smul_add_smul_one`, for `a • A + c • 1` with real
  `a ≠ 0`, and the preimage of `S` under `z ↦ a * z + c`.
* `Module.End.spectralSubspace_le_smul_add_smul_one_of_starConvex`: if `S` is star-convex about
  a real `c`, the spectral subspace of `A` for `S` lies in that of every convex combination of `A`
  and `c • 1`; the case `a = 0` uses `Module.End.spectralSubspace_smul_one_eq_top`. Hence
  `Module.End.spectralSubspace_smul_add_smul_one_eq_top_of_starConvex`, and for real matrices
  `Matrix.spectralSubspace_toLin'_one_sub_smul_sub_smul_one_eq_top` (the segment from a matrix
  with eigenvalues of negative real part to `-1`) and `Matrix.spectralSubspace_toLin'_smul_eq_top`
  (the segment from `0` to a matrix with eigenvalues of real part in `(a, b)`, `a < 0 < b`).
* `Module.End.spectralSubspace_restrict`: for the restriction of `A` to an invariant submodule,
  the spectral subspace is the preimage of that of `A`; in particular the restriction of `A` to
  its spectral subspace for `S` has spectral subspace `⊤` for `S`
  (`Module.End.spectralSubspace_restrict_spectralSubspace`).
* `Module.End.spectralSubspace_conj`: conjugating `A` by a linear equivalence `e` maps its spectral
  subspaces by `e`; hence `Module.End.spectralSubspace_toLin'_toMatrix` for the matrix of `A` in a
  basis, and `Module.End.spectralSubspace_toEuclideanLin` for the map of a square matrix on
  Euclidean space.
* `Module.End.spectralSubspace_prodMap`: the spectral subspace of a componentwise product `A × B`
  is the product of those of `A` and `B`. The step that evaluates a polynomial at `A × B`
  componentwise follows Tau Ceti's `Module.End.aeval_prodMap`.
* `Module.End.spectralSubspace_eq_top_iff`: in finite dimension, the spectral subspace for `S` is
  everything exactly when `p(A) = 0` for a nonzero `p` with roots in `S`; hence a square matrix and
  its transpose have spectral subspace `⊤` for the same sets
  (`Module.End.spectralSubspace_toLin'_transpose_eq_top_iff`, by Tau Ceti's
  `Matrix.aeval_transpose`), and `Module.End.spectralSubspace_eq_bot_of_eq_top`: if it is
  everything for `S`, it is `⊥` for every set disjoint from `S`.

The splitting uses Mathlib's `Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime` and
`Polynomial.disjoint_ker_aeval_of_isCoprime`, and Tau Ceti's splitting of a monic real
polynomial along a conjugation-stable choice of its complex roots
(`Polynomial.Monic.exists_isCoprime_factors_of_conj_invariant`).

## References

* K. Hoffman and R. Kunze, *Linear Algebra*, 2nd ed., Prentice-Hall, 1971, §6.8 (the primary
  decomposition theorem).
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 12.12 (the segments to `-1` and to `0`).
-/

public section

open Polynomial ComplexConjugate
open scoped Pointwise

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The spectral subspace of an endomorphism `A` of a real vector space for a set `S` of complex
numbers: the sum of the kernels of `p(A)` over the nonzero real polynomials `p` all of whose
complex roots lie in `S`. -/
noncomputable def spectralSubspace (A : Module.End ℝ V) (S : Set ℂ) : Submodule ℝ V :=
  ⨆ p : {p : ℝ[X] // p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z ∈ S}, LinearMap.ker (aeval A p.val)

theorem spectralSubspace_def (A : Module.End ℝ V) (S : Set ℂ) :
    A.spectralSubspace S =
      ⨆ p : {p : ℝ[X] // p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z ∈ S},
        LinearMap.ker (aeval A p.val) :=
  (rfl)

variable {A : Module.End ℝ V} {S T : Set ℂ}

/-- A vector lies in the spectral subspace of `A` for `S` if and only if it is killed by `p(A)`
for a nonzero real polynomial `p` whose complex roots all lie in `S`. -/
theorem mem_spectralSubspace_iff {x : V} :
    x ∈ A.spectralSubspace S ↔
      ∃ p : ℝ[X], p ≠ 0 ∧ (∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧ aeval A p x = 0 := by
  have : Nonempty {p : ℝ[X] // p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z ∈ S} :=
    ⟨⟨1, one_ne_zero, by simp⟩⟩
  rw [spectralSubspace_def, Submodule.mem_iSup_of_directed]
  · simp only [Subtype.exists, LinearMap.mem_ker, exists_prop, and_assoc]
  · rintro ⟨p, hp0, hpS⟩ ⟨q, hq0, hqS⟩
    refine ⟨⟨p * q, mul_ne_zero hp0 hq0, fun z hz => ?_⟩,
      le_sup_left.trans sup_ker_aeval_le_ker_aeval_mul,
      le_sup_right.trans sup_ker_aeval_le_ker_aeval_mul⟩
    rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (hpS z) (hqS z)

/-- The kernel of `p(A)`, for a nonzero real polynomial `p` whose complex roots lie in `S`, lies in
the spectral subspace of `A` for `S`. -/
theorem ker_aeval_le_spectralSubspace {p : ℝ[X]} (hp : p ≠ 0)
    (hpS : ∀ z : ℂ, aeval z p = 0 → z ∈ S) :
    LinearMap.ker (aeval A p) ≤ A.spectralSubspace S :=
  fun _ hx => mem_spectralSubspace_iff.2 ⟨p, hp, hpS, hx⟩

/-- The vectors killed by a power of `p(A)`, for a nonzero real polynomial `p` whose complex
roots lie in `S`, lie in the spectral subspace of `A` for `S`. -/
theorem maxGenEigenspace_aeval_le_spectralSubspace {p : ℝ[X]} (hp : p ≠ 0)
    (hpS : ∀ z : ℂ, aeval z p = 0 → z ∈ S) :
    (aeval A p).maxGenEigenspace 0 ≤ A.spectralSubspace S := by
  intro x hx
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  refine mem_spectralSubspace_iff.2 ⟨p ^ k, pow_ne_zero k hp, fun z hz => hpS z ?_, ?_⟩
  · exact (by simpa using hz : aeval z p = 0 ∧ k ≠ 0).1
  · simpa using hk

/-- The spectral subspace grows with the set of eigenvalues. -/
@[gcongr]
theorem spectralSubspace_mono (h : S ⊆ T) : A.spectralSubspace S ≤ A.spectralSubspace T :=
  fun _ hx =>
    let ⟨p, hp, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
    mem_spectralSubspace_iff.2 ⟨p, hp, fun z hz => h (hpS z hz), hpx⟩

/-- The spectral subspace of `q(A)` for `T`, for a real polynomial `q` of positive degree, lies
in the spectral subspace of `A` for the set of `z` with `q(z) ∈ T`. -/
theorem spectralSubspace_aeval_le (A : Module.End ℝ V) {q : ℝ[X]} (hq : q.natDegree ≠ 0)
    (T : Set ℂ) :
    (aeval A q).spectralSubspace T ≤ A.spectralSubspace ((fun z => aeval z q) ⁻¹' T) := by
  intro x hx
  obtain ⟨p, hp0, hpT, hpx⟩ := mem_spectralSubspace_iff.1 hx
  refine mem_spectralSubspace_iff.2 ⟨p.comp q, fun h => hp0 ?_, fun z hz => ?_, ?_⟩
  · exact (comp_eq_zero_iff.1 h).resolve_right fun h' =>
      hq (by rw [h'.2]; exact natDegree_C _)
  · exact hpT _ (by simpa [aeval_comp] using hz)
  · simpa [aeval_comp] using hpx

/-- For real `a ≠ 0` and `c`, the spectral subspace of `a • A + c • 1` for `S` is that of `A`
for the set of `z` with `a * z + c ∈ S`. -/
theorem spectralSubspace_smul_add_smul_one (A : Module.End ℝ V) {a : ℝ} (ha : a ≠ 0) (c : ℝ)
    (S : Set ℂ) :
    (a • A + c • 1).spectralSubspace S =
      A.spectralSubspace ((fun z => (a : ℂ) * z + c) ⁻¹' S) := by
  have hlin (B : Module.End ℝ V) (a c : ℝ) : a • B + c • 1 = aeval B (C a * X + C c) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hdeg {a : ℝ} (ha : a ≠ 0) (c : ℝ) : (C a * X + C c).natDegree ≠ 0 := by
    rw [natDegree_linear ha]
    exact one_ne_zero
  refine le_antisymm ?_ ?_
  · rw [hlin]
    simpa using A.spectralSubspace_aeval_le (hdeg ha c) S
  · have hA : a⁻¹ • (a • A + c • 1) + (-(a⁻¹ * c)) • (1 : Module.End ℝ V) = A := by
      match_scalars
      · field_simp
      · ring
    have h := (a • A + c • 1).spectralSubspace_aeval_le (hdeg (inv_ne_zero ha) (-(a⁻¹ * c)))
      ((fun z => (a : ℂ) * z + c) ⁻¹' S)
    rw [← hlin, hA] at h
    refine h.trans_eq (congrArg _ (Set.ext fun z => ?_))
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    simp [← mul_assoc, mul_inv_cancel₀ ha', mul_add]

/-- The spectral subspace of `c • 1 - A` for `S` is that of `A` for the set of `z` with
`c - z ∈ S`. -/
theorem spectralSubspace_smul_one_sub (A : Module.End ℝ V) (c : ℝ) (S : Set ℂ) :
    (c • 1 - A).spectralSubspace S = A.spectralSubspace ((fun z => (c : ℂ) - z) ⁻¹' S) := by
  convert spectralSubspace_smul_add_smul_one A (neg_ne_zero.2 one_ne_zero) c S using 2
  · rw [neg_one_smul, neg_add_eq_sub]
  · ext z
    simp [neg_add_eq_sub]

/-- The spectral subspace of `-A` for `S` is that of `A` for `-S`. -/
theorem spectralSubspace_neg (A : Module.End ℝ V) (S : Set ℂ) :
    (-A).spectralSubspace S = A.spectralSubspace (-S) := by
  convert spectralSubspace_smul_add_smul_one A (neg_ne_zero.2 one_ne_zero) 0 S using 2
  · simp
  · ext z
    simp

/-- An endomorphism commuting with `A` maps the spectral subspaces of `A` into themselves. -/
theorem mapsTo_spectralSubspace_of_comm {f : Module.End ℝ V} (h : Commute A f) (S : Set ℂ) :
    Set.MapsTo f (A.spectralSubspace S) (A.spectralSubspace S) := by
  intro x hx
  obtain ⟨p, hp, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
  refine mem_spectralSubspace_iff.2 ⟨p, hp, hpS, ?_⟩
  simpa using mapsTo_genEigenspace_aeval_of_comm h p 0 1 (x := x) (by simpa using hpx)

/-- The spectral subspaces of `A` are invariant under `A`. -/
theorem apply_mem_spectralSubspace {x : V} (hx : x ∈ A.spectralSubspace S) :
    A x ∈ A.spectralSubspace S :=
  mapsTo_spectralSubspace_of_comm (Commute.refl A) S hx

/-- The spectral subspace of the restriction of `A` to an invariant submodule `p` consists of the
vectors of `p` that lie in the spectral subspace of `A`. -/
theorem spectralSubspace_restrict (A : Module.End ℝ V) {p : Submodule ℝ V}
    (hp : ∀ x ∈ p, A x ∈ p) (S : Set ℂ) :
    spectralSubspace (A.restrict hp) S = (A.spectralSubspace S).comap p.subtype := by
  ext x
  simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_spectralSubspace_iff]
  refine exists_congr fun q => and_congr_right' (and_congr_right' ?_)
  have h := LinearMap.congr_fun
    (aeval_comp_of_comp_eq (f := p.subtype) (g := A.restrict hp) (g₂ := A)
      (LinearMap.ext fun _ => by simp) q) x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, Submodule.coe_eq_zero]

/-- The restriction of `A` to its spectral subspace for `S` has spectral subspace `⊤` for `S`. -/
@[simp]
theorem spectralSubspace_restrict_spectralSubspace (A : Module.End ℝ V) (S : Set ℂ) :
    spectralSubspace (A.restrict fun _ => apply_mem_spectralSubspace (S := S)) S = ⊤ := by
  simp [spectralSubspace_restrict]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The spectral subspace of the conjugate `e ∘ A ∘ e⁻¹` of `A` by a linear equivalence `e` is the
image under `e` of the spectral subspace of `A`. -/
theorem spectralSubspace_conj (A : Module.End ℝ V) (e : V ≃ₗ[ℝ] W) (S : Set ℂ) :
    spectralSubspace (e.conj A) S = (A.spectralSubspace S).map (e : V →ₗ[ℝ] W) := by
  have hconj (q : ℝ[X]) : aeval (e.conj A) q = e.conj (aeval A q) := by
    simpa only [AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, LinearEquiv.conj_apply,
      LinearMap.comp_assoc] using
      aeval_algHom_apply (e.conjAlgEquiv ℝ).toAlgHom A q
  ext y
  simp only [Submodule.mem_map_equiv, mem_spectralSubspace_iff, hconj,
    LinearEquiv.conj_apply_apply, LinearEquiv.map_eq_zero_iff]

/-- The spectral subspace of the componentwise product `A × B` of two endomorphisms is the
product of the spectral subspaces of `A` and `B`. -/
theorem spectralSubspace_prodMap (A : Module.End ℝ V) (B : Module.End ℝ W) (S : Set ℂ) :
    spectralSubspace (A.prodMap B) S = (A.spectralSubspace S).prod (B.spectralSubspace S) := by
  have h (p : ℝ[X]) : aeval (A.prodMap B) p = (aeval A p).prodMap (aeval B p) := by
    have h : aeval (A.prodMap B) =
        (LinearMap.prodMapAlgHom ℝ V W).comp ((aeval A).prod (aeval B)) := by
      ext <;> simp
    exact DFunLike.congr_fun h p
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨p, hp, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
    rw [h, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hpx
    exact Submodule.mem_prod.2 ⟨mem_spectralSubspace_iff.2 ⟨p, hp, hpS, hpx.1⟩,
      mem_spectralSubspace_iff.2 ⟨p, hp, hpS, hpx.2⟩⟩
  · obtain ⟨p, hp, hpS, hpx⟩ := mem_spectralSubspace_iff.1 (Submodule.mem_prod.1 hx).1
    obtain ⟨q, hq, hqS, hqx⟩ := mem_spectralSubspace_iff.1 (Submodule.mem_prod.1 hx).2
    rw [← Prod.fst_add_snd x]
    exact add_mem (mem_spectralSubspace_iff.2 ⟨p, hp, hpS, by simp [h, hpx]⟩)
      (mem_spectralSubspace_iff.2 ⟨q, hq, hqS, by simp [h, hqx]⟩)

/-- The spectral subspace of the matrix of `A` in a basis `b`, acting on coordinate vectors, is
the image of the spectral subspace of `A` under the coordinate map of `b`. -/
theorem spectralSubspace_toLin'_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (A : Module.End ℝ V) (S : Set ℂ) :
    spectralSubspace (Matrix.toLin' (LinearMap.toMatrix b b A)) S =
      (A.spectralSubspace S).map (b.equivFun : V →ₗ[ℝ] ι → ℝ) := by
  rw [← spectralSubspace_conj]
  congr 1
  ext v i
  simp [Matrix.toLin'_apply, LinearEquiv.conj_apply, LinearMap.toMatrix_apply]

/-- The spectral subspace of the map of a square real matrix `B` on Euclidean space is the image,
under the identification of `ι → ℝ` with `EuclideanSpace ℝ ι`, of that of its map on `ι → ℝ`. -/
theorem spectralSubspace_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (S : Set ℂ) :
    spectralSubspace (Matrix.toEuclideanLin B) S =
      (spectralSubspace (Matrix.toLin' B) S).map
        ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  rw [← spectralSubspace_conj]
  refine congrArg (spectralSubspace · S) (LinearMap.ext fun v => ?_)
  simp [LinearEquiv.conj_apply_apply, Matrix.toLin'_apply, Matrix.toLpLin_apply]

/-- The matrix of `A` in a basis `b` has spectral subspace `⊤` for `S` if and only if `A` has. -/
theorem spectralSubspace_toLin'_toMatrix_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (A : Module.End ℝ V) (S : Set ℂ) :
    spectralSubspace (Matrix.toLin' (LinearMap.toMatrix b b A)) S = ⊤ ↔
      A.spectralSubspace S = ⊤ := by
  rw [spectralSubspace_toLin'_toMatrix, Submodule.map_eq_top_iff]

/-- For a real `μ` with `μ ∈ S`, the generalized eigenspace of `A` at `μ` lies in the spectral
subspace of `A` for `S`. -/
theorem maxGenEigenspace_le_spectralSubspace {μ : ℝ} (hμ : (μ : ℂ) ∈ S) :
    A.maxGenEigenspace μ ≤ A.spectralSubspace S := by
  refine (maxGenEigenspace_le_maxGenEigenspace_aeval A (X - C μ) μ).trans ?_
  rw [eval_sub, eval_X, eval_C, sub_self]
  exact maxGenEigenspace_aeval_le_spectralSubspace (X_sub_C_ne_zero μ) fun z hz => by
    simp_all [sub_eq_zero]

/-- The spectral subspace of `A` for `S` meets the vectors killed by a power of `q(A)`, for a
real polynomial `q` with no complex root in `S`, only in `0`. -/
theorem disjoint_spectralSubspace_maxGenEigenspace_aeval {q : ℝ[X]}
    (hq : ∀ z : ℂ, aeval z q = 0 → z ∉ S) :
    Disjoint (A.spectralSubspace S) ((aeval A q).maxGenEigenspace 0) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨p, -, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx'
  have hcop : IsCoprime p (q ^ k) :=
    isCoprime_of_forall_aeval_eq_zero_mem hpS fun z hz => hq z (by simp_all)
  exact Submodule.disjoint_def.1 (disjoint_ker_aeval_of_isCoprime A hcop) x hpx
    (by simpa using hk)

/-- Spectral subspaces of `A` for disjoint sets meet only in `0`. -/
theorem disjoint_spectralSubspace (h : Disjoint S T) :
    Disjoint (A.spectralSubspace S) (A.spectralSubspace T) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  obtain ⟨q, -, hqT, hqx⟩ := mem_spectralSubspace_iff.1 hy
  refine Submodule.disjoint_def.1 (disjoint_spectralSubspace_maxGenEigenspace_aeval
    fun z hz hzS => Set.disjoint_left.1 h hzS (hqT z hz)) x hx ?_
  exact (mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using hqx⟩

/-- If the spectral subspace of `A` for `S` is everything, then its spectral subspace for a set
disjoint from `S` is `⊥`. -/
theorem spectralSubspace_eq_bot_of_eq_top (h : A.spectralSubspace S = ⊤) (hST : Disjoint S T) :
    A.spectralSubspace T = ⊥ :=
  top_disjoint.1 (h ▸ disjoint_spectralSubspace hST)

/-- In finite dimension, the spectral subspace of `A` for `S` is the kernel of `p(A)` for a
single nonzero real polynomial `p` whose complex roots lie in `S`. -/
theorem exists_spectralSubspace_eq_ker_aeval [FiniteDimensional ℝ V] (A : Module.End ℝ V)
    (S : Set ℂ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ (∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧
      A.spectralSubspace S = LinearMap.ker (aeval A p) := by
  obtain ⟨_, ⟨p, ⟨hp0, hpS⟩, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {N | ∃ p : ℝ[X], (p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧
      LinearMap.ker (aeval A p) = N}
    ⟨_, 1, ⟨one_ne_zero, by simp⟩, rfl⟩
  refine ⟨p, hp0, hpS, le_antisymm (fun x hx => ?_) (ker_aeval_le_spectralSubspace hp0 hpS)⟩
  obtain ⟨q, hq0, hqS, hqx⟩ := mem_spectralSubspace_iff.1 hx
  have hle : LinearMap.ker (aeval A p) ≤ LinearMap.ker (aeval A (p * q)) :=
    le_sup_left.trans sup_ker_aeval_le_ker_aeval_mul
  have hpq : ∀ z : ℂ, aeval z (p * q) = 0 → z ∈ S := fun z hz => by
    rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (hpS z) (hqS z)
  rw [hle.eq_of_not_lt (hmax _ ⟨p * q, ⟨mul_ne_zero hp0 hq0, hpq⟩, rfl⟩)]
  exact sup_ker_aeval_le_ker_aeval_mul (Submodule.mem_sup_right hqx)

/-- In finite dimension, the spectral subspace of `A` for `S` is the space of vectors killed by
a power of `p(A)`, for a single nonzero real polynomial `p` whose complex roots lie in `S`. -/
theorem exists_spectralSubspace_eq_maxGenEigenspace_aeval [FiniteDimensional ℝ V]
    (A : Module.End ℝ V) (S : Set ℂ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ (∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧
      A.spectralSubspace S = (aeval A p).maxGenEigenspace 0 := by
  obtain ⟨p, hp0, hpS, h⟩ := A.exists_spectralSubspace_eq_ker_aeval S
  refine ⟨p, hp0, hpS, le_antisymm ?_ (maxGenEigenspace_aeval_le_spectralSubspace hp0 hpS)⟩
  rw [h]
  intro x hx
  exact (mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using hx⟩

/-- In finite dimension, the spectral subspace of `A` for `S` is everything if and only if `p(A)`
vanishes for a nonzero real polynomial `p` whose complex roots lie in `S`. -/
theorem spectralSubspace_eq_top_iff [FiniteDimensional ℝ V] :
    A.spectralSubspace S = ⊤ ↔
      ∃ p : ℝ[X], p ≠ 0 ∧ (∀ z : ℂ, aeval z p = 0 → z ∈ S) ∧ aeval A p = 0 := by
  refine ⟨fun h => ?_, fun ⟨p, hp, hpS, hpA⟩ => eq_top_iff.2 ?_⟩
  · obtain ⟨p, hp, hpS, hker⟩ := A.exists_spectralSubspace_eq_ker_aeval S
    exact ⟨p, hp, hpS, LinearMap.ker_eq_top.1 (hker.symm.trans h)⟩
  · simpa [hpA] using ker_aeval_le_spectralSubspace (A := A) hp hpS

/-- A square real matrix and its transpose have spectral subspace `⊤` for the same sets. -/
theorem spectralSubspace_toLin'_transpose_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (S : Set ℂ) :
    spectralSubspace (Matrix.toLin' C.transpose) S = ⊤ ↔
      spectralSubspace (Matrix.toLin' C) S = ⊤ := by
  simp only [spectralSubspace_eq_top_iff, Matrix.aeval_toLin', Matrix.aeval_transpose,
    EmbeddingLike.map_eq_zero_iff, Matrix.transpose_eq_zero]

/-- For a set `T` stable under complex conjugation, the spectral subspace of `A` for `S` is
contained in the sum of those for `S ∩ T` and `S \ T`. -/
theorem spectralSubspace_le_sup (hT : ∀ z ∈ T, conj z ∈ T) :
    A.spectralSubspace S ≤ A.spectralSubspace (S ∩ T) ⊔ A.spectralSubspace (S \ T) := by
  classical
  intro x hx
  obtain ⟨p, hp0, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
  -- Split the monic multiple `m` of `p` along `T` by its complex roots.
  set m := p * C p.leadingCoeff⁻¹ with hm_def
  have hm : m.Monic := monic_mul_leadingCoeff_inv hp0
  obtain ⟨b, c, hb, hc, hcop, hbc, hbr, hcr⟩ :=
    hm.exists_isCoprime_factors_of_conj_invariant (· ∈ T)
      fun z _ => ⟨fun h => by simpa using hT _ h, hT z⟩
  have hmx : x ∈ LinearMap.ker (aeval A (b * c)) := by
    simp [hbc, hm_def, mul_comm p, hpx]
  rw [← sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hcop] at hmx
  -- A complex root of a monic factor `r` of `m` is a root of `p` that the filter selects.
  have hroot {r : ℝ[X]} (hr : r.Monic) {P : ℂ → Prop} [DecidablePred P]
      (hrm : (r.map (algebraMap ℝ ℂ)).roots = (m.map (algebraMap ℝ ℂ)).roots.filter P)
      (z : ℂ) (hz : aeval z r = 0) : z ∈ S ∧ P z := by
    have hz' : z ∈ (m.map (algebraMap ℝ ℂ)).roots.filter P := by
      rw [← hrm, mem_roots (hr.map _).ne_zero, IsRoot.def, eval_map_algebraMap, hz]
    rw [Multiset.mem_filter, mem_roots (hm.map _).ne_zero, IsRoot.def,
      eval_map_algebraMap, hm_def, map_mul, aeval_C, mul_eq_zero] at hz'
    exact ⟨hpS z (hz'.1.resolve_right (by simpa using hp0)), hz'.2⟩
  have hbS : LinearMap.ker (aeval A b) ≤ A.spectralSubspace (S ∩ T) :=
    ker_aeval_le_spectralSubspace hb.ne_zero (hroot hb hbr)
  have hcS : LinearMap.ker (aeval A c) ≤ A.spectralSubspace (S \ T) :=
    ker_aeval_le_spectralSubspace hc.ne_zero (hroot hc hcr)
  exact sup_le_sup hbS hcS hmx

/-- For a set `T` stable under complex conjugation, the spectral subspace of `A` for `S` is the
sum of those for `S ∩ T` and `S \ T`. -/
theorem spectralSubspace_eq_sup (hT : ∀ z ∈ T, conj z ∈ T) :
    A.spectralSubspace S = A.spectralSubspace (S ∩ T) ⊔ A.spectralSubspace (S \ T) :=
  le_antisymm (spectralSubspace_le_sup hT)
    (sup_le (spectralSubspace_mono Set.inter_subset_left)
      (spectralSubspace_mono Set.sdiff_subset))

/-- Adding to `S` a set `T` stable under complex conjugation whose spectral subspace is `⊥` does
not change the spectral subspace. -/
theorem spectralSubspace_union_of_eq_bot (hT : ∀ z ∈ T, conj z ∈ T)
    (hT0 : A.spectralSubspace T = ⊥) : A.spectralSubspace (S ∪ T) = A.spectralSubspace S := by
  refine le_antisymm ((spectralSubspace_le_sup hT).trans (sup_le ?_ ?_))
    (spectralSubspace_mono Set.subset_union_left)
  · exact (spectralSubspace_mono Set.inter_subset_right).trans (hT0.le.trans bot_le)
  · exact spectralSubspace_mono fun z hz => hz.1.resolve_right hz.2

/-- In finite dimension, the spectral subspace for all of `ℂ` is the whole space. -/
@[simp]
theorem spectralSubspace_univ [FiniteDimensional ℝ V] (A : Module.End ℝ V) :
    A.spectralSubspace Set.univ = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_spectralSubspace_iff.2
    ⟨minpoly ℝ A, minpoly.ne_zero (Algebra.IsIntegral.isIntegral A), fun _ _ => trivial, ?_⟩
  rw [minpoly.aeval, LinearMap.zero_apply]

/-- The spectral subspace for the empty set is `⊥`: a real polynomial without complex roots is a
nonzero constant. -/
@[simp]
theorem spectralSubspace_empty (A : Module.End ℝ V) : A.spectralSubspace ∅ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨p, hp0, hpS, hpx⟩ := mem_spectralSubspace_iff.1 hx
  have hdeg : p.degree = 0 := by_contra fun h =>
    let ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p h
    hpS z hz
  rw [eq_C_of_degree_eq_zero hdeg] at hp0 hpx
  simp_all [Algebra.algebraMap_eq_smul_one]

/-- The spectral subspace of the scalar endomorphism `c • 1` for a set containing `c` is the whole
space. -/
theorem spectralSubspace_smul_one_eq_top {c : ℝ} (hc : (c : ℂ) ∈ S) :
    (c • 1 : Module.End ℝ V).spectralSubspace S = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_spectralSubspace_iff.2
    ⟨X - C c, X_sub_C_ne_zero c, fun z hz => ?_, ?_⟩
  · rwa [show z = c from sub_eq_zero.1 (by simpa using hz)]
  · simp [Algebra.algebraMap_eq_smul_one]

/-- Let `S` be star-convex about a real number `c`. The spectral subspace of `A` for `S` lies in
that of the convex combination `a • A + b • (c • 1)` (written `a • A + (b * c) • 1`) for
`a, b ≥ 0` with `a + b = 1`. -/
theorem spectralSubspace_le_smul_add_smul_one_of_starConvex {c : ℝ}
    (hS : StarConvex ℝ (c : ℂ) S) (A : Module.End ℝ V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    A.spectralSubspace S ≤ (a • A + (b * c) • 1).spectralSubspace S := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [spectralSubspace_smul_add_smul_one A ha.ne']
    refine spectralSubspace_mono fun z hz => ?_
    simpa [Complex.real_smul, add_comm] using hS hz hb ha.le (by linarith)
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [zero_smul, zero_add, show b = 1 by linarith, one_mul,
        spectralSubspace_smul_one_eq_top (hS.mem hne)]
      exact le_top

/-- Let `S` be star-convex about a real number `c`. If the spectral subspace of `A` for `S` is the
whole space, then so is that of the convex combination `a • A + (b * c) • 1` for `a, b ≥ 0` with
`a + b = 1`. -/
theorem spectralSubspace_smul_add_smul_one_eq_top_of_starConvex {c : ℝ}
    (hS : StarConvex ℝ (c : ℂ) S) (hA : A.spectralSubspace S = ⊤) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A + (b * c) • 1).spectralSubspace S = ⊤ :=
  top_le_iff.1 (hA ▸ spectralSubspace_le_smul_add_smul_one_of_starConvex hS A ha hb hab)

/-- For a set `S` of complex numbers stable under complex conjugation, the spectral subspaces of
`A` for `S` and for its complement are complementary. -/
theorem isCompl_spectralSubspace_compl [FiniteDimensional ℝ V] (A : Module.End ℝ V)
    (hS : ∀ z ∈ S, conj z ∈ S) :
    IsCompl (A.spectralSubspace S) (A.spectralSubspace Sᶜ) := by
  refine ⟨disjoint_spectralSubspace disjoint_compl_right, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  simpa [Set.compl_eq_univ_sdiff] using (A.spectralSubspace_le_sup (S := Set.univ) hS)

/-- If the sets `S i`, `i ∈ s`, are stable under complex conjugation and cover `T`, the spectral
subspace of `A` for `T` lies in the sum of the spectral subspaces for the `S i`. -/
theorem spectralSubspace_le_biSup {ι : Type*} {S : ι → Set ℂ} (hS : ∀ i, ∀ z ∈ S i, conj z ∈ S i)
    (s : Finset ι) (hT : T ⊆ ⋃ i ∈ s, S i) :
    A.spectralSubspace T ≤ ⨆ i ∈ s, A.spectralSubspace (S i) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hT
    simp [hT]
  | insert j s _ ih =>
    refine (spectralSubspace_le_sup (S := T) (hS j)).trans (sup_le ?_ ?_)
    · exact (spectralSubspace_mono Set.inter_subset_right).trans
        (le_biSup (fun i => A.spectralSubspace (S i)) (Finset.mem_insert_self j s))
    · refine (ih fun z hz => ?_).trans (biSup_mono fun i hi => Finset.mem_insert_of_mem hi)
      obtain ⟨hzT, hzj⟩ := hz
      simpa [hzj] using hT hzT

/-- For a finite family of pairwise disjoint sets of complex numbers, each stable under complex
conjugation and together covering `ℂ`, the spectral subspaces of `A` form an internal direct
sum. -/
theorem isInternal_spectralSubspace [FiniteDimensional ℝ V] (A : Module.End ℝ V) {ι : Type*}
    [Finite ι] [DecidableEq ι] {S : ι → Set ℂ} (hS : ∀ i, ∀ z ∈ S i, conj z ∈ S i)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (hcover : ⋃ i, S i = Set.univ) :
    DirectSum.IsInternal fun i => A.spectralSubspace (S i) := by
  have := Fintype.ofFinite ι
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
  · refine (disjoint_spectralSubspace (T := ⋃ j ∈ {j | j ≠ i}, S j) ?_).mono_right
      (iSup₂_le fun j hj => spectralSubspace_mono (Set.subset_biUnion_of_mem (u := S) hj))
    simp only [Set.disjoint_iUnion_right]
    exact fun j hj => hdisj (Ne.symm hj)
  · rw [← A.spectralSubspace_univ]
    refine (spectralSubspace_le_biSup hS Finset.univ (by simp [← hcover])).trans ?_
    simp

end Module.End

namespace Matrix

open Module.End

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If all complex eigenvalues of a real square matrix `C` have negative real part, then so do
those of `(1 - s) • C - s • 1` for `s ∈ [0, 1]`, the segment from `C` to `-1`. -/
theorem spectralSubspace_toLin'_one_sub_smul_sub_smul_one_eq_top {C : Matrix ι ι ℝ}
    (hC : spectralSubspace (toLin' C) {z | z.re < 0} = ⊤) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    spectralSubspace (toLin' ((1 - s) • C - s • 1)) {z | z.re < 0} = ⊤ := by
  have hS : StarConvex ℝ ((-1 : ℝ) : ℂ) {z : ℂ | z.re < 0} :=
    ((convex_Iio 0).linear_preimage Complex.reLm).starConvex (by simp)
  have h := spectralSubspace_smul_add_smul_one_eq_top_of_starConvex hS hC (sub_nonneg.2 hs.2)
    hs.1 (sub_add_cancel 1 s)
  convert h using 2
  rw [map_sub, map_smul, map_smul, toLin'_one, Module.End.one_eq_id]
  match_scalars <;> ring

/-- If all complex eigenvalues of a real square matrix `B` have real part in `(a, b)`, where
`a < 0 < b`, then so do those of `t • B` for `t ∈ [0, 1]`, the segment from `0` to `B`. -/
theorem spectralSubspace_toLin'_smul_eq_top {B : Matrix ι ι ℝ} {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) (hB : spectralSubspace (toLin' B) {z | z.re ∈ Set.Ioo a b} = ⊤) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    spectralSubspace (toLin' (t • B)) {z | z.re ∈ Set.Ioo a b} = ⊤ := by
  have hS : StarConvex ℝ ((0 : ℝ) : ℂ) {z : ℂ | z.re ∈ Set.Ioo a b} :=
    ((convex_Ioo a b).linear_preimage Complex.reLm).starConvex (by simp [ha, hb])
  have h := spectralSubspace_smul_add_smul_one_eq_top_of_starConvex hS hB ht.1
    (sub_nonneg.2 ht.2) (add_sub_cancel t 1)
  rwa [mul_zero, zero_smul, add_zero, ← map_smul] at h

end Matrix
