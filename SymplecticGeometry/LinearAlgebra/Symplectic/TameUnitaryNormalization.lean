/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.TameHermitian
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.LinearAlgebra.Complex.LinearIndependent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Unitary normalization of a complex frame for a tame pair

Let `ω`, a symplectic form on the real module `V`, tame a complex structure `J`, and let `F` be a
complex inner product space with an orthonormal basis `e` indexed by a finite linearly ordered
type. For a real-linear map `Φ₀ : F → V` that intertwines multiplication by `i` with `J`, this
file applies the complex Gram–Schmidt process, for the Hermitian product
`TauCeti.SymplecticForm.Tames.hermitianCore` of `(ω, J)`, to the vectors `Φ₀ (e k)`, and extends
the result complex linearly to `F`. When `Φ₀` is bijective, the result `Φ` is a bijection that
still intertwines `i` with `J`, and it carries the inner product of `F` to the Hermitian product.

Mathlib's `gramSchmidt` and `gramSchmidtNormed` need a normed group and an inner product space
structure on `V`; here these are the ones of `InnerProductSpace.Core.toNormedAddCommGroup` and
`InnerProductSpace.ofCore` for the Hermitian product, which are installed only inside the
definitions. The lemmas `TauCeti.SymplecticForm.Tames.gramSchmidt_eq_sub_sum` and
`TauCeti.SymplecticForm.Tames.gramSchmidtNormed_eq_smul` state the process with the Hermitian
product and the complex structure alone, so that later work, such as a regularity argument in a
parameter, never meets these structures.

## Main definitions and results

* `TauCeti.SymplecticForm.Tames.gramSchmidt` and `TauCeti.SymplecticForm.Tames.gramSchmidtNormed`:
  the complex Gram–Schmidt process for the Hermitian product of a tame pair, with its recursion
  `TauCeti.SymplecticForm.Tames.gramSchmidt_eq_sub_sum`, the normalization
  `TauCeti.SymplecticForm.Tames.gramSchmidtNormed_eq_smul` and the positivity of the squared norms
  `TauCeti.SymplecticForm.Tames.re_inner_gramSchmidt_self_pos`.
* `TauCeti.SymplecticForm.Tames.unitaryNormalization`: the unitary normalization `Φ` of `Φ₀`,
  with `TauCeti.SymplecticForm.Tames.unitaryNormalization_apply` and
  `TauCeti.SymplecticForm.Tames.unitaryNormalization_apply_basis`.
* `TauCeti.SymplecticForm.Tames.unitaryNormalization_I_smul`,
  `TauCeti.SymplecticForm.Tames.inner_unitaryNormalization` and
  `TauCeti.SymplecticForm.Tames.bijective_unitaryNormalization`: `Φ` intertwines `i` with `J`,
  carries the inner product of `F` to the Hermitian product, and is bijective.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

open Finset

namespace TauCeti.SymplecticForm.Tames

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The complex Gram–Schmidt process, without normalization, for the Hermitian product
`Tames.hermitianCore` of a tame pair `(ω, J)` on the complex vector space `(V, J)`. -/
noncomputable def gramSchmidt (h : ω.Tames J) (f : ι → V) (k : ι) : V :=
  letI := J.complexModule
  letI := h.hermitianCore.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore h.hermitianCore.toCore
  InnerProductSpace.gramSchmidt ℂ f k

/-- `Tames.gramSchmidt` is Mathlib's `gramSchmidt` for the inner product space structure of the
Hermitian product. -/
lemma gramSchmidt_def (h : ω.Tames J) (f : ι → V) :
    h.gramSchmidt f =
      letI := J.complexModule
      letI := h.hermitianCore.toNormedAddCommGroup
      letI := InnerProductSpace.ofCore h.hermitianCore.toCore
      InnerProductSpace.gramSchmidt ℂ f :=
  (rfl)

/-- The normalized complex Gram–Schmidt process for the Hermitian product `Tames.hermitianCore`
of a tame pair `(ω, J)` on the complex vector space `(V, J)`. -/
noncomputable def gramSchmidtNormed (h : ω.Tames J) (f : ι → V) (k : ι) : V :=
  letI := J.complexModule
  letI := h.hermitianCore.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore h.hermitianCore.toCore
  InnerProductSpace.gramSchmidtNormed ℂ f k

/-- `Tames.gramSchmidtNormed` is Mathlib's `gramSchmidtNormed` for the inner product space
structure of the Hermitian product. -/
lemma gramSchmidtNormed_def (h : ω.Tames J) (f : ι → V) :
    h.gramSchmidtNormed f =
      letI := J.complexModule
      letI := h.hermitianCore.toNormedAddCommGroup
      letI := InnerProductSpace.ofCore h.hermitianCore.toCore
      InnerProductSpace.gramSchmidtNormed ℂ f :=
  (rfl)

/-- **The Gram–Schmidt recursion for a tame pair**, written with the Hermitian product `⟪·, ·⟫`
and the complex structure of `J` only: the `k`-th output `g k` is
`f k - ∑ i < k, (⟪g i, f k⟫ / Re ⟪g i, g i⟫) • g i`. -/
theorem gramSchmidt_eq_sub_sum (h : ω.Tames J) (f : ι → V) (k : ι) :
    letI := J.complexModule
    h.gramSchmidt f k = f k - ∑ i ∈ Iio k,
      (@inner ℂ V h.hermitianCore.toInner (h.gramSchmidt f i) (f k) /
        ((@inner ℂ V h.hermitianCore.toInner (h.gramSchmidt f i) (h.gramSchmidt f i)).re : ℂ)) •
        h.gramSchmidt f i := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  refine eq_sub_of_add_eq (Eq.trans ?_ (InnerProductSpace.gramSchmidt_def'' ℂ f k).symm)
  refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
  rw [← RCLike.ofReal_pow, norm_sq_eq_re_inner (𝕜 := ℂ)]
  -- The inner product of `InnerProductSpace.ofCore` is the one of the core, by definition.
  rfl

/-- The normalized Gram–Schmidt outputs for a tame pair are the outputs of `Tames.gramSchmidt`
divided by the square roots `√(Re ⟪g k, g k⟫)` of their squared norms, a real scaling. -/
theorem gramSchmidtNormed_eq_smul (h : ω.Tames J) (f : ι → V) (k : ι) :
    letI := J.complexModule
    h.gramSchmidtNormed f k =
      (√(@inner ℂ V h.hermitianCore.toInner (h.gramSchmidt f k) (h.gramSchmidt f k)).re)⁻¹ •
        h.gramSchmidt f k := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  have := J.complexModule_isScalarTower
  rw [gramSchmidtNormed_def, InnerProductSpace.gramSchmidtNormed, ← RCLike.ofReal_inv,
    RCLike.real_smul_eq_coe_smul (K := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  -- The inner product of `InnerProductSpace.ofCore` is the one of the core, by definition.
  rfl

/-- If the vectors `f k` are linearly independent over `ℂ` for the complex structure of `J`, the
squared norms `Re ⟪g k, g k⟫` of the outputs of `Tames.gramSchmidt` are positive. -/
theorem re_inner_gramSchmidt_self_pos (h : ω.Tames J) {f : ι → V}
    (hf : letI := J.complexModule; LinearIndependent ℂ f) (k : ι) :
    letI := J.complexModule
    0 < (@inner ℂ V h.hermitianCore.toInner (h.gramSchmidt f k) (h.gramSchmidt f k)).re := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  have h0 := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℂ) k hf
  have : (0 : ℝ) < ‖InnerProductSpace.gramSchmidt ℂ f k‖ ^ 2 := by positivity
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at this
  exact this

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- The **unitary normalization** of a real-linear map `Φ₀ : F → V` for a tame pair `(ω, J)`
and an orthonormal basis `e` of `F`: the real-linear map `Φ` with
`Φ v = ∑ k, ⟪e k, v⟫ • u k`, where `u` is the normalized Gram–Schmidt process
`Tames.gramSchmidtNormed` applied to the vectors `Φ₀ (e k)` and `•` is the complex structure of
`J`. -/
noncomputable def unitaryNormalization (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) : F →ₗ[ℝ] V :=
  letI := J.complexModule
  haveI := J.complexModule_isScalarTower
  (e.toBasis.constr ℂ (h.gramSchmidtNormed fun k ↦ Φ₀ (e k))).restrictScalars ℝ

/-- The unitary normalization is `v ↦ ∑ k, ⟪e k, v⟫ • u k`, with `u k` the normalized
Gram–Schmidt outputs and `•` the complex structure of `J`. -/
theorem unitaryNormalization_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (v : F) :
    letI := J.complexModule
    h.unitaryNormalization e Φ₀ v =
      ∑ k, inner ℂ (e k) v • h.gramSchmidtNormed (fun i ↦ Φ₀ (e i)) k := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  rw [unitaryNormalization, LinearMap.restrictScalars_apply, Module.Basis.constr_apply_fintype]
  simp only [Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

/-- The unitary normalization sends the `k`-th vector of the basis `e` to the `k`-th normalized
Gram–Schmidt output of the vectors `Φ₀ (e i)`. -/
@[simp]
theorem unitaryNormalization_apply_basis (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (k : ι) :
    h.unitaryNormalization e Φ₀ (e k) = h.gramSchmidtNormed (fun i ↦ Φ₀ (e i)) k := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  rw [unitaryNormalization, LinearMap.restrictScalars_apply, ← e.coe_toBasis,
    Module.Basis.constr_basis]

/-- The unitary normalization is complex linear for the complex structure of `J`. -/
theorem unitaryNormalization_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (z : ℂ) (v : F) :
    letI := J.complexModule
    h.unitaryNormalization e Φ₀ (z • v) = z • h.unitaryNormalization e Φ₀ v := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  simp only [unitaryNormalization, LinearMap.restrictScalars_apply, map_smul]

/-- The unitary normalization intertwines multiplication by `i` on `F` with `J`. -/
theorem unitaryNormalization_I_smul (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ₀ : F →ₗ[ℝ] V) (v : F) :
    h.unitaryNormalization e Φ₀ (Complex.I • v) = J (h.unitaryNormalization e Φ₀ v) := by
  rw [unitaryNormalization_smul, J.complexModule_I_smul]

/-- If `Φ₀` is injective and intertwines multiplication by `i` with `J`, its unitary
normalization carries the inner product of `F` to the Hermitian product of `(ω, J)`. -/
theorem inner_unitaryNormalization (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : F →ₗ[ℝ] V} (hinj : Function.Injective Φ₀) (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (u v : F) :
    letI := J.complexModule
    @inner ℂ V h.hermitianCore.toInner (h.unitaryNormalization e Φ₀ u)
      (h.unitaryNormalization e Φ₀ v) = inner ℂ u v := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  have := J.complexModule_isScalarTower
  have hon : Orthonormal ℂ (h.gramSchmidtNormed (fun i ↦ Φ₀ (e i))) := by
    rw [gramSchmidtNormed_def]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal
      (Φ₀.linearIndependent_comp_of_map_I_smul hinj (fun v ↦ by rw [hΦ₀, J.complexModule_I_smul])
        e.toBasis.linearIndependent)
  rw [unitaryNormalization_apply, unitaryNormalization_apply, ← e.sum_inner_mul_inner u v]
  refine (hon.inner_sum _ _ univ).trans (sum_congr rfl fun k _ ↦ ?_)
  rw [inner_conj_symm]

/-- If `Φ₀` is bijective and intertwines multiplication by `i` with `J`, so is its unitary
normalization. -/
theorem bijective_unitaryNormalization (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : F →ₗ[ℝ] V} (hbij : Function.Bijective Φ₀) (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v)) :
    Function.Bijective (h.unitaryNormalization e Φ₀) := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  have hinj : Function.Injective (h.unitaryNormalization e Φ₀) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ by
      have := inner_unitaryNormalization h e hbij.1 hΦ₀ u u
      rw [hu] at this
      exact inner_self_eq_zero.1 (this.symm.trans (inner_zero_left _))
  -- Surjectivity follows by dimension, since `Φ₀` identifies `F` with `V` over `ℝ`.
  have : FiniteDimensional ℂ F := .of_basis e.toBasis
  have : FiniteDimensional ℝ F := .complexToReal F
  have : FiniteDimensional ℝ V := .equiv (LinearEquiv.ofBijective Φ₀ hbij)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective Φ₀ hbij).finrank_eq).1 hinj⟩

end TauCeti.SymplecticForm.Tames

end
