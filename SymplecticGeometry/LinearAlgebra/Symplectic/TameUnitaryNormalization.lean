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
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Geometry.Symplectic.Complex.Module.Hom
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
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
* `TauCeti.SymplecticForm.Tames.unitaryNormalizationEquiv`: `Φ` as a real-linear isomorphism
  `F ≃L[ℝ] V`, when `Φ₀` is one and `F` is finite-dimensional.
* `TauCeti.SymplecticForm.Tames.gramSchmidt_transport`,
  `TauCeti.SymplecticForm.Tames.gramSchmidtNormed_transport` and
  `TauCeti.SymplecticForm.Tames.unitaryNormalization_transport`: the process and the unitary
  normalization commute with a real-linear isomorphism `T : V ≃ₗ[ℝ] W`, which carries `(ω, J)` to
  the transported pair `(ω.transport T, J.transport T)`. Since `T` is a complex-linear isometry
  between the two Hermitian products
  (`TauCeti.SymplecticForm.Tames.hermitianCore_inner_transport_apply`), the first two are
  Tau Ceti's `LinearIsometry.map_gramSchmidt` and `LinearIsometry.map_gramSchmidtNormed`, for
  the isometry `LinearMap.isometryOfInner`.
* `TauCeti.SymplecticForm.Tames.gramSchmidt_of_orthogonal`,
  `TauCeti.SymplecticForm.Tames.gramSchmidtNormed_of_orthonormal`,
  `TauCeti.SymplecticForm.Tames.unitaryNormalization_eq_self_of_orthonormal` and
  `TauCeti.SymplecticForm.Tames.unitaryNormalization_eq_self`: the process fixes a family that is
  already orthogonal, or orthonormal, for the Hermitian product, so `Φ = Φ₀` when `Φ₀` is
  already unitary. They follow from Mathlib's `InnerProductSpace.gramSchmidt_of_orthogonal`.
* `TauCeti.SymplecticForm.Compatible.tames_unitaryNormalization_eq_self`: for a compatible pair,
  `Φ = Φ₀` when `Φ₀` carries `Im ⟪·, ·⟫_ℂ` to `ω`, since such a `Φ₀` is unitary
  (`TauCeti.SymplecticForm.Compatible.hermitianCore_inner_apply_apply_eq_inner`, in
  `TameHermitian.lean`).
* `TauCeti.SymplecticForm.continuousWithinAt_gramSchmidt`,
  `TauCeti.SymplecticForm.continuousWithinAt_gramSchmidtNormed`,
  `TauCeti.SymplecticForm.continuousWithinAt_unitaryNormalization_apply` and
  `TauCeti.SymplecticForm.continuousWithinAt_unitaryNormalization`, with
  `TauCeti.SymplecticForm.continuousOn_unitaryNormalization` and
  `TauCeti.SymplecticForm.continuous_unitaryNormalization`: on a finite-dimensional real normed
  space, the process and the unitary normalization depend continuously on `(ω, J, Φ₀)`, where the
  vectors at the base point are linearly independent, or `Φ₀` is injective and intertwines `i`
  with `J` there. They rest on the continuity of the Hermitian product
  (`TauCeti.SymplecticForm.continuousWithinAt_hermitianCore_inner`) and of complex multiples
  (`TauCeti.AlmostComplexStructure.continuousWithinAt_complexModule_smul`) in the data.

The continuity proofs follow those of the manifold versions
`TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtAt`,
`TauCeti.SmoothTwoForm.contMDiffWithinAt_gramSchmidtNormedAt` and
`TauCeti.SmoothTwoForm.contMDiffWithinAt_unitaryNormalizationAt`
(`SymplecticGeometry/Geometry/Symplectic/Manifold/AlmostComplex/TameUnitaryNormalization.lean`):
induction along `TauCeti.SymplecticForm.Tames.gramSchmidt_eq_sub_sum`, then the normalization
`TauCeti.SymplecticForm.Tames.gramSchmidtNormed_eq_smul`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5, (2.5.23): the metric `(ω(v, J w) + ω(w, J v)) / 2` of a tame pair.
-/

public section

open Finset

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Tames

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

/-- The complex Gram–Schmidt process of a tame pair fixes a family that is orthogonal for the
Hermitian product `Tames.hermitianCore`. -/
theorem gramSchmidt_of_orthogonal (h : ω.Tames J) {f : ι → V}
    (hf : letI := J.complexModule
      Pairwise fun i j ↦ @inner ℂ V h.hermitianCore.toInner (f i) (f j) = 0) :
    h.gramSchmidt f = f := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  rw [gramSchmidt_def]
  -- The inner product of `InnerProductSpace.ofCore` is the one of the core, by definition.
  exact InnerProductSpace.gramSchmidt_of_orthogonal ℂ hf

/-- The normalized complex Gram–Schmidt process of a tame pair fixes a family that is
orthonormal for the Hermitian product `Tames.hermitianCore`. -/
theorem gramSchmidtNormed_of_orthonormal (h : ω.Tames J) {f : ι → V}
    (hf : letI := J.complexModule
      ∀ i j, @inner ℂ V h.hermitianCore.toInner (f i) (f j) = if i = j then 1 else 0) :
    h.gramSchmidtNormed f = f := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  funext k
  have hk : (@inner ℂ V h.hermitianCore.toInner (f k) (f k)).re = 1 := by simp [hf k k]
  rw [gramSchmidtNormed_eq_smul, h.gramSchmidt_of_orthogonal fun i j hij ↦ by simp [hf i j, hij],
    hk, Real.sqrt_one, inv_one, one_smul]

section Transport

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The complex Gram–Schmidt process commutes with a real-linear isomorphism `T : V ≃ₗ[ℝ] W`:
for the transported pair `(ω.transport T, J.transport T)`, the process applied to the vectors
`T (f i)` gives the images under `T` of the outputs for `(ω, J)` and the vectors `f i`. -/
theorem gramSchmidt_transport (h : ω.Tames J) (T : V ≃ₗ[ℝ] W) (f : ι → V) :
    (h.transport T).gramSchmidt (fun i ↦ T (f i)) = fun k ↦ T (h.gramSchmidt f k) := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  let := (J.transport T).complexModule
  let := (h.transport T).hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (h.transport T).hermitianCore.toCore
  rw [gramSchmidt_def, gramSchmidt_def]
  funext k
  -- `T` is a complex-linear isometry between the two Hermitian products. The inner products of
  -- `InnerProductSpace.ofCore` are those of the cores, by definition.
  exact ((J.isComplexLinearMap_transport T).toComplexLinearMap.isometryOfInner
    (h.hermitianCore_inner_transport_apply T)).map_gramSchmidt f k |>.symm

/-- The normalized complex Gram–Schmidt process commutes with a real-linear isomorphism
`T : V ≃ₗ[ℝ] W`: for the transported pair `(ω.transport T, J.transport T)`, the process applied
to the vectors `T (f i)` gives the images under `T` of the outputs for `(ω, J)` and the vectors
`f i`. -/
theorem gramSchmidtNormed_transport (h : ω.Tames J) (T : V ≃ₗ[ℝ] W) (f : ι → V) :
    (h.transport T).gramSchmidtNormed (fun i ↦ T (f i)) =
      fun k ↦ T (h.gramSchmidtNormed f k) := by
  let := J.complexModule
  let := h.hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore h.hermitianCore.toCore
  let := (J.transport T).complexModule
  let := (h.transport T).hermitianCore.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (h.transport T).hermitianCore.toCore
  rw [gramSchmidtNormed_def, gramSchmidtNormed_def]
  funext k
  -- As in `gramSchmidt_transport`.
  exact ((J.isComplexLinearMap_transport T).toComplexLinearMap.isometryOfInner
    (h.hermitianCore_inner_transport_apply T)).map_gramSchmidtNormed f k |>.symm

end Transport

variable [Fintype ι]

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

/-- The unitary normalization commutes with a real-linear isomorphism `T : V ≃ₗ[ℝ] W`: for the
transported pair `(ω.transport T, J.transport T)`, the unitary normalization of `T ∘ Φ₀` is `T`
after the unitary normalization of `Φ₀` for `(ω, J)`. -/
theorem unitaryNormalization_transport {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : ω.Tames J) (T : V ≃ₗ[ℝ] W) (e : OrthonormalBasis ι ℂ F) (Φ₀ : F →ₗ[ℝ] V) :
    (h.transport T).unitaryNormalization e ((T : V →ₗ[ℝ] W) ∘ₗ Φ₀) =
      (T : V →ₗ[ℝ] W) ∘ₗ h.unitaryNormalization e Φ₀ := by
  let := J.complexModule
  let := (J.transport T).complexModule
  ext v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, unitaryNormalization_apply,
    map_sum, h.gramSchmidtNormed_transport T fun i ↦ Φ₀ (e i)]
  exact sum_congr rfl fun k _ ↦
    ((J.isComplexLinearMap_transport T).map_complexModule_smul _ _).symm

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

section Equiv

variable [FiniteDimensional ℂ F] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V]

/-- The unitary normalization of a real-linear isomorphism `Φ : F ≃L[ℝ] V` that intertwines
multiplication by `i` with `J`, for the tame pair `(ω, J)` and the orthonormal basis `e`, as a
real-linear isomorphism (`TauCeti.SymplecticForm.Tames.bijective_unitaryNormalization`). -/
noncomputable def unitaryNormalizationEquiv (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (Complex.I • v) = J (Φ v)) : F ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (h.unitaryNormalization e Φ.toLinearMap)
    (h.bijective_unitaryNormalization e Φ.bijective hΦ)).toContinuousLinearEquiv

@[simp]
lemma unitaryNormalizationEquiv_apply (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    (Φ : F ≃L[ℝ] V) (hΦ : ∀ v, Φ (Complex.I • v) = J (Φ v)) (v : F) :
    h.unitaryNormalizationEquiv e Φ hΦ v = h.unitaryNormalization e Φ.toLinearMap v :=
  (rfl)

end Equiv

/-- **The unitary normalization of a unitary frame is itself.** If `Φ₀` intertwines
multiplication by `i` with `J` and carries the orthonormal basis `e` of `F` to a family that is
orthonormal for the Hermitian product of `(ω, J)`, then its unitary normalization is `Φ₀`. -/
theorem unitaryNormalization_eq_self_of_orthonormal (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : F →ₗ[ℝ] V} (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (hon : letI := J.complexModule
      ∀ i j, @inner ℂ V h.hermitianCore.toInner (Φ₀ (e i)) (Φ₀ (e j)) = if i = j then 1 else 0) :
    h.unitaryNormalization e Φ₀ = Φ₀ := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  have hI : ∀ v, Φ₀ (Complex.I • v) = Complex.I • Φ₀ v := fun v ↦ by
    rw [hΦ₀, J.complexModule_I_smul]
  ext v
  rw [unitaryNormalization_apply, h.gramSchmidtNormed_of_orthonormal hon]
  conv_rhs => rw [← e.sum_repr' v, ← LinearMap.coe_complexOfMapISmul Φ₀ hI, map_sum]
  simp only [map_smul, LinearMap.coe_complexOfMapISmul]

/-- If `Φ₀` intertwines multiplication by `i` with `J` and carries the inner product of `F` to
the Hermitian product of `(ω, J)`, then its unitary normalization is `Φ₀`, for every orthonormal
basis `e` of `F`. -/
theorem unitaryNormalization_eq_self (h : ω.Tames J) (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : F →ₗ[ℝ] V} (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (hinner : letI := J.complexModule
      ∀ u v, @inner ℂ V h.hermitianCore.toInner (Φ₀ u) (Φ₀ v) = inner ℂ u v) :
    h.unitaryNormalization e Φ₀ = Φ₀ :=
  h.unitaryNormalization_eq_self_of_orthonormal e hΦ₀ fun i j ↦ by
    rw [hinner, orthonormal_iff_ite.1 e.orthonormal]

end Tames

namespace Compatible

/-- **A unitary frame of a compatible pair is its own unitary normalization.** If `Φ₀ : F → V`
intertwines multiplication by `i` with `J` and carries the symplectic form `Im ⟪·, ·⟫_ℂ` of `F`
to `ω`, for a compatible pair `(ω, J)`, then its unitary normalization is `Φ₀`, for every
orthonormal basis `e` of `F`. -/
theorem tames_unitaryNormalization_eq_self [Fintype ι] (hc : ω.Compatible J)
    (e : OrthonormalBasis ι ℂ F) {Φ₀ : F →ₗ[ℝ] V} (hΦ₀ : ∀ v, Φ₀ (Complex.I • v) = J (Φ₀ v))
    (hω : ∀ u v, ω (Φ₀ u) (Φ₀ v) = imInnerSymplecticForm F u v) :
    hc.tames.unitaryNormalization e Φ₀ = Φ₀ :=
  hc.tames.unitaryNormalization_eq_self e hΦ₀ fun u v ↦ by
    rw [hc.tames_hermitianCore]
    exact hc.hermitianCore_inner_apply_apply_eq_inner hΦ₀ hω u v

end Compatible

end TauCeti.SymplecticForm

section Continuity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X}

namespace TauCeti.AlmostComplexStructure

/-- **Continuity of complex multiples for a family of complex structures.** If `c`, `v` and the
endomorphisms `J x` are continuous within `s` at `x₀`, then so is the multiple `c x • v x` for
the complex structure of `J x`. -/
theorem continuousWithinAt_complexModule_smul {J : X → AlmostComplexStructure V}
    (hJ : ContinuousWithinAt (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s x₀)
    {c : X → ℂ} {v : X → V} (hc : ContinuousWithinAt c s x₀) (hv : ContinuousWithinAt v s x₀) :
    ContinuousWithinAt (fun x ↦ letI := (J x).complexModule; c x • v x) s x₀ := by
  have hJv := hJ.clm_apply hv
  simp only [LinearMap.coe_toContinuousLinearMap'] at hJv
  simp only [complexModule_smul_def]
  exact (hc.re.smul hv).add (hc.im.smul hJv)

end TauCeti.AlmostComplexStructure

namespace TauCeti.SymplecticForm

variable {ω : X → SymplecticForm V} {J : X → AlmostComplexStructure V}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- **Continuity of the Hermitian products of a family of tame pairs.** If the forms `ω x`, read
as continuous bilinear maps, the endomorphisms `J x` and the vectors `v x`, `w x` are continuous
within `s` at `x₀`, then so is the Hermitian product of `v x` and `w x` for the tame pair
`(ω x, J x)`. -/
theorem continuousWithinAt_hermitianCore_inner (hτ : ∀ x, (ω x).Tames (J x))
    (hω : ContinuousWithinAt (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s x₀)
    (hJ : ContinuousWithinAt (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s x₀)
    {v w : X → V} (hv : ContinuousWithinAt v s x₀) (hw : ContinuousWithinAt w s x₀) :
    ContinuousWithinAt (fun x ↦ letI := (J x).complexModule
      @inner ℂ V (hτ x).hermitianCore.toInner (v x) (w x)) s x₀ := by
  have happ {a : X → V} (ha : ContinuousWithinAt a s x₀) :
      ContinuousWithinAt (fun x ↦ J x (a x)) s x₀ := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using hJ.clm_apply ha
  have hev {a b : X → V} (ha : ContinuousWithinAt a s x₀) (hb : ContinuousWithinAt b s x₀) :
      ContinuousWithinAt (fun x ↦ ω x (a x) (b x)) s x₀ := by
    simpa only [LinearMap.toContinuousBilinearMap_apply] using (hω.clm_apply ha).clm_apply hb
  simp only [Tames.hermitianCore_inner]
  exact (((hev hv (happ hw)).add (hev hw (happ hv))).div_const 2).ofReal.add
    (continuousWithinAt_const.mul
      (((hev hv hw).add (hev (happ hv) (happ hw))).div_const 2).ofReal)

variable (hτ : ∀ x, (ω x).Tames (J x))
  (hω : ContinuousWithinAt (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s x₀)
  (hJ : ContinuousWithinAt (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s x₀)
include hω hJ

/-- **Continuity of the Gram–Schmidt process for a family of tame pairs.** If the forms `ω x`,
read as continuous bilinear maps, the endomorphisms `J x` and the vectors `f i x` are continuous
within `s` at `x₀`, and the vectors `f i x₀` are linearly independent over `ℂ` for the complex
structure of `J x₀`, then each output `Tames.gramSchmidt` of the vectors `f i x` for the tame
pair `(ω x, J x)` is continuous within `s` at `x₀`. -/
theorem continuousWithinAt_gramSchmidt {f : ι → X → V}
    (hf : ∀ i, ContinuousWithinAt (f i) s x₀)
    (hli : letI := (J x₀).complexModule; LinearIndependent ℂ fun i ↦ f i x₀) (j : ι) :
    ContinuousWithinAt (fun x ↦ (hτ x).gramSchmidt (fun i ↦ f i x) j) s x₀ := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    -- The coefficient of the `i`-th output in the recursion for the `j`-th one.
    have hc (i : ι) (hi : i < j) : ContinuousWithinAt (fun x ↦
        letI := (J x).complexModule
        @inner ℂ V (hτ x).hermitianCore.toInner ((hτ x).gramSchmidt (fun i ↦ f i x) i) (f j x) /
          ((@inner ℂ V (hτ x).hermitianCore.toInner ((hτ x).gramSchmidt (fun i ↦ f i x) i)
            ((hτ x).gramSchmidt (fun i ↦ f i x) i)).re : ℂ)) s x₀ := by
      exact (continuousWithinAt_hermitianCore_inner hτ hω hJ (ih i hi) (hf j)).div
        (continuousWithinAt_hermitianCore_inner hτ hω hJ (ih i hi) (ih i hi)).re.ofReal
        (Complex.ofReal_ne_zero.2 ((hτ x₀).re_inner_gramSchmidt_self_pos hli i).ne')
    refine ((hf j).sub (tendsto_finsetSum (Iio j) fun i hi ↦
      AlmostComplexStructure.continuousWithinAt_complexModule_smul hJ (hc i (mem_Iio.1 hi))
        (ih i (mem_Iio.1 hi)))).congr (fun x _ ↦ ?_) ?_ <;>
    exact Tames.gramSchmidt_eq_sub_sum _ _ j

/-- **Continuity of the normalized Gram–Schmidt process for a family of tame pairs.** Under the
hypotheses of `TauCeti.SymplecticForm.continuousWithinAt_gramSchmidt`, each normalized output
`Tames.gramSchmidtNormed` of the vectors `f i x` for the tame pair `(ω x, J x)` is continuous
within `s` at `x₀`. -/
theorem continuousWithinAt_gramSchmidtNormed {f : ι → X → V}
    (hf : ∀ i, ContinuousWithinAt (f i) s x₀)
    (hli : letI := (J x₀).complexModule; LinearIndependent ℂ fun i ↦ f i x₀) (j : ι) :
    ContinuousWithinAt (fun x ↦ (hτ x).gramSchmidtNormed (fun i ↦ f i x) j) s x₀ := by
  have hg := continuousWithinAt_gramSchmidt hτ hω hJ hf hli j
  have hpos := (hτ x₀).re_inner_gramSchmidt_self_pos hli j
  have hre := (continuousWithinAt_hermitianCore_inner hτ hω hJ hg hg).re
  refine ((hre.sqrt.inv₀ (Real.sqrt_pos.2 hpos).ne').smul hg).congr (fun x _ ↦ ?_) ?_ <;>
  exact Tames.gramSchmidtNormed_eq_smul _ _ j

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

/-- **Continuity of the unitary normalization for a family of tame pairs, on each vector.** If
the forms `ω x`, read as continuous bilinear maps, the endomorphisms `J x` and the vectors
`Φ₀ x v` are continuous within `s` at `x₀`, and `Φ₀ x₀` is injective with
`Φ₀ x₀ (i • v) = J x₀ (Φ₀ x₀ v)`, then for each `v` the vector `Φ x v` is continuous within `s`
at `x₀`, where `Φ x` is the unitary normalization `Tames.unitaryNormalization` of `Φ₀ x` for the
tame pair `(ω x, J x)`. -/
theorem continuousWithinAt_unitaryNormalization_apply (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : X → F →ₗ[ℝ] V} (hΦ : ∀ v, ContinuousWithinAt (fun x ↦ Φ₀ x v) s x₀)
    (hinj : Function.Injective (Φ₀ x₀)) (hΦ₀ : ∀ v, Φ₀ x₀ (Complex.I • v) = J x₀ (Φ₀ x₀ v))
    (v : F) :
    ContinuousWithinAt (fun x ↦ (hτ x).unitaryNormalization e (Φ₀ x) v) s x₀ := by
  have hli := letI := (J x₀).complexModule
    haveI := (J x₀).complexModule_isScalarTower
    (Φ₀ x₀).linearIndependent_comp_of_map_I_smul hinj
      (fun v ↦ by rw [hΦ₀, (J x₀).complexModule_I_smul]) e.toBasis.linearIndependent
  refine ContinuousWithinAt.congr (tendsto_finsetSum univ fun k _ ↦
    AlmostComplexStructure.continuousWithinAt_complexModule_smul hJ
      (continuousWithinAt_const (b := inner ℂ (e k) v))
      (continuousWithinAt_gramSchmidtNormed hτ hω hJ (f := fun i x ↦ Φ₀ x (e i))
        (fun i ↦ hΦ (e i)) hli k)) (fun x _ ↦ ?_) ?_ <;>
  exact Tames.unitaryNormalization_apply _ e _ v

variable [FiniteDimensional ℂ F]

/-- **Continuity of the unitary normalization for a family of tame pairs.** If the forms `ω x`,
read as continuous bilinear maps, the endomorphisms `J x` and the maps `Φ₀ x : F →L[ℝ] V` are
continuous within `s` at `x₀`, and `Φ₀ x₀` is injective with `Φ₀ x₀ (i • v) = J x₀ (Φ₀ x₀ v)`,
then the unitary normalization `Tames.unitaryNormalization` of `Φ₀ x` for the tame pair
`(ω x, J x)`, read in `F →L[ℝ] V`, is continuous within `s` at `x₀`. -/
theorem continuousWithinAt_unitaryNormalization (e : OrthonormalBasis ι ℂ F)
    {Φ₀ : X → F →L[ℝ] V} (hΦ : ContinuousWithinAt Φ₀ s x₀) (hinj : Function.Injective (Φ₀ x₀))
    (hΦ₀ : ∀ v, Φ₀ x₀ (Complex.I • v) = J x₀ (Φ₀ x₀ v)) :
    ContinuousWithinAt (fun x ↦
      ((hτ x).unitaryNormalization e (Φ₀ x).toLinearMap).toContinuousLinearMap) s x₀ := by
  refine continuousWithinAt_clm_apply.2 fun v ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap']
  exact continuousWithinAt_unitaryNormalization_apply hτ hω hJ e
    (fun v ↦ hΦ.clm_apply continuousWithinAt_const) hinj hΦ₀ v

end TauCeti.SymplecticForm

namespace TauCeti.SymplecticForm

variable {ω : X → SymplecticForm V} {J : X → AlmostComplexStructure V}
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Continuity of the unitary normalization for a family of tame pairs, on a set.** If the
forms `ω x`, read as continuous bilinear maps, the endomorphisms `J x` and the maps
`Φ₀ x : F →L[ℝ] V` are continuous on `s`, and on `s` each `Φ₀ x` is injective with
`Φ₀ x (i • v) = J x (Φ₀ x v)`, then the unitary normalizations `Tames.unitaryNormalization` of the
`Φ₀ x`, read in `F →L[ℝ] V`, are continuous on `s`. -/
theorem continuousOn_unitaryNormalization (hτ : ∀ x, (ω x).Tames (J x))
    (e : OrthonormalBasis ι ℂ F)
    (hω : ContinuousOn (fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap) s)
    (hJ : ContinuousOn (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) s)
    {Φ₀ : X → F →L[ℝ] V} (hΦ : ContinuousOn Φ₀ s) (hinj : ∀ x ∈ s, Function.Injective (Φ₀ x))
    (hΦ₀ : ∀ x ∈ s, ∀ v, Φ₀ x (Complex.I • v) = J x (Φ₀ x v)) :
    ContinuousOn (fun x ↦
      ((hτ x).unitaryNormalization e (Φ₀ x).toLinearMap).toContinuousLinearMap) s :=
  fun x hx ↦ continuousWithinAt_unitaryNormalization hτ (hω x hx) (hJ x hx) e (hΦ x hx)
    (hinj x hx) (hΦ₀ x hx)

/-- **Continuity of the unitary normalization for a family of tame pairs.** If the forms `ω x`,
read as continuous bilinear maps, the endomorphisms `J x` and the maps `Φ₀ x : F →L[ℝ] V` are
continuous, and each `Φ₀ x` is injective with `Φ₀ x (i • v) = J x (Φ₀ x v)`, then the unitary
normalizations `Tames.unitaryNormalization` of the `Φ₀ x`, read in `F →L[ℝ] V`, are
continuous. -/
theorem continuous_unitaryNormalization (hτ : ∀ x, (ω x).Tames (J x))
    (e : OrthonormalBasis ι ℂ F)
    (hω : Continuous fun x ↦ (ω x).toBilinForm.toContinuousBilinearMap)
    (hJ : Continuous fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    {Φ₀ : X → F →L[ℝ] V} (hΦ : Continuous Φ₀) (hinj : ∀ x, Function.Injective (Φ₀ x))
    (hΦ₀ : ∀ x v, Φ₀ x (Complex.I • v) = J x (Φ₀ x v)) :
    Continuous fun x ↦
      ((hτ x).unitaryNormalization e (Φ₀ x).toLinearMap).toContinuousLinearMap := by
  rw [← continuousOn_univ] at hω hJ hΦ ⊢
  exact continuousOn_unitaryNormalization hτ e hω hJ hΦ (fun x _ ↦ hinj x) fun x _ ↦ hΦ₀ x

end TauCeti.SymplecticForm

end Continuity

end
