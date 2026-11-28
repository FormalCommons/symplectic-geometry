/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Matrices of `J`-linear representations in a unitary basis

Let `V` be a real inner product space with an orthogonal almost complex structure `J`, made a
complex inner product space by `TauCeti.AlmostComplexStructure.complexInnerProductSpace`, and let
`b` be an orthonormal basis of that complex inner product space. A real-linear map of `V` that
commutes with `J` is `ℂ`-linear, so it has a complex matrix in `b`. This file reads a
representation by operators commuting with `J` in `b` as a homomorphism into `GL ι ℂ`.

## Main definitions and results

* `TauCeti.AlmostComplexStructure.complexLinearMap`: a real-linear map commuting with `J`, as a
  `ℂ`-linear map.
* `Representation.matrixOrthonormal`: a representation of a group by operators commuting with
  `J`, read in `b` as a homomorphism into `GL ι ℂ`, with entries `⟪b i, ρ g (b j)⟫_ℂ`
  (`Representation.coe_matrixOrthonormal_apply_apply`).
* `Representation.repr_apply_eq_matrixOrthonormal_mulVec`: the coordinates of `ρ g v` in `b` are
  the matrix of `g` times the coordinates of `v`.
* `Representation.matrixOrthonormal_mem_unitarySubgroup`: the matrix of an operator that preserves
  norms is unitary.

The matrix is Mathlib's star algebra equivalence `LinearMap.toMatrixOrthonormal` applied to the
operator read as a `ℂ`-linear map for the structure `J.complexInnerProductSpace hJ`
(`TauCeti.AlmostComplexStructure.complexLinearMap`, the counterpart of Tau Ceti's
`TauCeti.IsComplexLinearMap.toComplexLinearMap` for that structure, whose complex module Lean does
not identify with `J.complexModule` outside Tau Ceti), and unitarity is Mathlib's
`LinearIsometryEquiv.toMatrix_mem_unitaryGroup`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} (hJ : ∀ v, ‖J v‖ = ‖v‖)

/-- A real-linear map commuting with `J`, as a `ℂ`-linear map for the complex inner product
space structure `J.complexInnerProductSpace hJ`. -/
noncomputable def complexLinearMap {f : V →ₗ[ℝ] V} (hf : IsComplexLinearMap J J f) :
    letI := J.complexInnerProductSpace hJ
    V →ₗ[ℂ] V :=
  letI := J.complexInnerProductSpace hJ
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun z v ↦ by
      rw [RingHom.id_apply, complexInnerProductSpace_smul_def, complexInnerProductSpace_smul_def,
        map_add, map_smul, map_smul, (isComplexLinearMap_iff_apply J J f).1 hf] }

@[simp]
theorem complexLinearMap_apply {f : V →ₗ[ℝ] V} (hf : IsComplexLinearMap J J f) (v : V) :
    complexLinearMap hJ hf v = f v :=
  (rfl)

end TauCeti.AlmostComplexStructure

namespace Representation

open TauCeti TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} (hJ : ∀ v, ‖J v‖ = ‖v‖)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}

/-- The operators of a representation that commute with `J` are complex-linear. -/
theorem isComplexLinearMap_apply [Monoid K] {ρ : Representation ℝ K V}
    (hρ : ∀ g v, ρ g (J v) = J (ρ g v)) (g : K) :
    IsComplexLinearMap J J (ρ g) :=
  (isComplexLinearMap_iff_apply J J _).2 (hρ g)

variable [Group K]

/-- **A representation commuting with `J`, in a unitary basis.** For a representation `ρ` of a
group `K` on `V` whose operators commute with `J`, and an orthonormal basis `b` of `V` with the
complex inner product of `J`, the homomorphism `K →* GL ι ℂ` sending `g` to the matrix of `ρ g`
in `b`. -/
noncomputable def matrixOrthonormal (ρ : Representation ℝ K V)
    (hρ : ∀ g v, ρ g (J v) = J (ρ g v))
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) : K →* GL ι ℂ :=
  letI := J.complexInnerProductSpace hJ
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  MonoidHom.toHomUnits ((LinearMap.toMatrixOrthonormal b).toRingEquiv.toMonoidHom.comp
    { toFun g := complexLinearMap hJ (isComplexLinearMap_apply hρ g)
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' g k := LinearMap.ext fun v ↦ by simp })

variable {ρ : Representation ℝ K V} {hρ : ∀ g v, ρ g (J v) = J (ρ g v)}

/-- The matrix `ρ.matrixOrthonormal hJ hρ b g` is that of `ρ g`, read as a `ℂ`-linear map, in
`b`. -/
theorem coe_matrixOrthonormal_apply
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) (g : K) :
    letI := J.complexInnerProductSpace hJ
    haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
    (ρ.matrixOrthonormal hJ hρ b g : Matrix ι ι ℂ) =
      LinearMap.toMatrixOrthonormal b (complexLinearMap hJ (isComplexLinearMap_apply hρ g)) :=
  (rfl)

/-- The entries of `ρ.matrixOrthonormal hJ hρ b g` are `⟪b i, ρ g (b j)⟫_ℂ`. -/
theorem coe_matrixOrthonormal_apply_apply
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) (g : K) (i j : ι) :
    letI := J.complexInnerProductSpace hJ
    (ρ.matrixOrthonormal hJ hρ b g : Matrix ι ι ℂ) i j = inner ℂ (b i) (ρ g (b j)) := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  rw [coe_matrixOrthonormal_apply, LinearMap.toMatrixOrthonormal_apply_apply,
    complexLinearMap_apply]

/-- **Coordinates of the representation.** The coordinates in `b` of `ρ g v` are the matrix
`ρ.matrixOrthonormal hJ hρ b g` times the coordinates of `v`. -/
theorem repr_apply_eq_matrixOrthonormal_mulVec
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) (g : K) (v : V) :
    letI := J.complexInnerProductSpace hJ
    b.repr (ρ g v) =
      WithLp.toLp 2 ((ρ.matrixOrthonormal hJ hρ b g : Matrix ι ι ℂ) *ᵥ (b.repr v).ofLp) := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  let f := complexLinearMap hJ (isComplexLinearMap_apply hρ g)
  have hM : LinearMap.toMatrix b.toBasis b.toBasis f = LinearMap.toMatrixOrthonormal b f := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrixOrthonormal_apply_apply,
      b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply]
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f v
  have hv : ⇑(b.toBasis.repr v) = (b.repr v).ofLp := funext (b.coe_toBasis_repr_apply v)
  rw [hM, hv, complexLinearMap_apply] at h
  ext i
  rw [coe_matrixOrthonormal_apply, WithLp.ofLp_toLp, ← b.coe_toBasis_repr_apply]
  exact (congrFun h i).symm

/-- **Isometries give unitary matrices.** If `ρ g` preserves norms then
`ρ.matrixOrthonormal hJ hρ b g` lies in the unitary subgroup of `GL ι ℂ`. -/
theorem matrixOrthonormal_mem_unitarySubgroup
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {g : K}
    (hg : ∀ v, ‖ρ g v‖ = ‖v‖) :
    ρ.matrixOrthonormal hJ hρ b g ∈ unitarySubgroup (GL ι ℂ) := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  let e : V ≃ₗᵢ[ℂ] V :=
    LinearIsometry.toLinearIsometryEquiv
      ⟨complexLinearMap hJ (isComplexLinearMap_apply hρ g), hg⟩ rfl
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_matrixOrthonormal_apply,
    LinearMap.toMatrixOrthonormal_apply]
  exact e.toMatrix_mem_unitaryGroup b b

end Representation
