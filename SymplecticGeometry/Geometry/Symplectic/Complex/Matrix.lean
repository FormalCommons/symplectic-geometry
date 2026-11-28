/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Matrices of `J`-linear maps in a unitary basis

Let `V` be a real inner product space with an orthogonal almost complex structure `J`, made a
complex inner product space by `TauCeti.AlmostComplexStructure.complexInnerProductSpace`, and let
`b` be an orthonormal basis of that complex inner product space. A real-linear map of `V` that
commutes with `J` is `ℂ`-linear, so it has a complex matrix in `b`. This file gives that matrix,
its coordinates, and the matrix form of a representation by operators commuting with `J`.

## Main definitions and results

* `TauCeti.AlmostComplexStructure.complexLinearMap`: a real-linear map commuting with `J`, as a
  `ℂ`-linear map.
* `TauCeti.AlmostComplexStructure.toMatrixOrthonormal`: the matrix in `b` of a real-linear map
  commuting with `J`, with entries `⟪b i, f (b j)⟫_ℂ`
  (`TauCeti.AlmostComplexStructure.toMatrixOrthonormal_apply`).
* `TauCeti.AlmostComplexStructure.repr_apply_eq_mulVec`: the coordinates of `f v` are the matrix
  times the coordinates of `v`.
* `TauCeti.AlmostComplexStructure.toMatrixOrthonormal_mem_unitaryGroup`: in finite dimension, a
  map that also preserves norms has a unitary matrix.
* `ContRepresentation.matrixOrthonormal`: a representation of a group by operators commuting with
  `J`, read in `b` as a homomorphism into `GL ι ℂ`, with its coordinates
  (`ContRepresentation.repr_apply_eq_matrixOrthonormal_mulVec`) and its unitarity at isometric
  operators (`ContRepresentation.matrixOrthonormal_mem_unitarySubgroup`).

The matrix is Mathlib's `LinearMap.toMatrixOrthonormal` of the map read as a `ℂ`-linear map for
the structure `J.complexInnerProductSpace hJ`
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
  {ι : Type*} [Fintype ι] [DecidableEq ι]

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

/-- **The matrix of a `J`-linear map in a unitary basis.** For an orthonormal basis `b` of `V`
with the complex inner product of `J`, the matrix in `b` of a real-linear map `f` that commutes
with `J`, read as a `ℂ`-linear map. -/
noncomputable def toMatrixOrthonormal
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) : Matrix ι ι ℂ :=
  letI := J.complexInnerProductSpace hJ
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  LinearMap.toMatrixOrthonormal b (complexLinearMap hJ hf)

theorem toMatrixOrthonormal_def
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) :
    letI := J.complexInnerProductSpace hJ
    haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
    toMatrixOrthonormal hJ b hf = LinearMap.toMatrixOrthonormal b (complexLinearMap hJ hf) :=
  (rfl)

/-- The entries of the matrix of `f` in `b` are `⟪b i, f (b j)⟫_ℂ`. -/
theorem toMatrixOrthonormal_apply
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (i j : ι) :
    letI := J.complexInnerProductSpace hJ
    toMatrixOrthonormal hJ b hf i j = inner ℂ (b i) (f (b j)) := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  rw [toMatrixOrthonormal_def, LinearMap.toMatrixOrthonormal_apply_apply,
    complexLinearMap_apply]

/-- In real terms, the entries of the matrix of `f` in `b` are
`⟪b i, f (b j)⟫ + i ⟪J (b i), f (b j)⟫`. -/
theorem toMatrixOrthonormal_apply_eq_real_inner
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (i j : ι) :
    toMatrixOrthonormal hJ b hf i j =
      (⟪b i, f (b j)⟫_ℝ : ℂ) + Complex.I * (⟪J (b i), f (b j)⟫_ℝ : ℂ) := by
  rw [toMatrixOrthonormal_apply, complexInnerProductSpace_inner]

/-- **Coordinates of the image.** The coordinates of `f v` in `b` are the matrix of `f` in `b`
times the coordinates of `v`. -/
theorem repr_apply_eq_mulVec
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (v : V) :
    letI := J.complexInnerProductSpace hJ
    b.repr (f v) = WithLp.toLp 2 (toMatrixOrthonormal hJ b hf *ᵥ (b.repr v).ofLp) := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (complexLinearMap hJ hf) v
  have hv : ⇑(b.toBasis.repr v) = (b.repr v).ofLp := funext (b.coe_toBasis_repr_apply v)
  rw [hv] at h
  ext i
  rw [toMatrixOrthonormal_def, WithLp.ofLp_toLp, ← b.coe_toBasis_repr_apply,
    ← complexLinearMap_apply hJ hf]
  -- `LinearMap.toMatrixOrthonormal b` is `LinearMap.toMatrix b.toBasis b.toBasis` as a function.
  exact (congrFun h i).symm

/-- The matrix of `f` depends only on `f`. -/
theorem toMatrixOrthonormal_congr
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f g : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (hg : IsComplexLinearMap J J g) (h : f = g) :
    toMatrixOrthonormal hJ b hf = toMatrixOrthonormal hJ b hg := by
  subst h
  rfl

/-- The matrix of the identity is `1`. -/
@[simp]
theorem toMatrixOrthonormal_id
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V)
    (hf : IsComplexLinearMap J J LinearMap.id) :
    toMatrixOrthonormal hJ b hf = 1 := by
  let := J.complexInnerProductSpace hJ
  ext i j
  rw [toMatrixOrthonormal_apply, LinearMap.id_apply, b.inner_eq_ite, Matrix.one_apply]

/-- The matrix of a composite is the product of the matrices. -/
theorem toMatrixOrthonormal_comp
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f g : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (hg : IsComplexLinearMap J J g)
    (hfg : IsComplexLinearMap J J (f ∘ₗ g)) :
    toMatrixOrthonormal hJ b hfg = toMatrixOrthonormal hJ b hf * toMatrixOrthonormal hJ b hg := by
  let := J.complexInnerProductSpace hJ
  rw [toMatrixOrthonormal_def, toMatrixOrthonormal_def, toMatrixOrthonormal_def, ← map_mul]
  rfl

/-- **Isometries have unitary matrices.** In finite dimension, a real-linear map that commutes
with `J` and preserves norms has a unitary matrix in every unitary basis. -/
theorem toMatrixOrthonormal_mem_unitaryGroup [FiniteDimensional ℝ V]
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {f : V →ₗ[ℝ] V}
    (hf : IsComplexLinearMap J J f) (hn : ∀ v, ‖f v‖ = ‖v‖) :
    toMatrixOrthonormal hJ b hf ∈ unitaryGroup ι ℂ := by
  let := J.complexInnerProductSpace hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  let e : V ≃ₗᵢ[ℂ] V :=
    LinearIsometry.toLinearIsometryEquiv ⟨complexLinearMap hJ hf, hn⟩ rfl
  rw [toMatrixOrthonormal_def, LinearMap.toMatrixOrthonormal_apply]
  exact e.toMatrix_mem_unitaryGroup b b

end TauCeti.AlmostComplexStructure

namespace ContRepresentation

open TauCeti TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} (hJ : ∀ v, ‖J v‖ = ‖v‖)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Group K]

/-- The operators of a representation that commute with `J` are complex-linear. -/
theorem isComplexLinearMap_apply {π : ContRepresentation ℝ K V}
    (hπ : ∀ g v, π g (J v) = J (π g v)) (g : K) :
    IsComplexLinearMap J J (π g : V →ₗ[ℝ] V) :=
  (isComplexLinearMap_iff_apply J J _).2 (hπ g)

/-- **A representation commuting with `J`, in a unitary basis.** For a representation `π` of a
group `K` on `V` whose operators commute with `J`, and an orthonormal basis `b` of `V` with the
complex inner product of `J`, the homomorphism `K →* GL ι ℂ` sending `g` to the matrix of `π g`
in `b`. -/
noncomputable def matrixOrthonormal (π : ContRepresentation ℝ K V)
    (hπ : ∀ g v, π g (J v) = J (π g v))
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) : K →* GL ι ℂ :=
  MonoidHom.toHomUnits
    { toFun g := toMatrixOrthonormal hJ b (isComplexLinearMap_apply hπ g)
      map_one' := (toMatrixOrthonormal_congr hJ b _ _ (by rw [map_one]; rfl)).trans
        (toMatrixOrthonormal_id hJ b ((isComplexLinearMap_iff_apply J J _).2 fun _ ↦ rfl))
      map_mul' g k := (toMatrixOrthonormal_congr hJ b _
        ((isComplexLinearMap_apply hπ g).comp (isComplexLinearMap_apply hπ k))
        (by rw [map_mul]; rfl)).trans (toMatrixOrthonormal_comp hJ b _ _ _) }

variable {π : ContRepresentation ℝ K V} {hπ : ∀ g v, π g (J v) = J (π g v)}

/-- The matrix of `π.matrixOrthonormal hJ hπ b g` is that of `π g` in `b`. -/
@[simp]
theorem coe_matrixOrthonormal_apply
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) (g : K) :
    (π.matrixOrthonormal hJ hπ b g : Matrix ι ι ℂ) =
      toMatrixOrthonormal hJ b (isComplexLinearMap_apply hπ g) :=
  (rfl)

/-- **Coordinates of the representation.** The coordinates in `b` of `π g v` are the matrix
`π.matrixOrthonormal hJ hπ b g` times the coordinates of `v`. -/
theorem repr_apply_eq_matrixOrthonormal_mulVec
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) (g : K) (v : V) :
    letI := J.complexInnerProductSpace hJ
    b.repr (π g v) =
      WithLp.toLp 2 ((π.matrixOrthonormal hJ hπ b g : Matrix ι ι ℂ) *ᵥ (b.repr v).ofLp) := by
  rw [coe_matrixOrthonormal_apply]
  exact repr_apply_eq_mulVec hJ b _ v

/-- **Isometries give unitary matrices.** In finite dimension, if `π g` preserves norms then
`π.matrixOrthonormal hJ hπ b g` lies in the unitary subgroup of `GL ι ℂ`. -/
theorem matrixOrthonormal_mem_unitarySubgroup [FiniteDimensional ℝ V]
    (b : letI := J.complexInnerProductSpace hJ; OrthonormalBasis ι ℂ V) {g : K}
    (hg : ∀ v, ‖π g v‖ = ‖v‖) :
    π.matrixOrthonormal hJ hπ b g ∈ unitarySubgroup (GL ι ℂ) := by
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_matrixOrthonormal_apply]
  exact toMatrixOrthonormal_mem_unitaryGroup hJ b _ hg

end ContRepresentation
