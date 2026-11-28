/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceRepresentation
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stabilizer
public import SymplecticGeometry.Geometry.Symplectic.Complex.Matrix
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import SymplecticGeometry.Geometry.Lie.Subgroup.Unitary.LieAlgebra
import TauCeti.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The representation on the complex orbit normal space in a unitary basis

In the setting of `SymplecticGeometry.IsComplexifiedAction.sliceRepresentation`, let `S` be the
complex orbit normal space at a zero `x` of the moment map. The structure `J x` restricts to `S`
(`SymplecticGeometry.complexOrbitNormalAlmostComplex`) and preserves norms there, so it makes `S`
a complex inner product space (`SymplecticGeometry.complexOrbitNormalInnerProductSpace`). For an
orthonormal basis `b` of that space, this file reads the representation of the identity component
`Gc₀` of the stabilizer of `x` in `Gc` on `S` as a smooth homomorphism into `GL ι ℂ`
(`SymplecticGeometry.IsComplexifiedAction.sliceMatrix`), the form of a representation that
`SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_smul_zero` takes. This is the matrix form of
the action of `Gc₀` on the slice in Step 4 of the proof of Theorem 12.5 of
[GeorgoulasRobbinSalamon2021].

Each entry of the matrix is a real-linear function of `g ↦ dg_x (b j)`, which is smooth by
`SymplecticGeometry.IsComplexifiedAction.contMDiff_sliceRepresentation_apply`. The elements of the
identity component of the stabilizer of `x` in `G` act on `S` by isometries
(`SymplecticGeometry.isUnitary_tangentRepresentation`), so their matrices are unitary.

The derivative at `1` of `g ↦` the matrix of `g` is complex linear for the complex structure of
the Lie algebra of `Gc₀` (`SymplecticGeometry.IsComplexifiedAction.stabilizerComplexification`).
It is computed along exponential lines: in the direction `Z`, the entries of the derivative are
those of the linearized isotropy action `A_ξ` of the image `ξ` of `Z` in the Lie algebra of `Gc`
(`TauCeti.hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply`), and `A_{C.cplx ξ} = J x ∘ A_ξ`
(`SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx`), which in the
basis `b` is multiplication by `Complex.I`. This is the hypothesis on the derivative of the
representation in `SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_smul_zero`.

The statements are for a given basis `b`, so the case `S = 0` needs no special treatment.

## Main results

* `SymplecticGeometry.IsComplexifiedAction.sliceMatrix`: the matrix of the representation of
  `Gc₀` on `S` in `b`, as a smooth homomorphism `Gc₀ → GL ι ℂ`.
* `SymplecticGeometry.IsComplexifiedAction.matrixOrthonormal_sliceRepresentation_apply_apply`: its
  entries, in terms of the real inner product of `T_x M`.
* `SymplecticGeometry.IsComplexifiedAction.repr_sliceRepresentation_apply`: the coordinates of
  `dg_x v` in `b` are the matrix of `g` times those of `v`.
* `SymplecticGeometry.IsComplexifiedAction.sliceMatrix_toHom_mem_unitarySubgroup`: the image of the
  identity component of the stabilizer of `x` in `G` consists of unitary matrices.
* `SymplecticGeometry.IsComplexifiedAction.mfderiv_sliceMatrix_one_cplx`: the derivative at `1` of
  the matrix in the direction `cplx Z` is `Complex.I` times that in the direction `Z`.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, proof of Theorem 12.5,
  Step 4.
-/

public section

open Set Manifold MulAction TauCeti TauCeti.Lie _root_.Bundle
open scoped Manifold ContDiff RealInnerProductSpace Matrix Matrix.Norms.Operator
  TauCeti.Lie.MatrixUnitary

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

variable {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc] [IsTopologicalGroup Gc]
  [I'.Boundaryless] [T2Space M] [MulAction Gc M] [ContMDiffSMul IC I' ∞ Gc M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {C : LieComplexification I G IC Gc}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {h : IsComplexifiedAction C J} {hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x}
  {hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)} {hJi : J.IsIntegrable}
  {hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
    mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
      J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v)}
  {x : M} {hx : μ x = 0} {hK : IsCompact (stabilizer G x : Set G)}
  {hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ}

/-- **The entries of the matrix of the representation on the complex orbit normal space.** In an
orthonormal basis `b` of the complex orbit normal space, with the complex inner product of `J x`,
the entry `(i, j)` of the matrix of `dg_x` is `⟪b i, dg_x (b j)⟫ + i ⟪J x (b i), dg_x (b j)⟫`, in
terms of the real inner product of `T_x M`. -/
theorem IsComplexifiedAction.matrixOrthonormal_sliceRepresentation_apply_apply
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x))
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (i j : ι) :
    ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) i j =
      (⟪((b i : complexOrbitNormal I G J x) : TangentSpace I' x),
          (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g (b j) : TangentSpace I' x)⟫ : ℂ) +
        Complex.I * (⟪J x (b i),
          (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g (b j) : TangentSpace I' x)⟫ : ℂ) := by
  -- `rw` cannot match here: the operators of the `abbrev` `ContRepresentation.toRepresentation`
  -- are those of the original only up to unfolding it.
  refine (Representation.coe_matrixOrthonormal_apply_apply _ b g i j).trans ?_
  rw [AlmostComplexStructure.complexInnerProductSpace_inner, Submodule.coe_inner,
    Submodule.coe_inner, coe_complexOrbitNormalAlmostComplex_apply,
    ContRepresentation.toRepresentation_apply]

variable (h hμ hg hJi hJG hx hK hσG) in
/-- **Smoothness of the matrix of the representation on the complex orbit normal space.** For the
Lie group structure of `Gc₀` as a closed subgroup, the matrix of `dg_x` in an orthonormal basis `b`
of the complex orbit normal space, with the complex inner product of `J x`, is smooth in `g`. -/
theorem IsComplexifiedAction.contMDiff_matrixOrthonormal_sliceRepresentation
    [FiniteDimensional ℝ EC]
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) :
    let _ := (EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I'
      x).chartedSpace
    ContMDiff 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
        (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, Matrix ι ι ℂ) ∞
      fun g ↦ ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) := by
  let d := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
  let _ := d.chartedSpace
  dsimp only
  -- The entry `(i, j)` is a real-linear function of `dg_x (b j)`.
  let Φ (i : ι) : E' →ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap ∘ₗ
        (innerₛₗ ℝ ((b i : complexOrbitNormal I G J x) : TangentSpace I' x) : E' →ₗ[ℝ] ℝ) +
      Complex.I • Complex.ofRealCLM.toLinearMap ∘ₗ
        (innerₛₗ ℝ (J x (b i)) : E' →ₗ[ℝ] ℝ)
  have hentry (i j : ι) : ContMDiff 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
      (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, ℂ) ∞
      fun g ↦ ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) i j := by
    refine ((Φ i).toContinuousLinearMap.contDiff.contMDiff.comp
      (h.contMDiff_sliceRepresentation_apply (hμ := hμ) (hg := hg) (hJi := hJi) (hJG := hJG)
        (hx := hx) (hK := hK) (hσG := hσG) (b j))).congr fun g ↦ ?_
    rw [h.matrixOrthonormal_sliceRepresentation_apply_apply]
    -- Both sides are `Φ i` applied to `dg_x (b j)`, the right one read in `E'`.
    rfl
  let L := (Matrix.ofLinearEquiv ℝ (m := ι) (n := ι) (α := ℂ)).toContinuousLinearEquiv
  refine (L.contDiff.contMDiff.comp (contMDiff_pi_module_iff.2 fun i ↦
    contMDiff_pi_module_iff.2 fun j ↦ hentry i j)).congr fun g ↦ ?_
  -- `Matrix.ofLinearEquiv` is the identity on the underlying functions.
  rfl

/-- **The representation on the complex orbit normal space in a unitary basis.** In the setting of
`IsComplexifiedAction.sliceRepresentation`, let `b` be an orthonormal basis of the complex orbit
normal space `S` at `x`, with the complex inner product of `J x`
(`complexOrbitNormalInnerProductSpace`). Then `g ↦` the matrix of `dg_x` on `S` in `b` is a smooth
homomorphism from the identity component `Gc₀` of the stabilizer of `x` in `Gc`, with the Lie
group structure of a closed subgroup, to `GL ι ℂ`. -/
noncomputable def IsComplexifiedAction.sliceMatrix [FiniteDimensional ℝ EC]
    (h : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
      mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v))
    (hx : μ x = 0) (hK : IsCompact (stabilizer G x : Set G))
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) :
    let _ := (EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I'
      x).chartedSpace
    ContMDiffMonoidMorphism 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
        (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, Matrix ι ι ℂ) ∞
      (stabilizer Gc x).ambientConnectedComponentOfOne (GL ι ℂ) :=
  let _ := (EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I'
    x).chartedSpace
  { toMonoidHom :=
      (h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
      (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
      h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b
    contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (h.contMDiff_matrixOrthonormal_sliceRepresentation (hμ := hμ) (hg := hg) (hJi := hJi)
        (hJG := hJG) (hx := hx) (hK := hK) (hσG := hσG) b) }

variable [FiniteDimensional ℝ EC]
  {b : letI := complexOrbitNormalInnerProductSpace I G hg x;
    OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)}

/-- The matrix of `IsComplexifiedAction.sliceMatrix` at `g` is that of `dg_x` on the complex orbit
normal space in `b`. -/
theorem IsComplexifiedAction.coe_sliceMatrix_apply
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) :
    (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ) =
      ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) :=
  (rfl)

/-- **Coordinates of the representation on the complex orbit normal space.** The coordinates in
`b` of `dg_x v` are the matrix `IsComplexifiedAction.sliceMatrix` of `g` times those of `v`, so
norms in the complex orbit normal space are the Euclidean norms of the coordinates. -/
theorem IsComplexifiedAction.repr_sliceRepresentation_apply
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (v : complexOrbitNormal I G J x) :
    letI := complexOrbitNormalInnerProductSpace I G hg x
    b.repr (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v) =
      WithLp.toLp 2
        ((h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ) *ᵥ (b.repr v).ofLp) := by
  rw [h.coe_sliceMatrix_apply]
  -- `ContRepresentation.toRepresentation` is an `abbrev`, with the operators of the original.
  exact Representation.repr_apply_eq_matrixOrthonormal_mulVec
    (ρ := (h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation) _ b g v

variable [T2Space G] [IsTopologicalGroup G] [I.Boundaryless] [IC.Boundaryless]
  [BoundarylessManifold I' M]

/-- **The compact part acts by unitary matrices.** Let `H₀` be the identity component of the
stabilizer of `x` in `G`, and `Gc₀` that in `Gc`, a complexification of `H₀`
(`IsComplexifiedAction.stabilizerComplexification`). Then for `u` in `H₀`, the matrix
`IsComplexifiedAction.sliceMatrix` of the image of `u` in `Gc₀` is unitary: `u` acts on the complex
orbit normal space by an isometry (`SymplecticGeometry.isUnitary_tangentRepresentation`). -/
theorem IsComplexifiedAction.sliceMatrix_toHom_mem_unitarySubgroup
    (u : (stabilizer G x).ambientConnectedComponentOfOne) :
    let dH := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer I G I' x
    let dK := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
    let _ := dH.chartedSpace
    let _ := dK.chartedSpace
    let _ := dH.lieGroup
    let _ := dK.lieGroup
    h.sliceMatrix hμ hg hJi hJG hx hK hσG b ((h.stabilizerComplexification hμ hg hx).toHom u) ∈
      unitarySubgroup (GL ι ℂ) := by
  intro dH dK _ _ _ _
  refine Representation.matrixOrthonormal_mem_unitarySubgroup
    (ρ := (h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation) _ b fun v ↦ ?_
  rw [ContRepresentation.toRepresentation_apply]
  have hu : (u : G) ∈ stabilizer G x :=
    (stabilizer G x).ambientConnectedComponentOfOne_le u.property
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  have hU := (isUnitary_tangentRepresentation (I := I) hd hσG (fun g _ v ↦ hJG g x v)
    hg).norm_map ⟨u, hu⟩ v
  rw [tangentRepresentation_apply] at hU
  -- The image of `u` in `Gc₀` acts on `M` as `u` does.
  have hfun : (fun y : M ↦ (((h.stabilizerComplexification hμ hg hx).toHom u :
      (stabilizer Gc x).ambientConnectedComponentOfOne) : Gc) • y) = fun y ↦ (u : G) • y := by
    funext y
    rw [h.stabilizerComplexification_toHom, ContMDiffMonoidMorphism.coe_restrict_apply,
      h.toHom_smul]
  rw [← Submodule.norm_coe v, ← Submodule.norm_coe, h.coe_sliceRepresentation_apply, hfun]
  exact hU

/-- **The matrix of the representation on the complex orbit normal space has complex derivative
at `1`.** Let `Gc₀` be the identity component of the stabilizer of `x` in `Gc`, a
complexification of that of the stabilizer of `x` in `G`
(`IsComplexifiedAction.stabilizerComplexification`), with complex structure `cplx` on its Lie
algebra. Then the derivative at `1` of `g ↦` the matrix `IsComplexifiedAction.sliceMatrix` of `g`
is complex linear: in the direction `cplx Z` it is `Complex.I` times that in the direction `Z`. -/
theorem IsComplexifiedAction.mfderiv_sliceMatrix_one_cplx :
    let dH := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer I G I' x
    let dK := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
    let _ := dH.chartedSpace
    let _ := dK.chartedSpace
    let _ := dH.lieGroup
    let _ := dK.lieGroup
    ∀ Z : GroupLieAlgebra 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
        (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule)
        (stabilizer Gc x).ambientConnectedComponentOfOne,
    mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
        (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, Matrix ι ι ℂ)
        (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) 1
        ((h.stabilizerComplexification hμ hg hx).cplx Z) =
      Complex.I • (show Matrix ι ι ℂ from
        mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC)
          (stabilizer Gc x).ambientConnectedComponentOfOne).toSubmodule) 𝓘(ℝ, Matrix ι ι ℂ)
          (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) 1 Z) := by
  intro dH dK _ _ _ _ Z
  let Gc₀ := (stabilizer Gc x).ambientConnectedComponentOfOne
  let EC₀ := (lieSubalgebraOfSubgroup (I := IC) Gc₀).toSubmodule
  -- The entry `(i, j)` of the matrix of `g` is `Φ i (dg_x (b j))`.
  let Φ (i : ι) : E' →L[ℝ] ℂ :=
    Complex.ofRealCLM ∘L
        (innerSL ℝ ((b i : complexOrbitNormal I G J x) : TangentSpace I' x) : E' →L[ℝ] ℝ) +
      Complex.I • Complex.ofRealCLM ∘L (innerSL ℝ (J x (b i)) : E' →L[ℝ] ℝ)
  let L := (Matrix.ofLinearEquiv ℝ (m := ι) (n := ι) (α := ℂ)).toContinuousLinearEquiv
  have hentry (g : Gc₀) : (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ) =
      L fun i j ↦ Φ i (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g (b j) :
        TangentSpace I' x) := by
    ext i j
    rw [h.coe_sliceMatrix_apply, h.matrixOrthonormal_sliceRepresentation_apply_apply]
    -- Both sides are `Φ i` applied to `dg_x (b j)`, the right one read in `E'`, and `L` is the
    -- identity on the underlying functions.
    rfl
  have hd : MDifferentiableAt 𝓘(ℝ, EC₀) 𝓘(ℝ, Matrix ι ι ℂ)
      (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) 1 :=
    ((h.contMDiff_matrixOrthonormal_sliceRepresentation hμ hg hJi hJG hx hK hσG b).mdifferentiable
      (by simp)) 1
  -- The derivative in the direction `W` is that along the exponential line of `W`, on which the
  -- entries are given by the derivatives of `d(exp (t ξ))_x`, `ξ` the image of `W` in `Gc`.
  have hderiv (W : GroupLieAlgebra 𝓘(ℝ, EC₀) Gc₀) :
      mfderiv 𝓘(ℝ, EC₀) 𝓘(ℝ, Matrix ι ι ℂ)
        (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) 1 W =
      L fun i j ↦ Φ i (isotropyLinearization I' x
        ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC W,
          (dK.range_groupLieAlgebraMap_subtype_stabilizer (I' := I')).le
            (LinearMap.mem_range_self _ W)⟩
        ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)) := by
    refine (hd.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero W).unique ?_
    simp only [hentry]
    refine L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦
      (Φ i).hasFDerivAt.comp_hasDerivAt _ ?_)
    have hexp (t : ℝ) : (h.sliceRepresentation hμ hg hJi hJG hx hK hσG
        (mulInvariantExp (t • W)) (b j) : TangentSpace I' x) =
        mfderiv I' I' (fun y : M ↦ mulInvariantExp
          (t • Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC W) • y) x (b j) := by
      rw [h.coe_sliceRepresentation_apply, dK.coe_mulInvariantExp, map_smul]
    simp only [hexp]
    exact hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply (I := IC) (G := Gc)
      ⟨_, (dK.range_groupLieAlgebraMap_subtype_stabilizer (I' := I')).le
        (LinearMap.mem_range_self _ W)⟩ _
  rw [hderiv, hderiv]
  have hA := h.isotropyLinearization_of_coe_eq_cplx (x := x)
    (ζ := ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC Z,
      (dK.range_groupLieAlgebraMap_subtype_stabilizer (I' := I')).le
        (LinearMap.mem_range_self _ Z)⟩)
    (ζ' := ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC
        ((h.stabilizerComplexification hμ hg hx).cplx Z),
      (dK.range_groupLieAlgebraMap_subtype_stabilizer (I' := I')).le
        (LinearMap.mem_range_self _ _)⟩)
    (by rw [h.stabilizerComplexification_cplx]
        exact h.groupLieAlgebraMap_subtype_stabilizerCplx hμ hg hx dK Z)
  rw [hA]
  refine Matrix.ext fun i j ↦ ?_
  -- `Φ i (J x w) = i Φ i w`, as `J x` is orthogonal and squares to `-1`.
  have hΦ (w : TangentSpace I' x) : Φ i (J x w) = Complex.I * Φ i w := by
    have h₁ : ⟪((b i : complexOrbitNormal I G J x) : TangentSpace I' x), J x w⟫ =
        -⟪J x (b i), w⟫ := by
      rw [← SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg x,
        SmoothAlmostComplexStructure.apply_apply, inner_neg_right]
    have h₂ : ⟪J x (b i), J x w⟫ = ⟪((b i : complexOrbitNormal I G J x) : TangentSpace I' x), w⟫ :=
      SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg x _ _
    -- `Φ i` is a sum of continuous linear maps, which `simp` cannot evaluate here: the inner
    -- products are those of `T_x M`, whose additive structure is not syntactically that of `E'`.
    have hΦv (v : TangentSpace I' x) : Φ i v =
        (⟪((b i : complexOrbitNormal I G J x) : TangentSpace I' x), v⟫ : ℂ) +
          Complex.I * (⟪J x (b i), v⟫ : ℂ) :=
      rfl
    rw [hΦv, hΦv, h₁, h₂, Complex.ofReal_neg, mul_add, ← mul_assoc, Complex.I_mul_I]
    ring
  simp only [L, LinearEquiv.coe_toContinuousLinearEquiv', Matrix.coe_ofLinearEquiv,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact hΦ _

end SymplecticGeometry
