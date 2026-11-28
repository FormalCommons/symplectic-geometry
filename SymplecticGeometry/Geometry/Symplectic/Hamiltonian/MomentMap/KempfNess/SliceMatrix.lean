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
import SymplecticGeometry.Geometry.Manifold.GroupAction.TangentRepresentation.Smooth
import SymplecticGeometry.Geometry.Symplectic.Complex.InnerProductSpace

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

The matrix of `g` is a fixed real-linear function of the operator `dg_x` on `T_x M`, which is
smooth in `g` by `TauCeti.contMDiff_tangentRepresentation_restrict_inclusion`. The elements of the
identity component of the stabilizer of `x` in `G` act on `S` by isometries
(`SymplecticGeometry.isUnitary_tangentRepresentation`), so their matrices are unitary.

The derivative at `1` of `g ↦` the matrix of `g` is complex linear for the complex structure of
the Lie algebra of `Gc₀` (`SymplecticGeometry.IsComplexifiedAction.stabilizerComplexification`).
By the chain rule through that linear function, in the direction `Z` the entries of the
derivative are given by the linearized isotropy action `A_ξ` of the image `ξ` of `Z` in the Lie
algebra of `Gc` (`TauCeti.mfderiv_tangentRepresentation_restrict_inclusion_apply_one`). Then
`A_{C.cplx ξ} = J x ∘ A_ξ`
(`SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_cplx`), and the entries
are complex inner products with the vectors of `b` for the complex structure `J x` of `T_x M`, so
they take `J x` to multiplication by `Complex.I`
(`TauCeti.AlmostComplexStructure.inner_apply_right`). This is the hypothesis on the derivative of
the representation in `SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_smul_zero`.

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

/-- The real-linear functional `v ↦ ⟪b i, v⟫ + i ⟪J x (b i), v⟫` on `T_x M`. On the complex orbit
normal space it is the complex inner product with `b i`, the coordinate of index `i` in `b`. -/
private noncomputable def sliceEntry
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) (i : ι) : E' →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L
      (innerSL ℝ ((b i : complexOrbitNormal I G J x) : TangentSpace I' x) : E' →L[ℝ] ℝ) +
    Complex.I • Complex.ofRealCLM ∘L (innerSL ℝ (J x (b i)) : E' →L[ℝ] ℝ)

omit [I'.Boundaryless] [T2Space M] [DecidableEq ι] in
private theorem sliceEntry_apply
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) (i : ι) (v : TangentSpace I' x) :
    sliceEntry b i v =
      (⟪((b i : complexOrbitNormal I G J x) : TangentSpace I' x), v⟫ : ℂ) +
        Complex.I * (⟪J x (b i), v⟫ : ℂ) :=
  -- `simp` cannot evaluate the sum: the inner products are those of `T_x M`, whose additive
  -- structure is not syntactically that of `E'`.
  (rfl)

omit [I'.Boundaryless] [T2Space M] [DecidableEq ι] in
/-- `sliceEntry b i` takes `J x w` to `i` times its value at `w`: on `T_x M` it is the complex
inner product with `b i` of the complex structure `J x`. -/
private theorem sliceEntry_apply_apply
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) (i : ι) (w : TangentSpace I' x) :
    sliceEntry b i (J x w) = Complex.I * sliceEntry b i w := by
  have hJ : ∀ v : TangentSpace I' x, ‖J.almostComplexStructureAt x v‖ = ‖v‖ :=
    AlmostComplexStructure.norm_apply fun u w ↦ by
      simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
        SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg x u w
  let := (J.almostComplexStructureAt x).complexInnerProductSpace hJ
  have hinner (v : TangentSpace I' x) :
      sliceEntry b i v = inner ℂ ((b i : complexOrbitNormal I G J x) : TangentSpace I' x) v := by
    rw [sliceEntry_apply, AlmostComplexStructure.complexInnerProductSpace_inner,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rw [hinner, hinner, ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    AlmostComplexStructure.inner_apply_right]

/-- The real-linear map taking an operator `A` on `T_x M` to the matrix with entries
`sliceEntry b i (A (b j))`. -/
private noncomputable def sliceMatrixCLM
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) :
    (E' →L[ℝ] E') →L[ℝ] Matrix ι ι ℂ :=
  ((Matrix.ofLinearEquiv ℝ (m := ι) (n := ι) (α := ℂ)).toContinuousLinearEquiv :
      (ι → ι → ℂ) →L[ℝ] Matrix ι ι ℂ) ∘L
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ sliceEntry b i ∘L
      ContinuousLinearMap.apply ℝ E' ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)

omit [I'.Boundaryless] [T2Space M] in
private theorem sliceMatrixCLM_apply_apply
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x)) (A : E' →L[ℝ] E') (i j : ι) :
    sliceMatrixCLM b A i j =
      sliceEntry b i (A ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)) :=
  (rfl)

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

/-- The matrix of `dg_x` on the complex orbit normal space in `b` is `sliceMatrixCLM b` applied to
`dg_x` on `T_x M`, the tangent representation restricted to `Gc₀`. -/
private theorem IsComplexifiedAction.matrixOrthonormal_sliceRepresentation_eq
    (b : letI := complexOrbitNormalInnerProductSpace I G hg x;
      OrthonormalBasis ι ℂ (complexOrbitNormal I G J x))
    (hd : ∀ g ∈ stabilizer Gc x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) :
    ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).toRepresentation.matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) =
      sliceMatrixCLM b (show E' →L[ℝ] E' from (tangentRepresentation hd).restrict
        (Subgroup.inclusion (stabilizer Gc x).ambientConnectedComponentOfOne_le) g) := by
  ext i j
  rw [h.matrixOrthonormal_sliceRepresentation_apply_apply, sliceMatrixCLM_apply_apply,
    h.coe_sliceRepresentation_apply]
  -- Both operators are `dg_x`, by `TauCeti.tangentRepresentation_apply` on the right; `rw` cannot
  -- reach it under the `show`.
  exact (sliceEntry_apply b i _).symm.trans (congrArg
    (fun L : E' →L[ℝ] E' ↦
      sliceEntry b i (L ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)))
    ((ContRepresentation.restrict_apply _ (Subgroup.inclusion _) g).trans
      (tangentRepresentation_apply hd _)).symm)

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
  have hd : ∀ g ∈ stabilizer Gc x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := IC) (I' := I') (n := ∞) (by simp) g x
  exact ((sliceMatrixCLM b).contDiff.contMDiff.comp
    (contMDiff_tangentRepresentation_restrict_inclusion
      (stabilizer Gc x).ambientConnectedComponentOfOne_le d hd)).congr
    (h.matrixOrthonormal_sliceRepresentation_eq b hd)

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
  have hle : Gc₀ ≤ stabilizer Gc x := (stabilizer Gc x).ambientConnectedComponentOfOne_le
  have hd : ∀ g ∈ stabilizer Gc x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := IC) (I' := I') (n := ∞) (by simp) g x
  -- `dg_x` on `T_x M`, for `g` in `Gc₀`.
  let T : Gc₀ → E' →L[ℝ] E' := fun g ↦ show E' →L[ℝ] E' from
    (tangentRepresentation hd).restrict (Subgroup.inclusion hle) g
  have hT : MDifferentiableAt 𝓘(ℝ, EC₀) 𝓘(ℝ, E' →L[ℝ] E') T 1 :=
    ((contMDiff_tangentRepresentation_restrict_inclusion hle dK hd).mdifferentiable (by simp)) 1
  -- The derivative of the matrix is `sliceMatrixCLM b` applied to that of `T`, and the derivative
  -- of `T` applied to `b j` is `A_ξ (b j)`, `ξ` the image of `W` in `Gc`.
  have hderiv (W : GroupLieAlgebra 𝓘(ℝ, EC₀) Gc₀) (i j : ι) :
      mfderiv 𝓘(ℝ, EC₀) 𝓘(ℝ, Matrix ι ι ℂ)
        (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) 1 W i j =
      sliceEntry b i (isotropyLinearization I' x
        ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC W,
          dK.groupLieAlgebraMap_subtype_mem_isotropy_of_le (I' := I') hle W⟩
        ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)) := by
    have hfun : (fun g ↦ (h.sliceMatrix hμ hg hJi hJG hx hK hσG b g : Matrix ι ι ℂ)) =
        sliceMatrixCLM b ∘ T :=
      funext fun g ↦ (h.coe_sliceMatrix_apply g).trans
        (h.matrixOrthonormal_sliceRepresentation_eq b hd g)
    -- The chain rule, for `sliceMatrixCLM b` and for evaluation at `b j`. The derivative of a
    -- continuous linear map is stated on the model spaces, and `rw` does not see through the
    -- tangent spaces to them, hence `erw`.
    have hcomp := mfderiv_comp_apply 1 (sliceMatrixCLM b).mdifferentiableAt hT W
    erw [ContinuousLinearMap.mfderiv_eq] at hcomp
    have happly := mfderiv_comp_apply 1 (ContinuousLinearMap.apply ℝ E'
      ((b j : complexOrbitNormal I G J x) : TangentSpace I' x)).mdifferentiableAt hT W
    erw [ContinuousLinearMap.mfderiv_eq] at happly
    rw [hfun]
    refine (congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hcomp).trans ?_
    refine (sliceMatrixCLM_apply_apply b _ i j).trans ?_
    exact congrArg (sliceEntry b i)
      (happly.symm.trans (mfderiv_tangentRepresentation_restrict_inclusion_apply_one hle dK hd W _))
  have hA := h.isotropyLinearization_of_coe_eq_cplx (x := x)
    (ζ := ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC Z,
      dK.groupLieAlgebraMap_subtype_mem_isotropy_of_le (I' := I') hle Z⟩)
    (ζ' := ⟨Gc₀.subtype.groupLieAlgebraMap 𝓘(ℝ, EC₀) IC
        ((h.stabilizerComplexification hμ hg hx).cplx Z),
      dK.groupLieAlgebraMap_subtype_mem_isotropy_of_le (I' := I') hle _⟩)
    (by rw [h.stabilizerComplexification_cplx]
        exact h.groupLieAlgebraMap_subtype_stabilizerCplx hμ hg hx dK Z)
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, hderiv, hderiv, hA]
  -- `J x ∘L A_ζ` applied to `b j` is `J x (A_ζ (b j))`; `rw` cannot unfold the composition, whose
  -- operators are stated on `E'` rather than on `T_x M`.
  exact sliceEntry_apply_apply b i _

end SymplecticGeometry
