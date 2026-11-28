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

/-!
# The representation on the complex orbit normal space in a unitary basis

In the setting of `SymplecticGeometry.IsComplexifiedAction.sliceRepresentation`, let `S` be the
complex orbit normal space at a zero `x` of the moment map. The structure `J x` restricts to `S`
(`SymplecticGeometry.complexOrbitNormalAlmostComplex`) and preserves norms there, so it makes `S`
a complex inner product space (`TauCeti.AlmostComplexStructure.complexInnerProductSpace`). For an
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

The statements are for a given basis `b`, so the case `S = 0` needs no special treatment.

## Main results

* `SymplecticGeometry.complexOrbitNormalAlmostComplex`: `J x` on the complex orbit normal space.
* `SymplecticGeometry.IsComplexifiedAction.sliceMatrix`: the matrix of the representation of
  `Gc₀` on `S` in `b`, as a smooth homomorphism `Gc₀ → GL ι ℂ`.
* `SymplecticGeometry.IsComplexifiedAction.repr_sliceRepresentation_apply`: the coordinates of
  `dg_x v` in `b` are the matrix of `g` times those of `v`.
* `SymplecticGeometry.IsComplexifiedAction.sliceMatrix_toHom_mem_unitarySubgroup`: the image of the
  identity component of the stabilizer of `x` in `G` consists of unitary matrices.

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

/-- **The complex structure of the complex orbit normal space.** For a metric with
`g(u, w) = σ(u, J w)`, the restriction of `J x` to the complex orbit normal space at `x`, which it
preserves (`SymplecticGeometry.apply_mem_complexOrbitNormal`). -/
noncomputable def complexOrbitNormalAlmostComplex
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (x : M) :
    AlmostComplexStructure (complexOrbitNormal I G J x) :=
  (J.almostComplexStructureAt x).restrict _ fun _ hv ↦ by
    simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using apply_mem_complexOrbitNormal hg hv

variable {hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)} {x : M}

/-- On the complex orbit normal space, `complexOrbitNormalAlmostComplex` acts as `J x`. -/
@[simp]
theorem coe_complexOrbitNormalAlmostComplex_apply (v : complexOrbitNormal I G J x) :
    (complexOrbitNormalAlmostComplex hg x v : TangentSpace I' x) = J x v := by
  rw [complexOrbitNormalAlmostComplex, AlmostComplexStructure.coe_restrict_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

/-- `J x` preserves norms on the complex orbit normal space. -/
@[simp]
theorem norm_complexOrbitNormalAlmostComplex_apply (v : complexOrbitNormal I G J x) :
    ‖complexOrbitNormalAlmostComplex hg x v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe v, ← Submodule.norm_coe, coe_complexOrbitNormalAlmostComplex_apply,
    norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hg]

variable (I G hg x) in
/-- The complex inner product space structure of the complex orbit normal space given by `J x`
(`TauCeti.AlmostComplexStructure.complexInnerProductSpace`). -/
noncomputable abbrev complexOrbitNormalInnerProductSpace :
    InnerProductSpace ℂ (complexOrbitNormal I G J x) :=
  (complexOrbitNormalAlmostComplex hg x).complexInnerProductSpace
    norm_complexOrbitNormalAlmostComplex_apply

section Matrix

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
  {hJi : J.IsIntegrable}
  {hJG : ∀ (g : G) (y : M) (v : TangentSpace I' y),
    mfderiv I' I' (fun z : M ↦ g • z) y (J y v) =
      J (g • y) (mfderiv I' I' (fun z : M ↦ g • z) y v)}
  {hx : μ x = 0} {hK : IsCompact (stabilizer G x : Set G)}
  {hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ}

/-- **The representation on the complex orbit normal space commutes with its complex
structure.** This is `IsComplexifiedAction.sliceRepresentation_apply_almostComplex`, for the
restriction `complexOrbitNormalAlmostComplex` of `J x`. -/
theorem IsComplexifiedAction.sliceRepresentation_apply_complexOrbitNormalAlmostComplex
    (g : (stabilizer Gc x).ambientConnectedComponentOfOne) (v : complexOrbitNormal I G J x) :
    h.sliceRepresentation hμ hg hJi hJG hx hK hσG g (complexOrbitNormalAlmostComplex hg x v) =
      complexOrbitNormalAlmostComplex hg x (h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v) := by
  have hv : complexOrbitNormalAlmostComplex hg x v =
      ⟨J x v, apply_mem_complexOrbitNormal hg v.property⟩ :=
    Subtype.ext (coe_complexOrbitNormalAlmostComplex_apply v)
  rw [hv]
  exact Subtype.ext <| (h.sliceRepresentation_apply_almostComplex g v).trans
    (coe_complexOrbitNormalAlmostComplex_apply _).symm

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
      fun g ↦ ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).matrixOrthonormal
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
      fun g ↦ ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).matrixOrthonormal
        (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
        h.sliceRepresentation_apply_complexOrbitNormalAlmostComplex b g : Matrix ι ι ℂ) i j := by
    refine ((Φ i).toContinuousLinearMap.contDiff.contMDiff.comp
      (h.contMDiff_sliceRepresentation_apply (hμ := hμ) (hg := hg) (hJi := hJi) (hJG := hJG)
        (hx := hx) (hK := hK) (hσG := hσG) (b j))).congr fun g ↦ ?_
    rw [ContRepresentation.coe_matrixOrthonormal_apply,
      AlmostComplexStructure.toMatrixOrthonormal_apply_eq_real_inner, Submodule.coe_inner,
      Submodule.coe_inner, coe_complexOrbitNormalAlmostComplex_apply]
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
  { toMonoidHom := (h.sliceRepresentation hμ hg hJi hJG hx hK hσG).matrixOrthonormal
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
      ((h.sliceRepresentation hμ hg hJi hJG hx hK hσG).matrixOrthonormal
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
  exact ContRepresentation.repr_apply_eq_matrixOrthonormal_mulVec _ b g v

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
  refine ContRepresentation.matrixOrthonormal_mem_unitarySubgroup _ b fun v ↦ ?_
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

end Matrix

end SymplecticGeometry
