/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceMatrix
public import SymplecticGeometry.Geometry.Lie.Exponential.Periods
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Projective
import SymplecticGeometry.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The linear Hilbert–Mumford criterion on the complex orbit normal space

In the setting of `SymplecticGeometry.IsComplexifiedAction.sliceRepresentation`, let `x` be a zero
of the moment map with compact stabilizer in `G`, let `H₀` and `Gc₀` be the identity components of
the stabilizers of `x` in `G` and in `Gc`, and let `S` be the complex orbit normal space at `x`.
This file proves the linear form of the Hilbert–Mumford criterion for the representation of `Gc₀`
on `S`: if `v ∈ S` is nonzero and `0` lies in the closure of its `Gc₀`-orbit, then along some
nonzero period `λ` of `H₀` the vectors `ρ (expI (t • λ)) v` decrease in norm and tend to `0`,
for `ρ` the representation of `Gc₀` on `S`. Here
`expI` is that of the complexification `Gc₀` of `H₀`
(`SymplecticGeometry.IsComplexifiedAction.stabilizerComplexification`). This is the form of the
linear case that Step 5 of the proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021] applies to
the slice.

The proof reads the representation in an orthonormal basis of `S` for the complex inner product of
`J x`, indexed by `Fin (n + 1)` since `S ≠ 0`. The matrix form
`SymplecticGeometry.IsComplexifiedAction.sliceMatrix` lets `Gc₀`, and `H₀` through the
complexification, act on `ℂⁿ⁺¹`. This action is a complexified action
(`SymplecticGeometry.isComplexifiedAction_of_smul_eq_mulVec`, with
`SymplecticGeometry.IsComplexifiedAction.mfderiv_sliceMatrix_one_cplx`), and `H₀` acts by unitary
matrices (`SymplecticGeometry.IsComplexifiedAction.sliceMatrix_toHom_mem_unitarySubgroup`). So
`SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_smul_zero`, Theorem 12.4 of
[GeorgoulasRobbinSalamon2021], applies to the coordinates of `v`. The coordinate map is a linear
isometry onto `EuclideanSpace ℂ (Fin (n + 1))`
(`SymplecticGeometry.IsComplexifiedAction.repr_sliceRepresentation_apply`), which carries the
conclusion back to `S`. The smoothness of `(A, w) ↦ A *ᵥ w`, as a real bilinear map of
finite-dimensional spaces, adapts the proof of Tau Ceti's `Matrix.instContMDiffSMulMulVec`, which
is stated for the `L²` operator norm on matrices, to the `L∞` operator norm used here. The
library's `TauCeti.Lie.instContMDiffSMulUnitarySubgroup` proves the same step.

## Main results

* `IsComplexifiedAction.exists_mem_nonzeroPeriods_tendsto_sliceRepresentation_zero`:
  the linear Hilbert–Mumford criterion for the representation of `Gc₀` on `S`.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, Theorem 12.4 and the proof
  of Theorem 12.5, Steps 4 and 5.
-/

public section

open Set Filter Topology Manifold MulAction TauCeti TauCeti.Lie _root_.Bundle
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
  [FiniteDimensional ℝ EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc] [BoundarylessManifold IC Gc] [IsTopologicalGroup Gc]
  [I'.Boundaryless] [T2Space M] [MulAction Gc M] [ContMDiffSMul IC I' ∞ Gc M]
  [T2Space G] [IsTopologicalGroup G] [I.Boundaryless] [IC.Boundaryless]
  [BoundarylessManifold I' M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {C : LieComplexification I G IC Gc}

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

/-- **The linear Hilbert–Mumford criterion on the complex orbit normal space.** In the setting of
`IsComplexifiedAction.sliceRepresentation`, let `H₀` and `Gc₀` be the identity components of the
stabilizers of `x` in `G` and in `Gc`, so that `Gc₀` is a complexification of `H₀`
(`IsComplexifiedAction.stabilizerComplexification`), and let `v` be a nonzero vector of the complex
orbit normal space `S` at `x`. If `0` lies in the closure of the orbit of `v` under the
representation `ρ` of `Gc₀` on `S`, then some nonzero period `λ` of `H₀` makes the norm of
`ρ (expI (t • λ)) v` antitone in `t`, and `ρ (expI (t • λ)) v` tend to `0` as `t → ∞`. -/
theorem IsComplexifiedAction.exists_mem_nonzeroPeriods_tendsto_sliceRepresentation_zero
    {v : complexOrbitNormal I G J x} (hv : v ≠ 0)
    (h0 : (0 : complexOrbitNormal I G J x) ∈
      closure (range fun g ↦ h.sliceRepresentation hμ hg hJi hJG hx hK hσG g v)) :
    let dH := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer I G I' x
    let dK := EmbeddedLieSubgroupData.ambientConnectedComponentOfOneStabilizer IC Gc I' x
    let _ := dH.chartedSpace
    let _ := dK.chartedSpace
    let _ := dH.lieGroup
    let _ := dK.lieGroup
    ∃ l ∈ nonzeroPeriods 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I)
        (stabilizer G x).ambientConnectedComponentOfOne).toSubmodule)
        (stabilizer G x).ambientConnectedComponentOfOne,
      Antitone (fun t : ℝ ↦ ‖h.sliceRepresentation hμ hg hJi hJG hx hK hσG
        ((h.stabilizerComplexification hμ hg hx).expI (t • l)) v‖) ∧
      Tendsto (fun t : ℝ ↦ h.sliceRepresentation hμ hg hJi hJG hx hK hσG
        ((h.stabilizerComplexification hμ hg hx).expI (t • l)) v) atTop (𝓝 0) := by
  intro dH dK _ _ _ _
  let Gc₀ := (stabilizer Gc x).ambientConnectedComponentOfOne
  let H₀ := (stabilizer G x).ambientConnectedComponentOfOne
  let C₀ := h.stabilizerComplexification hμ hg hx
  let ρS := h.sliceRepresentation hμ hg hJi hJG hx hK hσG
  let := complexOrbitNormalInnerProductSpace I G hg x
  have := (complexOrbitNormalAlmostComplex (I := I) (G := G) hg x)
    |>.complexInnerProductSpace_isScalarTower
    (norm_complexOrbitNormalAlmostComplex_apply (I := I) (G := G) (hg := hg) (x := x))
  have : FiniteDimensional ℂ (complexOrbitNormal I G J x) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ).2 ⟨v, hv⟩).ne'
  let b := (stdOrthonormalBasis ℂ (complexOrbitNormal I G J x)).reindex (finCongr hn)
  let ρ := h.sliceMatrix hμ hg hJi hJG hx hK hσG b
  let f : Gc₀ →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (Units.coeHom _).comp ρ.toMonoidHom
  let : DistribMulAction Gc₀ (Fin (n + 1) → ℂ) := DistribMulAction.compHom _ f
  let : DistribMulAction H₀ (Fin (n + 1) → ℂ) :=
    DistribMulAction.compHom _ (f.comp C₀.toHom.toMonoidHom)
  have : SMulCommClass Gc₀ ℂ (Fin (n + 1) → ℂ) := ⟨fun g c w ↦ smul_comm (f g) c w⟩
  have : SMulCommClass H₀ ℂ (Fin (n + 1) → ℂ) := ⟨fun u c w ↦ smul_comm (f (C₀.toHom u)) c w⟩
  -- Matrices act smoothly on vectors: `(A, w) ↦ A *ᵥ w` is real bilinear. This adapts the proof
  -- of Tau Ceti's `Matrix.instContMDiffSMulMulVec`, stated for the `L²` operator norm, to `L∞`.
  have : ContMDiffSMul 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin (n + 1) → ℂ) := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Matrix.mulVecBilin ℝ ℝ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℝ]
      (Fin (n + 1) → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℂ))
      |>.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contMDiff⟩
  have : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := IC) Gc₀).toSubmodule)
      𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Gc₀ (Fin (n + 1) → ℂ) :=
    MulAction.contMDiffSMul_compHom (f := f) ρ.contMDiff_val
  have hsmul (g : Gc₀) (w : Fin (n + 1) → ℂ) :
      g • w = (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w :=
    MulAction.compHom_smul_def f g w
  have hsmulG (u : H₀) (w : Fin (n + 1) → ℂ) :
      u • w = (ρ (C₀.toHom u) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w :=
    MulAction.compHom_smul_def (f.comp C₀.toHom.toMonoidHom) u w
  have hC := isComplexifiedAction_of_smul_eq_mulVec ρ h.mfderiv_sliceMatrix_one_cplx hsmul hsmulG
  let φ : H₀ →* unitarySubgroup (GL (Fin (n + 1)) ℂ) :=
    (ρ.toMonoidHom.comp C₀.toHom.toMonoidHom).codRestrict _
      fun u ↦ h.sliceMatrix_toHom_mem_unitarySubgroup u
  have : CompactSpace H₀ := isCompact_iff_compactSpace.1 (hK.of_isClosed_subset
    (MulAction.isClosed_ambientConnectedComponentOfOne_stabilizer
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) (G := G) x).continuous)
    (Subgroup.ambientConnectedComponentOfOne_le _))
  have : ConnectedSpace H₀ := isConnected_iff_connectedSpace.1
    ⟨⟨1, one_mem _⟩, Subgroup.isPreconnected_ambientConnectedComponentOfOne _⟩
  let w := (b.repr v).ofLp
  have hw : w ≠ 0 := by simpa [w] using hv
  have hcoord (g : Gc₀) :
      (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w = (b.repr (ρS g v)).ofLp := by
    rw [h.repr_sliceRepresentation_apply, WithLp.ofLp_toLp]
  have h0' : (0 : Fin (n + 1) → ℂ) ∈ closure (orbit Gc₀ w) := by
    have hc : Continuous fun u : complexOrbitNormal I G J x ↦ (b.repr u).ofLp :=
      (PiLp.continuous_ofLp 2 _).comp b.repr.continuous
    simpa using map_mem_closure (t := orbit Gc₀ w) hc h0
      (by rintro _ ⟨g, rfl⟩; exact ⟨g, (hsmul g w).trans (hcoord g)⟩)
  obtain ⟨l, hl, hanti, htend⟩ := exists_mem_nonzeroPeriods_tendsto_smul_zero hC ρ φ
    (fun u ↦ by simp only [φ, C₀, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
      ContMDiffMonoidMorphism.coe_toMonoidHom]) h.mfderiv_sliceMatrix_one_cplx hsmul hw h0'
  refine ⟨l, hl, fun s t hst ↦ ?_, ?_⟩
  · have := hanti hst
    simpa only [hcoord, WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map] using this
  · have := ((b.repr.symm.continuous.tendsto 0).comp
      (((PiLp.continuous_toLp 2 _).tendsto 0).comp htend))
    simpa [Function.comp_def, hcoord] using this

end SymplecticGeometry
