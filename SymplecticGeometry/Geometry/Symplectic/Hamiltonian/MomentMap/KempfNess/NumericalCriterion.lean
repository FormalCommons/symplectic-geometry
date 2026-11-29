/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.HilbertMumford
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ContMDiff
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.LocalCriterion
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.NormSquare
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stability
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nonneg

/-!
# The numerical criteria for polystability and stability

For a complexified action of `Gc` on a compact manifold `M`, in the Kähler setting of
`SymplecticGeometry.isSemistable_iff_momentWeight_nonpos` with `J` integrable and `G`-invariant,
this file proves that a semistable point `p` is polystable as soon as, for every nonzero period
`ξ` of `G` with moment weight `w_μ(p, ξ) = 0`, the limit point `p⁺_ξ` of `C.expI (t • ξ) • p`
lies in the `Gc`-orbit of `p`
(`SymplecticGeometry.isPolystable_of_isSemistable_of_limitPoint_mem_orbit`).

The proof runs by contradiction. Let `x` be the limit of the negative gradient flow of `‖μ‖²`
from `p` (`SymplecticGeometry.tendsto_maximalIntegralCurve_momentNormSq`). As `p` is semistable,
the moment limit theorem (`SymplecticGeometry.momentNormSq_limit_eq_iInf`) gives `μ x = 0`; if
`p` is not polystable, `x` is then not in the orbit of `p` (`SymplecticGeometry.isPolystable_iff`).
The local criterion (`SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_expI_smul`) gives a
point `y` of the orbit and a nonzero period `λ` with `C.expI (t • λ) • y → x`, and
`SymplecticGeometry.exists_momentWeight_eq_zero_limitPoint_not_mem_orbit` turns this into a
nonzero period of weight zero at `p` whose limit point leaves the orbit, against the hypothesis.

## Main results

* `SymplecticGeometry.isPolystable_of_isSemistable_of_limitPoint_mem_orbit`: the sufficiency half
  of the polystable Hilbert–Mumford criterion.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, Theorem 7.2 and the proof
  of Theorem 12.5.
-/

public section

open MulAction TauCeti _root_.Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [IC.Boundaryless]
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [T2Space Gc]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M]
  [MulAction G M] [MulAction Gc M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  [ContMDiffSMul IC 𝓘(ℝ, E') ∞ Gc M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') 1 E' (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, E') M}
  {C : LieComplexification I G IC Gc}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Sufficiency in the polystable Hilbert–Mumford criterion.** Let a compact connected Lie
group `G`, whose model has no boundary, with complexification `C` act on a compact manifold `M`,
the action of `Gc` being a complexified action for an integrable almost complex structure `J`
preserved by every `g • ·` with `g : G`. Let `σ` be closed and `G`-invariant, let `-μ` be an
equivariant moment map for `σ`, let the metric be `g(u, w) = σ(u, J w)`, and let `B` be a
symmetric, positive definite, `Ad`-invariant form on the Lie algebra of `G`. If `p` is
semistable, and `limitPoint C p ξ` lies in the `Gc`-orbit of `p` for every
`ξ ∈ nonzeroPeriods I G` with `momentWeight C μ p ξ = 0`, then `p` is polystable.

This is part of [GeorgoulasRobbinSalamon2021], Theorem 12.5. -/
theorem isPolystable_of_isSemistable_of_limitPoint_mem_orbit (h : IsComplexifiedAction C J)
    (hσc : σ.IsClosed)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := 𝓘(ℝ, E')) g) σ = σ)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace 𝓘(ℝ, E') x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef)
    (hBG : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ I G) B)
    (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace 𝓘(ℝ, E') y),
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun z : M ↦ g • z) y v))
    {p : M} (hp : IsSemistable C μ p)
    (hlim : ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ = 0 →
      limitPoint C p ξ ∈ orbit Gc p) :
    IsPolystable C μ p := by
  have : CompleteSpace EC := FiniteDimensional.completeSpace ℝ EC
  have hB : B.Nondegenerate := B.nondegenerate_of_anisotropic hBp.anisotropic
  have hσ := (SmoothTwoForm.compatible_of_inner_eq hg).isNondegenerate
  -- The negative gradient flow of `‖μ‖²` from `p` tends to a zero `x` of `μ`.
  obtain ⟨-, x, -, hx, -⟩ := tendsto_maximalIntegralCurve_momentNormSq hσc hσ hσG hμ hB hBG p
  rw [momentNormSq_neg'] at hx
  have hx0 : μ x = 0 := by
    rw [← momentNormSq_eq_zero_iff (hB := hB) hBp.anisotropic,
      momentNormSq_limit_eq_iInf h hσc hσ hσG hμ hg hBs hBp hBG hx]
    exact hp.iInf_momentNormSq_smul_eq_zero (LinearMap.BilinForm.isNonneg_of_posDef hBp)
      hμ.toIsMomentMap.contMDiff_momentNormSq_of_neg.continuous
  -- If `p` is not polystable, `x` is not in its orbit, and the local criterion applies.
  by_contra hpp
  have hxp : x ∉ orbit Gc p := fun hxp ↦ hpp (isPolystable_iff.2 ⟨x, hxp, hx0⟩)
  obtain ⟨y, hy, l, hl, hyl⟩ := exists_mem_nonzeroPeriods_tendsto_expI_smul h hμ hg hBs hJi
    hJG (fun g _ ↦ hσG g) hx hx0 hxp
  obtain ⟨ξ, hξ, hw, hξp⟩ :=
    exists_momentWeight_eq_zero_limitPoint_not_mem_orbit h hμ hg hy hl hyl hx0 hxp
  exact hξp (hlim ξ hξ hw)

end SymplecticGeometry

end
