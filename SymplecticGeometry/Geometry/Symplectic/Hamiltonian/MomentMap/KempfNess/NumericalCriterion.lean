/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.HilbertMumford
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.ContMDiff
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.LocalCriterion
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.Stability
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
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
the moment limit theorem gives `μ x = 0`
(`SymplecticGeometry.IsSemistable.moment_eq_zero_of_tendsto`); if `p` is not polystable, `x` is
then not in the orbit of `p` (`SymplecticGeometry.isPolystable_iff`).
The local criterion (`SymplecticGeometry.exists_mem_nonzeroPeriods_tendsto_expI_smul`) gives a
point `y` of the orbit and a nonzero period `λ` with `C.expI (t • λ) • y → x`, and
`SymplecticGeometry.exists_momentWeight_eq_zero_limitPoint_not_mem_orbit` turns this into a
nonzero period of weight zero at `p` whose limit point leaves the orbit, against the hypothesis.

If instead every nonzero period has negative weight at `p`, then `p` is semistable, hence
polystable by the above; at a zero `y = g • p` of `μ`, a nonzero element of the isotropy algebra
of `y` would give a nonzero period `λ` fixing `y`
(`SymplecticGeometry.exists_mem_nonzeroPeriods_closedOneParameterSubgroup_le`), and some
`Ad u λ` would then have weight `μ y λ = 0` at `p`
(`SymplecticGeometry.exists_momentWeight_smul_eq_moment_of_forall_expI_smul_eq`). So the
stabilizer of `y` in `Gc` is discrete, and `p` is stable
(`SymplecticGeometry.isStable_of_momentWeight_neg`). With the necessity halves from
`MomentMap/HilbertMumford.lean` and the semistable criterion, this gives the polystable and
stable criteria and the Hilbert–Mumford theorem.

## Main results

* `SymplecticGeometry.isPolystable_of_isSemistable_of_limitPoint_mem_orbit`: the sufficiency half
  of the polystable Hilbert–Mumford criterion.
* `SymplecticGeometry.isStable_of_momentWeight_neg`: the sufficiency half of the stable
  criterion.
* `SymplecticGeometry.isPolystable_iff_isSemistable_and_limitPoint_mem_orbit` and
  `SymplecticGeometry.isStable_iff_momentWeight_neg`: the polystable and stable Hilbert–Mumford
  criteria.
* `SymplecticGeometry.hilbertMumford`: the existence of weights and limit points along nonzero
  periods, and the semistable, polystable and stable criteria, in the Kähler setting.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, Theorem 7.2 and the proof
  of Theorem 12.5; Theorems 12.2 and 12.6.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], 3rd ed.,
  Theorem 5.7.2.
-/

public section

open Filter MulAction TauCeti _root_.Bundle Topology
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
  have hx0 := hp.moment_eq_zero_of_tendsto h hσc hσ hσG hμ hg hBs hBp hBG hx
  -- If `p` is not polystable, `x` is not in its orbit, and the local criterion applies.
  by_contra hpp
  have hxp : x ∉ orbit Gc p := fun hxp ↦ hpp (isPolystable_iff.2 ⟨x, hxp, hx0⟩)
  obtain ⟨y, hy, l, hl, hyl⟩ := exists_mem_nonzeroPeriods_tendsto_expI_smul h hμ hg hBs hJi
    hJG (fun g _ ↦ hσG g) hx hx0 hxp
  obtain ⟨ξ, hξ, hw, hξp⟩ :=
    exists_momentWeight_eq_zero_limitPoint_not_mem_orbit h hμ hg hy hl hyl hx0 hxp
  exact hξp (hlim ξ hξ hw)

/-- **Sufficiency in the stable Hilbert–Mumford criterion.** In the setting of
`isPolystable_of_isSemistable_of_limitPoint_mem_orbit`, if `momentWeight C μ p λ < 0` for every
`λ ∈ nonzeroPeriods I G`, then `p` is stable.

This is part of [GeorgoulasRobbinSalamon2021], Theorem 12.6. -/
theorem isStable_of_momentWeight_neg (h : IsComplexifiedAction C J) (hσc : σ.IsClosed)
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
    {p : M} (hw : ∀ l ∈ nonzeroPeriods I G, momentWeight C μ p l < 0) :
    IsStable C μ p := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  -- `p` is semistable, and polystable since no nonzero period has weight `0` at `p`.
  have hp := isPolystable_of_isSemistable_of_limitPoint_mem_orbit h hσc hσG hμ hg hBs hBp hBG
    hJi hJG ((isSemistable_iff_momentWeight_nonpos h hσc hσG hμ hg hBs hBp hBG p).2
      fun l hl ↦ (hw l hl).le) fun ξ hξ h0 ↦ ((hw ξ hξ).ne h0).elim
  -- Move `p` to a zero `y = g • p` of `μ`; it is enough that the stabilizer of `y` is discrete.
  obtain ⟨g, hg0⟩ := isPolystable_iff_exists_smul.1 hp
  rw [← isStable_smul_iff g]
  have : DiscreteTopology (stabilizer Gc (g • p)) := by
    refine (h.discreteTopology_stabilizer_iff_of_moment_eq_zero hμ hg hg0).2 fun ξ hξ ↦
      by_contra fun hξ0 ↦ ?_
    -- A nonzero `ξ` in the isotropy algebra of `y` gives a nonzero period `l` in it, so every
    -- `C.expI (t • l)` fixes `y`, and some `Ad u l` has weight `μ y l = 0` at `p`.
    obtain ⟨l, hl, hle⟩ := exists_mem_nonzeroPeriods_closedOneParameterSubgroup_le hξ0
    have hξ' : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy (g • p) := by
      rwa [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply]
    have hliso := (Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le (I := I)
      (I' := 𝓘(ℝ, E')) (x := g • p)).2
      (hle.trans (Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le.1 hξ'))
    rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply] at hliso
    obtain ⟨u, hu⟩ := exists_momentWeight_smul_eq_moment_of_forall_expI_smul_eq h hμ hg
      (h.expI_smul_smul_eq_self_iff.2 hliso) g⁻¹
    rw [inv_smul_smul, hg0, LinearMap.zero_apply] at hu
    exact (hw _ (tangentAd_mem_nonzeroPeriods hl u)).ne hu
  exact isStable_of_moment_eq_zero hg0

/-- **The polystable Hilbert–Mumford criterion.** In the setting of
`isPolystable_of_isSemistable_of_limitPoint_mem_orbit`, a point `p` is polystable if and only if
`p` is semistable and `limitPoint C p ξ` lies in the `Gc`-orbit of `p` for every
`ξ ∈ nonzeroPeriods I G` with `momentWeight C μ p ξ = 0`.

This is [GeorgoulasRobbinSalamon2021], Theorem 12.5, for connected `G` only, with the weight
condition tested on nonzero periods only, not also on all nonzero `ξ` or on directions conjugate
under `Gc`. -/
theorem isPolystable_iff_isSemistable_and_limitPoint_mem_orbit (h : IsComplexifiedAction C J)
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
    (p : M) :
    IsPolystable C μ p ↔ IsSemistable C μ p ∧
      ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ = 0 → limitPoint C p ξ ∈ orbit Gc p :=
  ⟨fun hp ↦ ⟨hp.isSemistable, fun _ _ hw ↦ hp.limitPoint_mem_orbit h hμ hg hw⟩,
    fun ⟨hs, hlim⟩ ↦ isPolystable_of_isSemistable_of_limitPoint_mem_orbit h hσc hσG hμ hg hBs hBp
      hBG hJi hJG hs hlim⟩

/-- **The stable Hilbert–Mumford criterion.** In the setting of
`isPolystable_of_isSemistable_of_limitPoint_mem_orbit`, a point `p` is stable exactly when
`momentWeight C μ p ξ < 0` for every `ξ ∈ nonzeroPeriods I G`.

This is [GeorgoulasRobbinSalamon2021], Theorem 12.6, for connected `G` only, with the weight
condition tested on nonzero periods only, not also on all nonzero `ξ` or on directions conjugate
under `Gc`. -/
theorem isStable_iff_momentWeight_neg (h : IsComplexifiedAction C J) (hσc : σ.IsClosed)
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
    (p : M) :
    IsStable C μ p ↔ ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ < 0 :=
  ⟨fun hp _ hξ ↦ hp.momentWeight_neg h hμ hg (mem_nonzeroPeriods.1 hξ).1,
    isStable_of_momentWeight_neg h hσc hσG hμ hg hBs hBp hBG hJi hJG⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') 1 E' (fun x : M ↦ TangentSpace 𝓘(ℝ, E') x)] in
/-- **The Hilbert–Mumford numerical criteria.** Let a compact connected Lie group `G`, whose model
has no boundary, with complexification `C : LieComplexification I G IC Gc`, act on a compact
manifold `M` without boundary carrying a Kähler pair `(σ, J)`, with `J` integrable, each `g • ·`
preserving `σ` and `J`, and the action of `Gc` a complexified action. Let `-μ` be an equivariant
moment map for `σ` (the library's sign convention for the `μ` of the Kempf–Ness picture), and let
`B` be a symmetric, positive definite, `Ad`-invariant form on the Lie algebra of `G`. Then for
every `p : M`:

* for each `ξ ∈ nonzeroPeriods I G`, the function `t ↦ μ (C.expI (t • ξ) • p) ξ` tends to the
  weight `momentWeight C μ p ξ`, and the curve `t ↦ C.expI (t • ξ) • p` tends to the limit point
  `limitPoint C p ξ`, as `t → ∞`;
* `p` is semistable exactly when `momentWeight C μ p ξ ≤ 0` for every `ξ ∈ nonzeroPeriods I G`;
* `p` is polystable if and only if `p` is semistable and `limitPoint C p ξ` lies in the
  `Gc`-orbit of `p` for every `ξ ∈ nonzeroPeriods I G` with `momentWeight C μ p ξ = 0`;
* `p` is stable exactly when `momentWeight C μ p ξ < 0` for every `ξ ∈ nonzeroPeriods I G`.

The metric `σ(·, J ·)` that the proofs use is that of the Kähler pair, so no hypothesis mentions
it.

This is [GeorgoulasRobbinSalamon2021], Theorems 12.2, 12.5 and 12.6; see also
[McDuffSalamon2017], Theorem 5.7.2. Theorems 12.2, 12.5 and 12.6 of
[GeorgoulasRobbinSalamon2021] hold for every compact `G` and also give each criterion with the
weights tested on all nonzero `ξ` and on directions conjugate under `Gc`; this one assumes `G`
connected, tests nonzero periods only, and takes for `Gc` any `LieComplexification` of `G`.

Milestone: *Hilbert–Mumford numerical criteria*. -/
theorem hilbertMumford (h : IsComplexifiedAction C J) (hK : σ.IsKahler J)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := 𝓘(ℝ, E')) g) σ = σ)
    (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x) (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef)
    (hBG : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ I G) B)
    (hJi : J.IsIntegrable)
    (hJG : ∀ (g : G) (y : M) (v : TangentSpace 𝓘(ℝ, E') y),
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun z : M ↦ g • z) y (J y v) =
        J (g • y) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (fun z : M ↦ g • z) y v))
    (p : M) :
    (∀ ξ ∈ nonzeroPeriods I G,
      Tendsto (fun t : ℝ ↦ μ (C.expI (t • ξ) • p) ξ) atTop (𝓝 (momentWeight C μ p ξ)) ∧
        Tendsto (fun t : ℝ ↦ C.expI (t • ξ) • p) atTop (𝓝 (limitPoint C p ξ))) ∧
      (IsSemistable C μ p ↔ ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ ≤ 0) ∧
      (IsPolystable C μ p ↔ IsSemistable C μ p ∧
        ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ = 0 → limitPoint C p ξ ∈ orbit Gc p) ∧
      (IsStable C μ p ↔ ∀ ξ ∈ nonzeroPeriods I G, momentWeight C μ p ξ < 0) := by
  -- Install the metric `σ(·, J ·)` of the Kähler pair.
  let := hK.compatible.riemannianBundle
  have hg := hK.compatible.inner_eq_eval₂
  exact ⟨fun ξ _ ↦ ⟨tendsto_momentWeight h hμ.toIsMomentMap hg p ξ,
      tendsto_limitPoint h hμ.toIsMomentMap hg p ξ⟩,
    isSemistable_iff_momentWeight_nonpos h hK.isClosed hσG hμ hg hBs hBp hBG p,
    isPolystable_iff_isSemistable_and_limitPoint_mem_orbit h hK.isClosed hσG hμ hg hBs hBp hBG
      hJi hJG p,
    isStable_iff_momentWeight_neg h hK.isClosed hσG hμ hg hBs hBp hBG hJi hJG p⟩

end SymplecticGeometry

end
