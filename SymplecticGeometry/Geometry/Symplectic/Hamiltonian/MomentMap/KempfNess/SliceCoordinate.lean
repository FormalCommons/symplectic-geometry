/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.HolomorphicSlice
public import SymplecticGeometry.Geometry.Lie.LeftTrivializedCurve.Deriv
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.KempfNess.SliceRepresentation
import SymplecticGeometry.Geometry.Manifold.GroupAction.TangentRepresentation.Curve

/-!
# The slice coordinate of a curve in the complex orbit of a zero of the moment map

Let `x` be a zero of the moment map of a complexified action of `Gc` on `M`, `e` a linearizing
chart at `x` in which `J` is constant, and `S` the complex orbit normal space at `x`
(`SymplecticGeometry.complexOrbitNormal`). Suppose that a curve `t ↦ (g t)⁻¹ • p` in the
orbit of `p` is, for large times, `h t • e.symm (v t)` with `v t ∈ S` tending to `0`, as
`SymplecticGeometry.exists_eventually_eq_expI_mul_smul_chart_symm` gives it for the flow of
`-grad ‖μ‖²` (`SymplecticGeometry.exists_mem_orbit_maximalIntegralCurve`), with
`h t = C.expI (α t) * C.toHom (exp (β t))`. This file carries out Step 4 of the
proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021]: for `t₀` large, the curve
`k t = (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t` moves `e.symm (v t)` back to `e.symm (v t₀)`, so that
`e.symm (v t) = (k t)⁻¹ • e.symm (v t₀)`, and differentiating this identity puts the
left-trivialized derivative of `k` in the isotropy algebra of `x` in `Gc`, in the form
`C.lieMap ξ + C.cplx (C.lieMap η)` with `ξ, η` in the isotropy algebra `𝔥` of `x` in `G`.
The same computation gives the linear equation `v' = -(A_ξ v + J x (A_η v))` for the slice
coordinate, where `A` is the linearized isotropy action (`TauCeti.isotropyLinearization`), and,
as `k t₀ = 1`, `k` stays in the identity component of the stabilizer of `x` in `Gc`. Finally,
`v t` is the image of `v t₀` under the differential at `x` of `(k t)⁻¹ • ·`, the tangent
representation of `(k t)⁻¹`, so the slice coordinate stays in one orbit of that group.

The pointwise step is
`SymplecticGeometry.HasLeftTrivializedDerivOn.sliceOperator_apply_eq_zero_of_smul_eq`:
if `k u • e.symm (v u)` does not depend on `u`, then by the derivative of `u ↦ k u • y u`
(`SymplecticGeometry.HasLeftTrivializedDerivOn.fundamentalVectorField_add_eq_zero_of_smul_eq`)
the pair of the left-trivialized derivative of `k` and `-v'` lies in the kernel of the slice
operator at `v`, which `SymplecticGeometry.ker_sliceOperator_eq` computes near `0`. Since `v`
stays in the closed subspace `S`, so does `v'`, and
`SymplecticGeometry.eventually_exists_isotropy_of_smul_eq` reads `ξ, η` off that kernel. The
identity component is reached by
`SymplecticGeometry.HasLeftTrivializedDerivOn.mem_ambientConnectedComponentOfOne_stabilizer`.
For the last claim, the curve `t ↦ d(k t • ·)_x (v t)` has derivative
`d(k t • ·)_x (A^{Gc}_{ζ t} (v t) + v' t)`, with `ζ` the left-trivialized derivative of `k`
(`SymplecticGeometry.HasLeftTrivializedDerivOn.hasDerivWithinAt_mfderiv_smul_apply`, applied to
the vectors of a basis of `E'`), and the linearized isotropy action of `Gc` at
`C.lieMap ξ + C.cplx (C.lieMap η)` is `A_ξ + J x ∘ A_η`
(`SymplecticGeometry.IsComplexifiedAction.isotropyLinearization_of_coe_eq_lieMap_add_cplx_lieMap`).
By the linear equation this derivative vanishes, so the curve is constant, equal to `v t₀`. This
avoids uniqueness of solutions of the linear equation (Mathlib's `ODE_solution_unique_of_mem_Icc`),
which would need a Lipschitz bound, while `ξ` and `η` are chosen at each time with no bound.

## Main results

* `SymplecticGeometry.HasLeftTrivializedDerivOn.sliceOperator_apply_eq_zero_of_smul_eq`: the
  slice operator vanishes on the derivatives of a curve that keeps `k t • e.symm (v t)` fixed.
* `SymplecticGeometry.eventually_exists_isotropy_of_smul_eq`: near `0`, the left-trivialized
  derivative of such a curve is `C.lieMap ξ + C.cplx (C.lieMap η)` with `ξ, η ∈ 𝔥`, and
  `v' = -(A_ξ v + J x (A_η v))`, when `v` stays in `S`.
* `SymplecticGeometry.eventually_exists_isotropy_of_inv_smul_eq_smul_chart_symm`: for `t₀`
  large, `k` has left-trivialized derivative `C.lieMap ξ + C.cplx (C.lieMap η)` with `ξ, η ∈ 𝔥`,
  lies in the identity component of the stabilizer of `x`, moves `e.symm (v t₀)` to
  `e.symm (v t)`, and `v' = -(A_ξ v + J x (A_η v))`.
* `SymplecticGeometry.eventually_eq_mfderiv_inv_smul_apply_of_inv_smul_eq_smul_chart_symm`: for
  `t₀` large and `t ≥ t₀`, moreover `v t = d((k t)⁻¹ • ·)_x (v t₀)`.

## References

* [V. Georgoulas, J. W. Robbin and D. A. Salamon, *The moment-weight inequality and the
  Hilbert–Mumford criterion*][GeorgoulasRobbinSalamon2021], arXiv v2, proof of Theorem 12.5.
-/

public section

noncomputable section

open Set Manifold MulAction TauCeti _root_.Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {EC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC]
  {HC : Type*} [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  {Gc : Type*} [TopologicalSpace Gc] [ChartedSpace HC Gc] [Group Gc] [LieGroup IC ∞ Gc]
  [MulAction Gc M] [ContMDiffSMul IC I' ∞ Gc M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [TopologicalSpace G] in
/-- **The slice operator along a curve that keeps a point fixed.** Let `e` be a linearizing chart
at `x`, `S` a subspace of `T_x M`, and `k` a curve in `Gc` with left-trivialized derivative `ζ`
on a neighbourhood `s` of `t`. If `v : ℝ → E'` has derivative `w ∈ S` at `t`, `v t` lies in the
target of `e`, and `k u • e.symm (v u)` is the same point for every `u ∈ s`, then the slice
operator at `v t` vanishes on `(ζ t, -w)`: `X_{ζ t} (e.symm (v t)) + d(e.symm)_{v t} w = 0`. -/
theorem HasLeftTrivializedDerivOn.sliceOperator_apply_eq_zero_of_smul_eq {x : M}
    (e : LinearizingChart G I' x) (S : Submodule ℝ (TangentSpace I' x)) {k : ℝ → Gc}
    {ζ : ℝ → GroupLieAlgebra IC Gc} {s : Set ℝ} (hk : HasLeftTrivializedDerivOn k ζ s)
    {v : ℝ → E'} {t : ℝ} (hs : s ∈ 𝓝 t) {w : S} (hv : HasDerivAt v (w : TangentSpace I' x) t)
    (hvt : v t ∈ e.chart.target) {q : M} (hq : ∀ u ∈ s, k u • e.chart.symm (v u) = q) :
    sliceOperator IC Gc e S (v t) (ζ t, -w) = 0 := by
  have : LieGroup IC 1 Gc := LieGroup.of_le (n := ∞) (by norm_num)
  -- The derivative of `u ↦ e.symm (v u)` at `t`.
  have hy := ((e.mdifferentiableAt_chart_symm hvt).hasMFDerivAt.comp t
    (hasMFDerivAt_iff_hasFDerivAt.2 hv.hasFDerivAt)).hasMFDerivWithinAt (s := s)
  have h := hk.fundamentalVectorField_add_eq_zero_of_smul_eq (mem_of_mem_nhds hs)
    (uniqueDiffWithinAt_of_mem_nhds hs) (y := fun u ↦ e.chart.symm (v u))
    (w := mfderiv 𝓘(ℝ, E') I' e.chart.symm (v t) (w : TangentSpace I' x)) ?_ hq
  · rw [sliceOperator_apply, Submodule.coe_neg]
    -- `-w` is taken in `T_x M`, and `d(e.symm)_{v t}` acts on the tangent space of `E'` at
    -- `v t`; both are `E'`.
    exact (congrArg _ (map_neg (mfderiv 𝓘(ℝ, E') I' e.chart.symm (v t))
      ((w : TangentSpace I' x) : E'))).trans
      ((sub_neg_eq_add _ _).trans h)
  · rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact hy.congr_mfderiv (ContinuousLinearMap.comp_toSpanSingleton (R₁ := ℝ) _ _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space Gc] [T2Space M]
  [IsTopologicalGroup Gc] [I'.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]

omit [IsTopologicalGroup Gc] in
/-- **The isotropy pair along a curve that keeps a point fixed.** Under the hypotheses of
`SymplecticGeometry.ker_sliceOperator_eq`, the following holds for every `y` close enough to `0`.
Let `k` be a curve in `Gc` with left-trivialized derivative `ζ` on a neighbourhood `s` of `t`, and
`v : ℝ → E'` a curve with `v t = y`, differentiable at `t`, with `v u` in the complex orbit normal
space `S` at `x` for `u` near `t`. If `k u • e.symm (v u)` is the same point for every `u ∈ s`,
then there are `ξ, η` in the isotropy algebra `𝔥` of `x` with
`ζ t = C.lieMap ξ + C.cplx (C.lieMap η)` and `v' t = -(A_ξ (v t) + J x (A_η (v t)))`, where `A`
is the linearized isotropy action (`TauCeti.isotropyLinearization`). -/
theorem eventually_exists_isotropy_of_smul_eq
    {C : LieComplexification I G IC Gc} {σ : SmoothTwoForm I' M}
    {J : SmoothAlmostComplexStructure I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hC : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {x : M}
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hJG : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I' x,
      mfderiv I' I' (fun y : M ↦ g • y) x (J x v) =
        J (g • x) (mfderiv I' I' (fun y : M ↦ g • y) x v))
    (hx : μ x = 0) (e : LinearizingChart G I' x)
    (hJ : ∀ z ∈ e.chart.source, ∀ v : TangentSpace I' z,
      mfderiv I' 𝓘(ℝ, E') e.chart z (J z v) = J x (mfderiv I' 𝓘(ℝ, E') e.chart z v)) :
    ∀ᶠ y in 𝓝 (0 : E'), ∀ {k : ℝ → Gc} {ζ : ℝ → GroupLieAlgebra IC Gc} {s : Set ℝ}
      {v : ℝ → E'} {t : ℝ} {q : M}, HasLeftTrivializedDerivOn k ζ s → s ∈ 𝓝 t → v t = y →
      DifferentiableAt ℝ v t → (∀ᶠ u in 𝓝 t, v u ∈ complexOrbitNormal I G J x) →
      (∀ u ∈ s, k u • e.chart.symm (v u) = q) →
      ∃ ξ η : (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ζ t = C.lieMap ξ + C.cplx (C.lieMap η) ∧
        HasDerivAt v (-(isotropyLinearization I' x ξ (v t) +
          (J.toEndomorphism x ∘L isotropyLinearization I' x η : E' →L[ℝ] E') (v t))) t := by
  set S := complexOrbitNormal I G J x
  filter_upwards [ker_sliceOperator_eq (IC := IC) (Gc := Gc) (C := C) hC hμ hg hσG hJG hx e hJ,
    e.chart.open_target.mem_nhds e.zero_mem_target] with y hker hyt
  intro k ζ s v t q hk hs hvy hvd hvS hq
  subst hvy
  obtain ⟨U, hUS, hU, htU⟩ := eventually_nhds_iff.1 hvS
  -- The derivative of a curve that stays in the closed subspace `S` lies in `S`.
  have hderS : deriv v t ∈ S := by
    rw [← derivWithin_of_isOpen hU htU]
    refine (isClosed_complexOrbitNormal J x).closure_subset_iff.2 (Submodule.span_le.2 ?_)
      (range_derivWithin_subset_closure_span_image v (t := U) (by simp [subset_closure])
        ⟨t, rfl⟩)
    rintro - ⟨u, hu, rfl⟩
    exact hUS u hu
  have h0 := hk.sliceOperator_apply_eq_zero_of_smul_eq e S hs (w := ⟨deriv v t, hderS⟩)
    hvd.hasDerivAt hyt hq
  have hmem := SetLike.mem_coe.2 (LinearMap.mem_ker.2 h0)
  rw [hker (hUS t htU)] at hmem
  obtain ⟨ξ, η, h1, h2⟩ := hmem
  refine ⟨ξ, η, h1, ?_⟩
  -- `h2` is an equation in `T_x M`, which is `E'`, between `-w` and the claimed value.
  have h3 : deriv v t = -(isotropyLinearization I' x ξ (v t) +
      (J.toEndomorphism x ∘L isotropyLinearization I' x η : E' →L[ℝ] E') (v t)) :=
    neg_eq_iff_eq_neg.1 ((Submodule.coe_neg _ _).symm.trans h2)
  exact h3 ▸ hvd.hasDerivAt

/-- **The slice coordinate along a curve in the complex orbit** (first half of Step 4 of the
proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021]). Let the action of `Gc` on `M` be a
complexified action for `C` and `J`, let `-μ` be an equivariant moment map for `σ`, let the
metric be `g(u, w) = σ(u, J w)`, let the stabilizer of `x` preserve `σ` and `J`, let `μ x = 0`,
and let `e` be a linearizing chart at `x` in which `J` is constant, equal to `J x`. Let
`g, h : ℝ → Gc` and `v : ℝ → E'` be curves, with `v` tending to `0`, such that for every large
enough `t` the curves are differentiable at `t`, `v t` lies in the complex orbit normal space
`S` at `x`, and `(g t)⁻¹ • p = h t • e.symm (v t)`.

Then for every large enough `t₀`, with `k t = (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t`, there are curves
`ξ, η` in the isotropy algebra `𝔥` of `x` such that `k` has left-trivialized derivative
`C.lieMap (ξ t) + C.cplx (C.lieMap (η t))` on `[t₀, ∞)`, and for every `t ≥ t₀`: `k t` lies in
the identity component of the stabilizer of `x` in `Gc`, `e.symm (v t) = (k t)⁻¹ • e.symm (v t₀)`,
and `v` has derivative `-(A_{ξ t} (v t) + J x (A_{η t} (v t)))` at `t`, where `A` is the
linearized isotropy action (`TauCeti.isotropyLinearization`). -/
theorem eventually_exists_isotropy_of_inv_smul_eq_smul_chart_symm
    {C : LieComplexification I G IC Gc} {σ : SmoothTwoForm I' M}
    {J : SmoothAlmostComplexStructure I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hC : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {x : M}
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hJG : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I' x,
      mfderiv I' I' (fun y : M ↦ g • y) x (J x v) =
        J (g • x) (mfderiv I' I' (fun y : M ↦ g • y) x v))
    (hx : μ x = 0) (e : LinearizingChart G I' x)
    (hJ : ∀ z ∈ e.chart.source, ∀ v : TangentSpace I' z,
      mfderiv I' 𝓘(ℝ, E') e.chart z (J z v) = J x (mfderiv I' 𝓘(ℝ, E') e.chart z v))
    {g h : ℝ → Gc} {v : ℝ → E'} {p : M} (hv : Filter.Tendsto v Filter.atTop (𝓝 0))
    (hd : ∀ᶠ t in Filter.atTop, MDifferentiableAt 𝓘(ℝ) IC g t ∧
      MDifferentiableAt 𝓘(ℝ) IC h t ∧ DifferentiableAt ℝ v t ∧
      v t ∈ complexOrbitNormal I G J x ∧ (g t)⁻¹ • p = h t • e.chart.symm (v t)) :
    ∀ᶠ t₀ in Filter.atTop, ∃ ξ η : ℝ → (InfinitesimalAction.fundamental I G I' M).isotropy x,
      HasLeftTrivializedDerivOn (fun t ↦ (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t)
        (fun t ↦ C.lieMap (ξ t) + C.cplx (C.lieMap (η t))) (Ici t₀) ∧
      ∀ t ≥ t₀, (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t ∈
          (stabilizer Gc x).ambientConnectedComponentOfOne ∧
        e.chart.symm (v t) = ((h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t)⁻¹ • e.chart.symm (v t₀) ∧
        HasDerivAt v (-(isotropyLinearization I' x (ξ t) (v t) +
          (J.toEndomorphism x ∘L isotropyLinearization I' x (η t) : E' →L[ℝ] E') (v t))) t := by
  have : LieGroup IC 1 Gc := LieGroup.of_le (n := ∞) (by norm_num)
  set 𝔥 := (InfinitesimalAction.fundamental I G I' M).isotropy x
  -- For all times after some `T`, the curves are differentiable, `v` lies in `S`, and `v t` is
  -- close enough to `0` for `eventually_exists_isotropy_of_smul_eq`.
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hd.and (hv.eventually
    (eventually_exists_isotropy_of_smul_eq (IC := IC) (Gc := Gc) hC hμ hg hσG hJG hx e hJ)))
  filter_upwards [Filter.eventually_gt_atTop T] with t₀ ht₀
  set k : ℝ → Gc := fun t ↦ (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t
  -- The left-trivialized derivative `ζ` of `k`, by the product rule.
  obtain ⟨ζ, hk⟩ : ∃ ζ, HasLeftTrivializedDerivOn k ζ (Ioi T) :=
    ⟨_, ((hasLeftTrivializedDerivOn_of_mdifferentiableOn (s := Ioi T) fun t ht ↦
      (hT t ht.le).1.1.mdifferentiableWithinAt).const_mul ((h t₀)⁻¹ * (g t₀)⁻¹)).mul
      (hasLeftTrivializedDerivOn_of_mdifferentiableOn (s := Ioi T) fun t ht ↦
        (hT t ht.le).1.2.1.mdifferentiableWithinAt)⟩
  -- Along `k`, the point `k t • e.symm (v t)` does not move.
  have hq (t : ℝ) (ht : t ∈ Ioi T) : k t • e.chart.symm (v t) = e.chart.symm (v t₀) := by
    have h₁ := (hT t ht.le).1.2.2.2.2
    have h₀ := (hT t₀ ht₀.le).1.2.2.2.2
    simp only [k, mul_smul, ← h₁, smul_inv_smul, h₀, inv_smul_smul]
  -- At each time after `T`, the isotropy pair `ξ, η` of `k` and `v`.
  have hξη (t : ℝ) : ∃ ξ η : 𝔥, t ∈ Ioi T →
      ζ t = C.lieMap ξ + C.cplx (C.lieMap η) ∧
      HasDerivAt v (-(isotropyLinearization I' x ξ (v t) +
        (J.toEndomorphism x ∘L isotropyLinearization I' x η : E' →L[ℝ] E') (v t))) t := by
    by_cases ht : t ∈ Ioi T
    · obtain ⟨ξ, η, h⟩ := (hT t ht.le).2 hk (isOpen_Ioi.mem_nhds ht) rfl
        (hT t ht.le).1.2.2.1 (Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht)
          fun u hu ↦ (hT u (le_of_lt hu)).1.2.2.2.1) hq
      exact ⟨ξ, η, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h ht⟩
  choose ξ η hξη using hξη
  have hk' : HasLeftTrivializedDerivOn k (fun t ↦ C.lieMap (ξ t) + C.cplx (C.lieMap (η t)))
      (Ioi T) := hasLeftTrivializedDerivOn_def.2 fun t ht ↦
    let ⟨w, h1, h2⟩ := hasLeftTrivializedDerivOn_def.1 hk t ht
    ⟨w, h1, h2.trans (hξη t ht).1⟩
  -- The fundamental vector field of `C.lieMap ξ + C.cplx (C.lieMap η)` vanishes at `x`.
  have hX (t : ℝ) (_ : t ∈ Ioi T) : fundamentalVectorField (I := IC) (G := Gc) I'
      (C.lieMap (ξ t) + C.cplx (C.lieMap (η t))) x = 0 := by
    have h := add_mem (hC.lieMap_mem_isotropy (ξ t)) (hC.cplx_lieMap_mem_isotropy (η t))
    rwa [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply] at h
  refine ⟨ξ, η, hk'.mono (Ici_subset_Ioi.2 ht₀), fun t ht ↦ ?_⟩
  have htT : t ∈ Ioi T := ht₀.trans_le ht
  exact ⟨hk'.mem_ambientConnectedComponentOfOne_stabilizer isPreconnected_Ioi hX ht₀
      (by simp [k]) htT, eq_inv_smul_iff.2 (hq t htT), (hξη t htT).2⟩


/-- **The slice coordinate moves along one orbit of the complexified stabilizer** (Step 4 of the
proof of Theorem 12.5 of [GeorgoulasRobbinSalamon2021]). In the setting of
`SymplecticGeometry.eventually_exists_isotropy_of_inv_smul_eq_smul_chart_symm`, let
`g, h : ℝ → Gc` and `v : ℝ → E'` be curves, with `v` tending to `0`, such that for every large
enough `t` the curves are differentiable at `t`, `v t` lies in the complex orbit normal space at
`x`, and `(g t)⁻¹ • p = h t • e.symm (v t)`.

Then for every large enough `t₀`, with `k t = (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t`, and every
`t ≥ t₀`: `k t` lies in the identity component of the stabilizer of `x` in `Gc`,
`e.symm (v t) = (k t)⁻¹ • e.symm (v t₀)`, and `v t` is the image of `v t₀` under the differential
at `x` of `(k t)⁻¹ • ·`, that is, under Tau Ceti's tangent representation
(`TauCeti.tangentRepresentation`) of `(k t)⁻¹`. On the complex orbit normal space, this is
`SymplecticGeometry.IsComplexifiedAction.sliceRepresentation`. -/
theorem eventually_eq_mfderiv_inv_smul_apply_of_inv_smul_eq_smul_chart_symm
    {C : LieComplexification I G IC Gc} {σ : SmoothTwoForm I' M}
    {J : SmoothAlmostComplexStructure I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (hC : IsComplexifiedAction C J) (hμ : σ.IsEquivariantMomentMap fun x ↦ -μ x)
    (hg : ∀ x (u w : TangentSpace I' x), ⟪u, w⟫ = σ.eval₂ x u (J x w)) {x : M}
    (hσG : ∀ g ∈ stabilizer G x, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hJG : ∀ g ∈ stabilizer G x, ∀ v : TangentSpace I' x,
      mfderiv I' I' (fun y : M ↦ g • y) x (J x v) =
        J (g • x) (mfderiv I' I' (fun y : M ↦ g • y) x v))
    (hx : μ x = 0) (e : LinearizingChart G I' x)
    (hJ : ∀ z ∈ e.chart.source, ∀ v : TangentSpace I' z,
      mfderiv I' 𝓘(ℝ, E') e.chart z (J z v) = J x (mfderiv I' 𝓘(ℝ, E') e.chart z v))
    {g h : ℝ → Gc} {v : ℝ → E'} {p : M} (hv : Filter.Tendsto v Filter.atTop (𝓝 0))
    (hd : ∀ᶠ t in Filter.atTop, MDifferentiableAt 𝓘(ℝ) IC g t ∧
      MDifferentiableAt 𝓘(ℝ) IC h t ∧ DifferentiableAt ℝ v t ∧
      v t ∈ complexOrbitNormal I G J x ∧ (g t)⁻¹ • p = h t • e.chart.symm (v t)) :
    ∀ᶠ t₀ in Filter.atTop, ∀ t ≥ t₀,
      (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t ∈ (stabilizer Gc x).ambientConnectedComponentOfOne ∧
      e.chart.symm (v t) = ((h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t)⁻¹ • e.chart.symm (v t₀) ∧
      v t = (mfderiv I' I' (fun y : M ↦ ((h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t)⁻¹ • y) x :
        E' →L[ℝ] E') (v t₀) := by
  filter_upwards [eventually_exists_isotropy_of_inv_smul_eq_smul_chart_symm hC hμ hg hσG hJG hx e
    hJ hv hd] with t₀ ⟨ξ, η, hk, H⟩
  set k : ℝ → Gc := fun t ↦ (h t₀)⁻¹ * (g t₀)⁻¹ * g t * h t
  refine fun t ht ↦ ⟨(H t ht).1, (H t ht).2.1, ?_⟩
  have hkx (u : ℝ) (hu : u ∈ Ici t₀) : k u ∈ stabilizer Gc x :=
    (stabilizer Gc x).ambientConnectedComponentOfOne_le (H u hu).1
  have hζ (u : ℝ) : C.lieMap (ξ u) + C.cplx (C.lieMap (η u)) ∈
      (InfinitesimalAction.fundamental IC Gc I' M).isotropy x :=
    add_mem (hC.lieMap_mem_isotropy (ξ u)) (hC.cplx_lieMap_mem_isotropy (η u))
  -- `P u = d(k u • ·)_x`, and `F u = P u (v u)`.
  set P : ℝ → E' →L[ℝ] E' := fun u ↦ mfderiv I' I' (fun y : M ↦ k u • y) x
  set F : ℝ → E' := fun u ↦ P u (v u)
  -- The derivative of `F` vanishes on `[t₀, ∞)`: expand `v` in a basis of `E'` and use the
  -- derivative of `u ↦ P u w` along the curve `k` in the stabilizer.
  have hF (u : ℝ) (hu : u ∈ Ici t₀) : HasDerivWithinAt F 0 (Ici t₀) u := by
    set b := Module.finBasis ℝ E'
    have hexp (L : E' →L[ℝ] E') (w : E') : ∑ i, b.repr w i • L (b i) = L w := by
      conv_rhs => rw [← b.sum_repr w]
      rw [map_sum]
      simp only [map_smul]
    have hPv : F = fun u ↦ ∑ i, b.repr (v u) i • P u (b i) := funext fun u ↦ (hexp _ _).symm
    have hvu := (H u hu).2.2
    have hc (i) : HasDerivWithinAt (fun u ↦ b.repr (v u) i) (b.repr (deriv v u) i) (Ici t₀) u :=
      (((LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt).comp_hasDerivAt u
        hvu.differentiableAt.hasDerivAt).hasDerivWithinAt
    have hPd (i) := hk.hasDerivWithinAt_mfderiv_smul_apply hkx hu (hζ u) (b i)
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ (hc i).smul (hPd i)
    rw [hPv]
    convert hsum using 1
    have hA := hC.isotropyLinearization_of_coe_eq_lieMap_add_cplx_lieMap
      (ζ := ⟨_, hζ u⟩) (ξ := ξ u) (η := η u) rfl
    have h2 := hexp (P u ∘L isotropyLinearization I' x ⟨_, hζ u⟩) (v u)
    simp only [ContinuousLinearMap.comp_apply] at h2
    have key : (∑ i, b.repr (deriv v u) i • P u (b i)) +
        ∑ i, b.repr (v u) i • P u (isotropyLinearization I' x ⟨_, hζ u⟩ (b i)) = 0 := by
      rw [hexp, h2, hvu.deriv, hA, ← map_add, add_apply, neg_add_cancel,
        map_zero]
    rw [Finset.sum_add_distrib, add_comm]
    -- The goal applies `d(k u • ·)_x` to vectors of `T_x M`, `key` to vectors of `E'`.
    exact key.symm
  have hFc : ContinuousOn F (Icc t₀ t) := fun u hu ↦
    ((hF u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hFt := constant_of_has_deriv_right_zero hFc
    (fun u hu ↦ (hF u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  -- `F t₀ = v t₀`, as `k t₀ = 1`.
  have hid : (fun y : M ↦ k t₀ • y) = id := funext fun y ↦ by simp [k]
  have hFt₀ : F t₀ = v t₀ := by
    simp only [F, P]
    rw [hid, mfderiv_id]
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (v t₀ : TangentSpace I' x)
  -- `d((k t)⁻¹ • ·)_x ∘ d(k t • ·)_x` is the identity, as `k t` fixes `x`.
  have hd (a : Gc) : MDifferentiableAt I' I' (fun y : M ↦ a • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := IC) (n := ∞) (by simp) a x
  have hcomp : (fun y : M ↦ (k t)⁻¹ • y) ∘ (fun y : M ↦ k t • y) = id :=
    funext fun y ↦ by simp
  have h1 := mfderiv_comp_apply_of_eq x (hd (k t)⁻¹) (hd (k t))
    (mem_stabilizer_iff.1 (hkx t ht)) (v t)
  rw [hcomp, mfderiv_id] at h1
  have h3 : (mfderiv I' I' (fun y : M ↦ (k t)⁻¹ • y) x : E' →L[ℝ] E') (F t) =
      (mfderiv I' I' (fun y : M ↦ (k t)⁻¹ • y) x : E' →L[ℝ] E') (v t₀) :=
    congrArg _ (hFt.trans hFt₀)
  exact (ContinuousLinearMap.id_apply (R₁ := ℝ) (v t : TangentSpace I' x)).symm.trans (h1.trans h3)

end SymplecticGeometry
