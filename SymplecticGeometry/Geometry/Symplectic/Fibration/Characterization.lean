/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.FluxHomomorphism
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianCoupling
public import SymplecticGeometry.Geometry.Symplectic.Fibration.FiberClass
import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
import SymplecticGeometry.Geometry.Manifold.DeRham.HomologyPeriod
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional

/-!
# The characterization of Hamiltonian fibrations over loops

Let `proj : M → B` carry a smooth atlas `A` with compact connected model fibre `F`, whose
coordinate changes preserve a symplectic form `σ` on `F`, and which has symplectic
trivializations along loops. For a closed two-form `τ` on `M` restricting to `σ` on the fibres,
`TauCeti.IsEhresmannConnection.holonomyFluxHom` is the flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of the connection of `τ`, where `Γ_σ = TauCeti.fluxGroup σ`.
This file relates Hamiltonian connections to closed forms whose flux homomorphism lifts to
`H¹_dR(F)`.

## Main results

* `TauCeti.IsEhresmannConnection.IsHamiltonian.exists_closed_holonomyFluxHom_eq_zero`: a
  Hamiltonian connection `D` over a compact total space has a coupling two-form `τ`; it is a
  closed form restricting to `σ` whose connection is `D`, and its flux homomorphism vanishes, so
  that it lifts to `H¹_dR(F)` by the zero map.
* `TauCeti.IsEhresmannConnection.IsSymplectic.holonomyFlux_add_sum_wedge`: adding to `τ` wedges
  `proj^* b k ∧ α k` of closed one-forms `b k` of the base with one-forms `α k` that restrict to
  the fibre classes of `c k ∈ H¹_dR(F)` subtracts `∑ k, (∫_γ b k) • c k` from the holonomy flux
  along each loop `γ`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.exists_isHamiltonian_of_lift`: if the flux
  homomorphism of a closed `τ` lifts to `H¹_dR(F)`, then `A` is a Hamiltonian fibration.

The first result combines two results of the library. A Hamiltonian connection has Hamiltonian
holonomy around loops that bound discs, so it has a coupling two-form
(`TauCeti.IsEhresmannConnection.exists_isClosed_iff_and_existsUnique_isCouplingTwoForm`); and
the connection of a closed form is Hamiltonian exactly when its flux homomorphism vanishes
(`TauCeti.IsEhresmannConnection.isHamiltonian_iff_holonomyFluxHom_eq_zero`).

For the converse, take a basis `c k` of the finite-dimensional space `H¹_dR(F)` and write the
lift as `g z = ∑ k, φ_k z • c k`. The de Rham theorem in degree one gives closed one-forms `b k`
of `B` with periods `φ_k` (`TauCeti.exists_closedForms_sum_homologyPeriodHom_smul`), and
`TauCeti.IsEhresmannConnection.IsSymplectic.exists_oneForm_fiberClass` gives one-forms `α k` on
`M` that restrict to the fibre classes of `c k`. The form `τ' = τ + ∑ k, proj^* b k ∧ α k` still
restricts to `σ` and is vertically closed, so its connection is symplectic, and by the shift
above its holonomy flux along a loop `γ` at `b₀` is the class of `g [γ] - g [γ] = 0`. The
Hamiltonian criterion at one point
(`TauCeti.IsEhresmannConnection.IsSymplectic.isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero`)
concludes. This route needs no triangulation of the base, unlike the proof of
[McDuffSalamon2017]; `τ'` need not be closed.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [PathConnectedSpace B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] [ConnectedSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}
  {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **A Hamiltonian connection comes from a closed form with zero flux homomorphism.** Let `A` be
a smooth atlas of `proj : M → B`, with `M` compact and `B` path-connected, whose coordinate
changes preserve a symplectic form `σ` on the compact connected model fibre `F`, and which has
symplectic trivializations along loops. If a smooth Ehresmann connection `hD` on `proj` is
Hamiltonian for `A` and `σ`, then it has a coupling two-form `τ`; this `τ` is closed, restricts
to `σ` on the fibres, has `D` as its horizontal distribution, and for every `b₀ : B` the flux
homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of its connection, based at `b₀`, is zero. -/
theorem IsHamiltonian.exists_closed_holonomyFluxHom_eq_zero [CompactSpace M]
    (h : hD.IsHamiltonian A σ.val) (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) :
    ∃ τ : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ.val τ ∧
      ∃ (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ),
        SmoothTwoForm.horizontalDistribution IB proj τ = D ∧
        ∀ (b₀ : B) (hD' : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ)),
          hD'.holonomyFluxHom hA hG hσ hL hτ hr b₀ = 0 := by
  obtain ⟨τ, hc⟩ := ((exists_isClosed_iff_and_existsUnique_isCouplingTwoForm hσ hA hG
    h.isSymplectic).2.1 h.hasHamiltonianDiscHolonomy).exists
  obtain rfl := hc.horizontalDistribution_eq
  exact ⟨τ, hc, hc.isClosed, hc.restrictsTo, rfl, fun b₀ _ ↦
    (isHamiltonian_iff_holonomyFluxHom_eq_zero hA hG hσ hL hc.isClosed hc.restrictsTo b₀).1 h⟩

section Lift

open SymplecticGeometry

variable {τ : SmoothTwoForm IM M}
  {hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ)}

omit [PathConnectedSpace B] [CompactSpace F] [ConnectedSpace F] in
/-- **Wedges with closed one-forms from the base shift the holonomy flux.** Let `τ` be vertically
closed and restrict to `σ` along a smooth atlas `A` that has symplectic trivializations along
loops, with a symplectic connection `hD`. Let `b k` be finitely many closed one-forms on `B`, and
`α k` one-forms on `M` whose exterior derivatives vanish on pairs of vertical vectors and whose
pull-back to every fibre, read in any chart, is closed in the fibre class
`h.fiberClass hfp hA b₀ (c k)` that transport from `b₀` gives to `c k`. If the connection `hD'`
of `τ' = τ + ∑ k, proj^* (b k) ∧ α k` is symplectic too, then for every smooth `1`-periodic loop
`γ` at `b₀`, the holonomy flux of `hD'` along `γ`, read in `A.trivAt b₀`, is that of `hD` minus
the class of `∑ k, (∫_γ b k) • c k`. -/
theorem IsSymplectic.holonomyFlux_add_sum_wedge (h : hD.IsSymplectic A σ.val)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hr : A.RestrictsTo σ.val τ)
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ) {b₀ : B} {ι : Type*} [Fintype ι]
    {b : ι → SmoothForm IB B ℝ 1} (hb : ∀ k, b k ∈ closedForms IB B 1)
    {α : ι → SmoothForm IM M ℝ 1} {c : ι → deRhamCohomology IF F 1}
    (hα : ∀ k (p b : B) (hb : b ∈ (A.trivAt p).baseSet),
      ∃ hα : SmoothForm.mpullback ((A.trivAt p).fiberInclusionMap hb)
          ((A.trivAt p).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm p) hb) (α k) ∈
          closedForms IF F 1,
        deRhamCohomology.mk IF 1 ⟨_, hα⟩ = h.fiberClass hfp hA b₀ (c k) p b hb)
    (hdα : ∀ k x, ∀ η₁ ∈ (mfderiv IM IB proj x).ker, ∀ η₂ ∈ (mfderiv IM IB proj x).ker,
      mextDeriv (α k).val x ![η₁, η₂] = 0)
    {hD' : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj
      (τ + ∑ k, SmoothForm.wedge (SmoothForm.mpullback proj hA.contMDiff_proj (b k)) (α k)))}
    (h' : hD'.IsSymplectic A σ.val) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Function.Periodic γ 1) (hγ₀ : γ 0 = b₀) :
    hD'.holonomyFlux σ (A.trivAt b₀) γ = hD.holonomyFlux σ (A.trivAt b₀) γ -
      ((∑ k, pathIntegral (b k).val γ 0 1 • c k : deRhamCohomology IF F 1) :
        deRhamCohomology IF F 1 ⧸ fluxGroup σ) := by
  have hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet := hγ₀ ▸ A.mem_baseSet_trivAt b₀
  obtain ⟨Φ, hΦ⟩ := (MapFiber.Atlas.hasSymplecticTrivializationsAlongLoops_def ..).1 hL γ hγ hγp
  obtain ⟨Ψ, hΨ, h₀⟩ := hΦ.exists_apply_zero_eq b₀ hb₀
  rw [h'.holonomyFlux_eq hfp hA hγ hγp hΨ hb₀ h₀, h.holonomyFlux_eq hfp hA hγ hγp hΨ hb₀ h₀,
    hΨ.flux_transportDiffeotopy_add_wedge hD hfp hA hγ hr hvc σ.prop
      (SmoothForm.final_mem_diffeomorphStabilizer
        (hΨ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ h))
      hA.contMDiff_proj hb (fun k t ↦ hΨ.mk_mpullback_eq h hfp hA hL hγ hγ₀ h₀ (hα k) t) hdα hD',
    QuotientAddGroup.mk_sub]

/-- **A lift of the flux homomorphism gives a Hamiltonian connection.** Let `A` be a smooth atlas
of `proj : M → B`, over a path-connected σ-compact base, whose coordinate changes preserve a
symplectic form `σ` on the compact connected model fibre `F`, and which has symplectic
trivializations along loops. Let `τ` be a closed two-form on `M` that restricts to `σ` on the
fibres, with connection `hD`, and `b₀ : B`. If the flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of `hD` at `b₀` lifts to a homomorphism `g : H₁(B; ℤ) → H¹_dR(F)`,
then `A` is a Hamiltonian fibration for `σ`. -/
theorem IsSymplectic.exists_isHamiltonian_of_lift [SigmaCompactSpace B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B)
    (g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1)
    (hg : (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
      hD.holonomyFluxHom hA hG hσ hL hτ hr b₀) :
    A.IsHamiltonianFibration IM IB σ.val := by
  have hfp : IsProperMap proj := A.isProperMap_proj
  have hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ := hτ.isVerticallyClosed
  have hS := hvc.isSymplectic hfp hA hD hr
  -- A basis `c` of `H¹_dR(F)`, closed one-forms `b k` whose periods are the coordinates of `g`,
  -- and one-forms `α k` on `M` that restrict to the fibre classes of the `c k`.
  set c := Module.finBasis ℝ (deRhamCohomology IF F 1)
  obtain ⟨b, hb⟩ := exists_closedForms_sum_homologyPeriodHom_smul (I := IB) (M := B) c g
  choose α hα using fun k ↦ hS.exists_oneForm_fiberClass hfp hA hL b₀ (c k)
  -- Their exterior derivatives vanish on pairs of vertical vectors, since their pull-backs to the
  -- fibres are closed.
  have hdα (k) (x : M) : ∀ η₁ ∈ (mfderiv IM IB proj x).ker, ∀ η₂ ∈ (mfderiv IM IB proj x).ker,
      mextDeriv (α k).val x ![η₁, η₂] = 0 := fun η₁ hη₁ η₂ hη₂ ↦ by
    obtain ⟨hcl, -⟩ := hα k (proj x) (proj x) (A.mem_baseSet_trivAt _)
    refine (A.trivAt (proj x)).mextDeriv_apply_eq_zero_of_mextDeriv_mpullback
      (hA.mdifferentiable_trivAt (by simp) _) ((hA.contMDiffOn_trivAt_symm _).of_le (by simp))
      ((isSmoothBundleForm_def 1 _).2 ((α k).isSmoothForm.of_le (by simp)).contMDiff)
      (A.mem_baseSet_trivAt (proj x))
      (by
        rw [← SmoothForm.coe_mpullback _ ((A.trivAt (proj x)).contMDiff_fiberInclusionMap
          (hA.contMDiffOn_trivAt_symm _) _)]
        exact (mem_closedForms IF _).1 hcl) ?_
    exact Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩
  -- The form `τ'` restricts to `σ` and is vertically closed, so its connection is symplectic.
  have hr' := hr.add_sum_wedge_mpullback one_ne_zero hA.contMDiff_proj Finset.univ
    (fun k ↦ (b k).val) α
  have hvc' := hvc.add_sum_wedge_mpullback hA.contMDiff_proj Finset.univ (fun k ↦ (b k).val)
    fun k _ ↦ hdα k
  have hD' := (hr'.isVerticallyNondegenerate hA hσ.isNondegenerate).isEhresmannConnection
    (hA.isSubmersion ENat.LEInfty.out)
  have hS' := hvc'.isSymplectic hfp hA hD' hr'
  refine (MapFiber.Atlas.isHamiltonianFibration_def ..).2 ⟨_, hD',
    (hS'.isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero hfp hA hL hσ.isNondegenerate b₀).2
      fun γ hγ hγp hγ₀ ↦ ?_⟩
  -- The restriction of `γ` to `[0, 1]`, a loop at `b₀`.
  let q : Path b₀ b₀ :=
    { toFun := fun t ↦ γ t
      continuous_toFun := hγ.continuous.comp continuous_subtypeVal
      source' := by simpa using hγ₀
      target' := by simpa [hγp.eq] using hγ₀ }
  have hq : ∀ t : unitInterval, q t = γ t := fun _ ↦ rfl
  -- The holonomy flux of `τ` along `γ` is the class of `g [γ]`, and that of `τ'` loses it.
  rw [hS.holonomyFlux_add_sum_wedge hfp hA hL hr hvc (fun k ↦ (b k).prop) hα hdα hS' hγ hγp hγ₀,
    ← holonomyFluxHom_loopClass hA hG hσ hL hτ hr hγ hγp hq, ← hg, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_sub, hb]
  simp only [homologyPeriodHom_loopClass,
    pathClassIntegral_mk_eq_pathIntegral ((b _).val.isSmoothForm.of_le (by simp))
      ((mem_closedForms IB _).1 (b _).prop) (hγ.of_le (by simp)) hq, sub_self,
    QuotientAddGroup.mk_zero]

end Lift

end TauCeti.IsEhresmannConnection

end
