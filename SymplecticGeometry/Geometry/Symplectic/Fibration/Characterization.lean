/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.FluxHomomorphism
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
import SymplecticGeometry.Geometry.Symplectic.Fibration.ClosedExtension
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianCoupling
public import SymplecticGeometry.Geometry.Symplectic.Fibration.FiberClass
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE
import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
public import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.HomologyPeriod
import SymplecticGeometry.GroupTheory.TorsionLift
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional
import TauCeti.Topology.Homotopy.AddCircle
import SymplecticGeometry.Topology.Path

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
* `TauCeti.IsEhresmannConnection.forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker`: for
  a closed `τ` restricting to `σ`, the loop transgressions of `[τ]` along smooth loops with
  torsion class in `H₁(B; ℤ)` all lie in `Γ_σ` exactly when the flux homomorphism vanishes on
  the torsion subgroup.
* `TauCeti.IsEhresmannConnection.loopTransgression_mem_fluxGroup_of_lift`: if the flux
  homomorphism of a closed `τ` lifts to `H¹_dR(F)`, then along every smooth loop with torsion
  class in `H₁(B; ℤ)`, and for every symplectic trivialization along it, the loop transgression
  of `[τ]` lies in `Γ_σ`.
* `TauCeti.IsEhresmannConnection.exists_closed_of_torsion_loopTransgression`: over a compact base,
  if a class `a ∈ H²_dR(M)` restricts to `[σ]` on the fibres and its loop transgressions along
  smooth loops with torsion class lie in `Γ_σ`, then `a` is the class of a closed `τ`
  restricting to `σ` whose flux homomorphism lifts to `H¹_dR(F)`.
* `TauCeti.MapFiber.Atlas.isHamiltonianFibration_tfae`: for a compact connected total space,
  the equivalence of four statements: `A` is a Hamiltonian fibration; its structure group
  reduces to the Hamiltonian group; some closed `τ` restricting to `σ` has a flux homomorphism
  that lifts to `H¹_dR(F)`; some class restricting to `[σ]` on the fibres has its loop
  transgressions along loops with torsion class in `Γ_σ`.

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
concludes. The symplectic step is `TauCeti.IsEhresmannConnection.isSymplectic_add_sum_wedge`
of `Fibration/Connection.lean`, which the shift uses too. This route needs no triangulation of
the base, unlike the proof of [McDuffSalamon2017]; `τ'` need not be closed.

For the equivalence with vanishing on torsion, whether the loop transgression of `[τ]` along `γ`
lies in `Γ_σ` does not depend on the trivialization, and it does exactly when the holonomy flux
of `γ` vanishes (`TauCeti.IsEhresmannConnection.loopTransgression_mk_mem_fluxGroup_iff`). That
happens exactly when the flux homomorphism at `b₀` vanishes on the class of `γ`
(`TauCeti.IsEhresmannConnection.holonomyFlux_eq_zero_iff_holonomyFluxHom_loopClass_eq_zero`),
and every class of `H₁(B; ℤ)` is the Hurewicz class of a smooth loop at `b₀`
(`FundamentalGroup.exists_contMDiff_periodic_rep`). It needs no compact base.

Then a homomorphism that lifts to the torsion-free group `H¹_dR(F)` vanishes on torsion classes
(`AddMonoidHom.torsion_le_ker_of_lift`), which gives the result after it. Its converse starts
from the closed extension of `a` of `TauCeti.MapFiber.Atlas.exists_isClosed_restricts_of_map_eq`,
Thurston's first step: the flux homomorphism of its connection vanishes on torsion, and since
`H₁(B; ℤ)` is finitely generated for compact `B` (`TauCeti.addGroupFG_homology_one`), it
lifts to `H¹_dR(F)` (`AddMonoidHom.exists_lift_of_torsion_le_ker`).

In the list, the first two statements are equivalent by
`TauCeti.IsEhresmannConnection.IsHamiltonian.exists_reduction` and
`TauCeti.MapFiber.Atlas.isHamiltonianFibration_of_hasStructureGroup_hamiltonianGroup`, and the
results above connect the third to the first and to the fourth. The base is compact and
path-connected, as the image of the total space.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3 and Remark 6.5.4.
* [F. Lalonde, D. McDuff, *Symplectic structures on fiber bundles*][LalondeMcDuff2003],
  with the erratum [LalondeMcDuff2005].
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
  [CompactSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}
  {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **A Hamiltonian connection comes from a closed form with zero flux homomorphism.** Let `A` be
a smooth atlas of `proj : M → B`, with `M` compact and `B` path-connected, whose coordinate
changes preserve a symplectic form `σ` on the compact connected model fibre `F`, and which has
symplectic trivializations along loops. If a smooth Ehresmann connection `hD` on `proj` is
Hamiltonian for `A` and `σ`, then it has a coupling two-form `τ`; this `τ` is closed, restricts
to `σ` on the fibres, has `D` as its horizontal distribution, and for every `b₀ : B` the flux
homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of its connection, based at `b₀`, is zero. -/
theorem IsHamiltonian.exists_closed_holonomyFluxHom_eq_zero [CompactSpace M] [ConnectedSpace F]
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

variable {τ : SmoothTwoForm IM M}
  {hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ)}

omit [PathConnectedSpace B] [CompactSpace F] in
/-- **Wedges with closed one-forms from the base shift the holonomy flux.** Let `τ` be vertically
closed and restrict to `σ` along a smooth atlas `A` that has symplectic trivializations along
loops, with a symplectic connection `hD`. Let `b k` be finitely many closed one-forms on `B`, and
`α k` one-forms on `M` whose pull-back to every fibre, read in any chart, is closed in the fibre
class `h.fiberClass hfp hA b₀ (c k)` that transport from `b₀` gives to `c k`. Let `hD'` be the
connection of `τ' = τ + ∑ k, proj^* (b k) ∧ α k`. Then for every smooth `1`-periodic loop `γ` at
`b₀`, the holonomy flux of `hD'` along `γ`, read in `A.trivAt b₀`, is that of `hD` minus the
class of `∑ k, (∫_γ b k) • c k`. -/
theorem IsSymplectic.holonomyFlux_add_sum_wedge (h : hD.IsSymplectic A σ.val)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hr : A.RestrictsTo σ.val τ)
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ) {b₀ : B} {ι : Type*} [Fintype ι]
    {b : ι → SmoothForm IB B ℝ 1} (hb : ∀ k, b k ∈ closedForms IB B 1)
    {α : ι → SmoothForm IM M ℝ 1} {c : ι → deRhamCohomology IF F 1}
    (hα : ∀ k (p x : B) (hx : x ∈ (A.trivAt p).baseSet),
      ∃ hcl : SmoothForm.mpullback ((A.trivAt p).fiberInclusionMap hx)
          ((A.trivAt p).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm p) hx) (α k) ∈
          closedForms IF F 1,
        deRhamCohomology.mk IF 1 ⟨_, hcl⟩ = h.fiberClass hfp hA b₀ (c k) p x hx)
    {hD' : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj
      (τ + ∑ k, SmoothForm.wedge (SmoothForm.mpullback proj hA.contMDiff_proj (b k)) (α k)))}
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Function.Periodic γ 1) (hγ₀ : γ 0 = b₀) :
    hD'.holonomyFlux σ (A.trivAt b₀) γ = hD.holonomyFlux σ (A.trivAt b₀) γ -
      ((∑ k, pathIntegral (b k).val γ 0 1 • c k : deRhamCohomology IF F 1) :
        deRhamCohomology IF F 1 ⧸ fluxGroup σ) := by
  have hcl (k) (x : M) := (hα k (proj x) (proj x) (A.mem_baseSet_trivAt (proj x))).1
  have h' := hD'.isSymplectic_add_sum_wedge hA hfp hr hvc hcl
  have hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet := hγ₀ ▸ A.mem_baseSet_trivAt b₀
  obtain ⟨Φ, hΦ⟩ := (MapFiber.Atlas.hasSymplecticTrivializationsAlongLoops_def ..).1 hL γ hγ hγp
  obtain ⟨Ψ, hΨ, h₀⟩ := hΦ.exists_apply_zero_eq b₀ hb₀
  rw [h'.holonomyFlux_eq hfp hA hγ hγp hΨ hb₀ h₀, h.holonomyFlux_eq hfp hA hγ hγp hΨ hb₀ h₀,
    hΨ.flux_transportDiffeotopy_add_wedge hD hfp hA hγ hr hvc σ.prop
      (SmoothForm.final_mem_diffeomorphStabilizer
        (hΨ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ h))
      hA.contMDiff_proj hb (fun k t ↦ hΨ.mk_mpullback_eq h hfp hA hL hγ hγ₀ h₀ (hα k) t)
      (fun k x ↦ A.mextDeriv_apply_pair_eq_zero_of_mem_closedForms hA (hcl k x)) hD',
    QuotientAddGroup.mk_sub]

/-- **A lift of the flux homomorphism gives a Hamiltonian connection.** Let `A` be a smooth atlas
of `proj : M → B`, over a path-connected σ-compact base, whose coordinate changes preserve a
symplectic form `σ` on the compact model fibre `F`, and which has symplectic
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
  -- Their pull-backs to the fibres are closed, and `τ'` restricts to `σ`, so the connection of
  -- `τ'` is a symplectic Ehresmann connection.
  have hr' := hr.add_sum_wedge_mpullback one_ne_zero hA.contMDiff_proj Finset.univ
    (fun k ↦ (b k).val) α
  have hD' := hr'.isEhresmannConnection hA hσ.isNondegenerate
  have hS' := hD'.isSymplectic_add_sum_wedge hA hfp hr hvc fun k x ↦
    (hα k (proj x) (proj x) (A.mem_baseSet_trivAt (proj x))).1
  refine (MapFiber.Atlas.isHamiltonianFibration_def ..).2 ⟨_, hD',
    (hS'.isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero hfp hA hL hσ.isNondegenerate b₀).2
      fun γ hγ hγp hγ₀ ↦ ?_⟩
  -- The restriction of `γ` to `[0, 1]`, a loop at `b₀`.
  let q : Path b₀ b₀ := (Function.Periodic.loop hγp hγ.continuous 0).cast hγ₀.symm hγ₀.symm
  have hq : ∀ t : unitInterval, q t = γ t := fun t ↦ by simp [q, Function.Periodic.loop_apply]
  -- The holonomy flux of `τ` along `γ` is the class of `g [γ]`, and that of `τ'` loses it.
  rw [hS.holonomyFlux_add_sum_wedge hfp hA hL hr hvc (fun k ↦ (b k).prop) hα hγ hγp hγ₀,
    ← holonomyFluxHom_loopClass hA hG hσ hL hτ hr hγ hγp hq, ← hg, AddMonoidHom.comp_apply,
    QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_sub, hb]
  simp only [homologyPeriodHom_loopClass_eq_pathIntegral ((b _).val.isSmoothForm.of_le (by simp))
      ((mem_closedForms IB _).1 (b _).prop) (hγ.of_le (by simp)) hq, sub_self,
    QuotientAddGroup.mk_zero]

/-- **Torsion loop transgressions lie in the flux group exactly when the flux homomorphism
vanishes on torsion.** Let `A` be a smooth atlas of `proj : M → B`, over a path-connected base,
whose coordinate changes preserve a symplectic form `σ` on the compact model fibre `F`, and
which has symplectic trivializations along loops. Let `τ` be a closed two-form on `M` that
restricts to `σ` on the fibres, with connection `hD`, and `b₀ : B`. Then the following are
equivalent: for every smooth `1`-periodic loop `γ` that agrees on `[0, 1]` with a loop `q`
whose class in `H₁(B; ℤ)` is torsion, and every symplectic trivialization `hΦ` along `γ`, the
loop transgression of the class `[τ]` lies in `Γ_σ`; and the flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of `hD` at `b₀` is zero on every torsion class. -/
theorem forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B) :
    (∀ {γ : ℝ → B} (_ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (_ : Function.Periodic γ 1)
      {q : Path (γ 0) (γ 0)}, (∀ t : unitInterval, q t = γ t) →
      HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
        AddCommGroup.torsion _ →
      ∀ {Φ : ℝ × F → M} (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ),
        hΦ.loopTransgression
            (deRhamCohomology.mk IM 2 ⟨τ, (SmoothForm.isClosed_iff_mem_closedForms τ).1 hτ⟩) ∈
          fluxGroup σ) ↔
      AddCommGroup.torsion _ ≤ (hD.holonomyFluxHom hA hG hσ hL hτ hr b₀).ker := by
  -- Along each loop, membership in `Γ_σ` is the vanishing of the flux homomorphism on its class.
  have key {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Function.Periodic γ 1)
      {q : Path (γ 0) (γ 0)} (hq : ∀ t : unitInterval, q t = γ t) {Φ : ℝ × F → M}
      (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ) :
      hΦ.loopTransgression
          (deRhamCohomology.mk IM 2 ⟨τ, (SmoothForm.isClosed_iff_mem_closedForms τ).1 hτ⟩) ∈
        fluxGroup σ ↔
      HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
        (hD.holonomyFluxHom hA hG hσ hL hτ hr b₀).ker := by
    have hb := A.mem_baseSet_trivAt (γ 0)
    rw [loopTransgression_mk_mem_fluxGroup_iff hD hr A.isProperMap_proj hA hγ hγp hΦ hb,
      holonomyFlux_eq_zero_iff_holonomyFluxHom_loopClass_eq_zero hA hG hσ hL hτ hr b₀ hγ hγp hq
        hb, AddMonoidHom.mem_ker]
  refine ⟨fun ht x hx ↦ ?_, fun hker _ hγ hγp _ hq htor _ hΦ ↦ (key hγ hγp hq hΦ).2 (hker htor)⟩
  -- Every class of `H₁(B; ℤ)` is that of a smooth loop at `b₀`.
  obtain ⟨x, rfl⟩ := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of B) b₀
    (.refl ℤ)).surjective x
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of x
  obtain ⟨γ, hγ, hγp, q, hq, rfl⟩ :=
    FundamentalGroup.exists_contMDiff_periodic_rep (J := IB) ⊤ g
  rw [HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk] at hx ⊢
  obtain rfl : γ 0 = b₀ := Path.apply_zero_eq_source_of_forall_apply_eq hq
  obtain ⟨Φ, hΦ⟩ := (MapFiber.Atlas.hasSymplecticTrivializationsAlongLoops_def ..).1 hL γ hγ hγp
  exact (key hγ hγp hq hΦ).1 (ht hγ hγp hq hx hΦ)

/-- **A lift of the flux homomorphism puts torsion loop transgressions in the flux group.** Let
`A` be a smooth atlas of `proj : M → B`, over a path-connected base, whose coordinate changes
preserve a symplectic form `σ` on the compact model fibre `F`, and which has symplectic
trivializations along loops. Let `τ` be a closed two-form on `M` that restricts to `σ` on the
fibres, with connection `hD`, and `b₀ : B`, and suppose that the flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of `hD` at `b₀` lifts to a homomorphism
`g : H₁(B; ℤ) → H¹_dR(F)`. Let `γ` be a smooth `1`-periodic loop, based anywhere, that agrees on
`[0, 1]` with a loop `q` whose class in `H₁(B; ℤ)` is torsion. Then for every symplectic
trivialization `hΦ` along `γ`, the loop transgression of the class `[τ]` lies in `Γ_σ`. -/
theorem loopTransgression_mem_fluxGroup_of_lift (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B)
    {g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1}
    (hg : (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
      hD.holonomyFluxHom hA hG hσ hL hτ hr b₀)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Function.Periodic γ 1)
    {q : Path (γ 0) (γ 0)} (hq : ∀ t : unitInterval, q t = γ t)
    (htor : HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
      AddCommGroup.torsion _)
    {Φ : ℝ × F → M} (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ) :
    hΦ.loopTransgression
        (deRhamCohomology.mk IM 2 ⟨τ, (SmoothForm.isClosed_iff_mem_closedForms τ).1 hτ⟩) ∈
      fluxGroup σ := by
  have := HasUniqueDiv.of_isTorsionFree ℝ (deRhamCohomology IF F 1)
  exact (forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker hA hG hσ hL hτ hr b₀).2
    (AddMonoidHom.torsion_le_ker_of_lift hg) hγ hγp hq htor hΦ

/-- **Torsion loop transgressions in the flux group give a lift of the flux homomorphism.** Let
`A` be a smooth atlas of `proj : M → B`, over a compact path-connected base, whose coordinate
changes preserve a symplectic form `σ` on the compact model fibre `F`, and which has
symplectic trivializations along loops, and let `b₀ : B`. Let `a ∈ H²_dR(M)` pull back to `[σ]`
along the inclusion of every fibre read in every chart of `A`, and suppose that for every smooth
`1`-periodic loop `γ` that agrees on `[0, 1]` with a loop `q` whose class in `H₁(B; ℤ)` is
torsion, and every symplectic trivialization `hΦ` along `γ`, the loop transgression of `a` lies in
`Γ_σ`. Then some closed two-form `τ` in the class `a` restricts to `σ` on the fibres, and the flux
homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` at `b₀` of the connection of `τ` lifts to a
homomorphism `g : H₁(B; ℤ) → H¹_dR(F)`. -/
theorem exists_closed_of_torsion_loopTransgression [CompactSpace B]
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (b₀ : B)
    {a : deRhamCohomology IM M 2}
    (ha : ∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
      deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
          ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
        deRhamCohomology.mk IF 2 σ)
    (ht : ∀ {γ : ℝ → B} (_ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (_ : Function.Periodic γ 1)
      {q : Path (γ 0) (γ 0)}, (∀ t : unitInterval, q t = γ t) →
      HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
        AddCommGroup.torsion _ →
      ∀ {Φ : ℝ × F → M} (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ),
        hΦ.loopTransgression a ∈ fluxGroup σ) :
    ∃ (τ : SmoothTwoForm IM M) (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ),
      deRhamCohomology.mk IM 2 ⟨τ, (SmoothForm.isClosed_iff_mem_closedForms τ).1 hτ⟩ = a ∧
      ∃ g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1,
        ∀ hD : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ),
          (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
            hD.holonomyFluxHom hA hG hσ hL hτ hr b₀ := by
  obtain ⟨τ, hτ, hr, rfl⟩ := A.exists_isClosed_restricts_of_map_eq hA hG
    ((SmoothForm.isClosed_iff_mem_closedForms _).2 σ.prop) ha
  refine ⟨τ, hτ, hr, rfl, ?_⟩
  have hD := hr.isEhresmannConnection hA hσ.isNondegenerate
  have hker : AddCommGroup.torsion _ ≤ (hD.holonomyFluxHom hA hG hσ hL hτ hr b₀).ker :=
    (forall_loopTransgression_mem_fluxGroup_iff_torsion_le_ker hA hG hσ hL hτ hr b₀).1 ht
  have := addGroupFG_homology_one IB (M := B)
  obtain ⟨g, hg⟩ := AddMonoidHom.exists_lift_of_torsion_le_ker _ hker
  exact ⟨g, fun _ ↦ hg⟩

end Lift

end TauCeti.IsEhresmannConnection

namespace TauCeti.MapFiber.Atlas

open IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [CompactSpace M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] [ConnectedSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}

/-- **The characterization of Hamiltonian fibrations over loops.** Let `A` be a smooth atlas of
`proj : M → B`, with compact connected total space, whose coordinate changes preserve a
symplectic form `σ` on the compact connected model fibre `F`, and which has symplectic
trivializations along loops, and let `b₀ : B`. The following are equivalent:
1. `A` is a Hamiltonian fibration for `σ`;
2. the structure group reduces to the Hamiltonian group: some smooth atlas `A'` of `proj` has
   coordinate changes in `SmoothForm.hamiltonianGroup σ` and differs from `A` by
   diffeomorphisms in `SmoothForm.diffeomorphStabilizer σ`;
3. some closed two-form `τ` on `M` restricts to `σ` on the fibres, and the flux homomorphism
   `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` at `b₀` of the connection of `τ` lifts to a homomorphism
   `g : H₁(B; ℤ) → H¹_dR(F)`;
4. some class `a ∈ H²_dR(M)` pulls back to `[σ]` along the inclusion of every fibre read in
   every chart of `A`, and for every smooth `1`-periodic loop `γ` that agrees on `[0, 1]` with a
   loop `q` whose class in `H₁(B; ℤ)` is torsion, and every symplectic trivialization `hΦ` along
   `γ`, the loop transgression of `a` lies in `Γ_σ`.

As the first statement does not mention `b₀`, whether the third holds does not depend on `b₀`. -/
theorem isHamiltonianFibration_tfae [ConnectedSpace M] (hA : A.IsContMDiff ∞ IB IF IM)
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (b₀ : B) :
    List.TFAE [
      A.IsHamiltonianFibration IM IB σ.val,
      ∃ A' : MapFiber.Atlas F proj, A'.IsContMDiff ∞ IB IF IM ∧
        A'.HasStructureGroup (SmoothForm.hamiltonianGroup σ.val) ∧
          A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ.val),
      -- The flux homomorphism is defined over a path-connected base, which `B` is, as the
      -- image of the connected `M`.
      haveI : ConnectedSpace B := A.connectedSpace_base
      haveI : PathConnectedSpace B := IB.pathConnectedSpace B
      ∃ (τ : SmoothTwoForm IM M) (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ)
        (g : ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1),
        ∀ hD : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ),
          (QuotientAddGroup.mk' (fluxGroup σ)).comp g =
            hD.holonomyFluxHom hA hS hσ hL hτ hr b₀,
      ∃ a : deRhamCohomology IM M 2,
        (∀ b b' (hb' : b' ∈ (A.trivAt b).baseSet),
          deRhamCohomology.map ((A.trivAt b).fiberInclusionMap hb')
              ((A.trivAt b).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b) hb') 2 a =
            deRhamCohomology.mk IF 2 σ) ∧
        ∀ {γ : ℝ → B} (_ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (_ : Function.Periodic γ 1)
          {q : Path (γ 0) (γ 0)}, (∀ t : unitInterval, q t = γ t) →
          HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q) ∈
            AddCommGroup.torsion _ →
          ∀ {Φ : ℝ × F → M} (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ),
            hΦ.loopTransgression a ∈ fluxGroup σ] := by
  -- `B` is the image of `M`, as the fibre is nonempty, so it is compact and path-connected.
  have : CompactSpace B := A.compactSpace_base
  have : ConnectedSpace B := A.connectedSpace_base
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  have hfp : IsProperMap proj := A.isProperMap_proj
  -- The connection of a closed form that restricts to `σ`.
  have hD {τ : SmoothTwoForm IM M} (hr : A.RestrictsTo σ.val τ) :=
    hr.isEhresmannConnection hA hσ.isNondegenerate
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨D, hD, h⟩ := (isHamiltonianFibration_def ..).1 h
    exact h.exists_reduction hfp hA
  tfae_have 2 → 1 := fun ⟨A', hA', hH, hAA'⟩ ↦
    isHamiltonianFibration_of_hasStructureGroup_hamiltonianGroup hfp hA hσ hA' hH hAA'
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨D, hD, h⟩ := (isHamiltonianFibration_def ..).1 h
    obtain ⟨τ, -, hτ, hr, -, h0⟩ := h.exists_closed_holonomyFluxHom_eq_zero hA hS hσ hL
    exact ⟨τ, hτ, hr, 0, fun hD' ↦ by rw [h0 b₀ hD', AddMonoidHom.comp_zero]⟩
  tfae_have 3 → 1 := fun ⟨τ, hτ, hr, g, hg⟩ ↦
    IsSymplectic.exists_isHamiltonian_of_lift hA hS hσ hL hτ hr b₀ g (hg (hD hr))
  tfae_have 3 → 4 := fun ⟨τ, hτ, hr, g, hg⟩ ↦
    ⟨_, fun _ _ hb' ↦ map_eq_of_restricts hA hr hτ hb', fun hγ hγp _ hq htor _ hΦ ↦
      loopTransgression_mem_fluxGroup_of_lift hA hS hσ hL hτ hr b₀ (hg (hD hr)) hγ hγp hq htor
        hΦ⟩
  tfae_have 4 → 3 := fun ⟨a, ha, ht⟩ ↦ by
    obtain ⟨τ, hτ, hr, -, g, hg⟩ :=
      IsEhresmannConnection.exists_closed_of_torsion_loopTransgression hA hS hσ hL b₀ ha ht
    exact ⟨τ, hτ, hr, g, hg⟩
  tfae_finish

end TauCeti.MapFiber.Atlas

end
