/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Exhaustion
import SymplecticGeometry.Geometry.Symplectic.Fibration.ClosedNearFiber
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianHolonomy
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# The coupling form of a symplectic connection

Let `A` be a smooth atlas of `proj : M → B` whose coordinate changes preserve a symplectic form
`σ` on the compact, connected model fibre `F`, and let `hD` be a smooth Ehresmann connection on
`proj` that is symplectic for `A` and `σ`. This file shows that `hD` has a coupling two-form
(`TauCeti.IsEhresmannConnection.IsCouplingTwoForm`) when its curvature is Hamiltonian, and
assembles the coupling form theorem: McDuff–Salamon [McDuffSalamon2017], Theorem 6.4.1 and
Remark 6.4.2, and Guillemin–Lerman–Sternberg [GuilleminLermanSternberg1996], Theorems 1.4.1
and 1.4.3.

The existence proof glues local forms, as in [McDuffSalamon2017], proof of Theorem 6.4.1. Start
from a two-form `τ` that restricts to `σ`, is vertically closed and has `hD` as its connection
(`TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed`). For every
`c : B`, `HasHamiltonianCurvature.exists_mextDeriv_eq_zero_fiberMean_eq_zero_near_fiber`
(`Fibration/ClosedNearFiber.lean`) gives an open `V c ∋ c` and a form `τ₀ c` that is closed over
`V c`, takes the values of `τ` on pairs with a vertical vector, and whose `fiberMean` vanishes.
Two of these forms are closed over `V c ∩ V c'`, restrict to `σ`, have the connection of `τ` and
have vanishing `fiberMean`, so they agree over `V c ∩ V c'`
(`TauCeti.IsEhresmannConnection.val_eq_of_fiberMean_eq_zero`). Hence they glue, on the open
cover of `M` by the preimages of the sets `V c`, to a smooth form that agrees with `τ₀ c`, and
has the same exterior derivative, over all of `V c`
(`TauCeti.SmoothForm.exists_eq_of_eqOn_inter`, `DifferentialForm/Exhaustion.lean`). It is
therefore closed; it takes the values of `τ` on pairs with a vertical vector, so it restricts
to `σ` and has the connection of `τ`; and its `fiberMean` at `c` is that of
`τ₀ c`, which vanishes. By `TauCeti.IsEhresmannConnection.isCouplingTwoForm_iff_fiberMean`, it
is a coupling two-form.

## Main results

* `TauCeti.IsEhresmannConnection.exists_isCouplingTwoForm_of_hasHamiltonianCurvature`: a
  symplectic connection with Hamiltonian curvature has a coupling two-form.
* `TauCeti.IsEhresmannConnection.exists_isClosed_iff_and_existsUnique_isCouplingTwoForm`: for a
  compact total space, a closed two-form with fibres `σ` and connection `hD` exists exactly when
  the holonomy of `hD` around discs is Hamiltonian; then `hD` has a unique coupling two-form, and
  every such closed form is the coupling two-form plus the pull-back of a unique closed two-form
  on `B`. The directions of the equivalence are
  `TauCeti.IsEhresmannConnection.hasHamiltonianCurvature_of_isClosed` with
  `hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature`, and
  `hasHamiltonianCurvature_of_hasHamiltonianDiscHolonomy` with the existence result above;
  uniqueness is `TauCeti.IsEhresmannConnection.IsCouplingTwoForm.unique`, and the last part is
  `TauCeti.MapFiber.Atlas.eq_add_mpullback_of_isClosed`.

## Implementation notes

Both statements take `[CompactSpace F]` and `[T2Space F]`, which `IsCouplingTwoForm` needs in
order to be stated, since its normalization is a fibre integral. The milestone also takes a
compact `M`, which makes `proj` proper, as the holonomy results need. Its model fibre lies in
`Type`, as in `Fibration/HamiltonianHolonomy.lean`. It needs no hypothesis on the dimension of
`F`: a nondegenerate form makes that dimension even (`TauCeti.SymplecticForm.even_finrank`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4 (proof of Theorem 6.4.1), with [McDuffSalamon2019Errata].
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.4.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M]
  {proj : M → B} {A : MapFiber.Atlas F proj}

/-- **Existence of the coupling two-form.** Let `A` be a smooth symplectic atlas of
`proj : M → B` (its coordinate changes preserve `σ`) with compact, connected model fibre `F`,
where `M` and `B` are Hausdorff, without boundary and modelled on finite-dimensional spaces, `F`
is Hausdorff, without boundary and modelled on a finite-dimensional space, and `σ` is a
symplectic form on `F` of dimension `2 * k`.
Every smooth Ehresmann connection `hD` on `proj` that is symplectic for `A` and `σ` and has
Hamiltonian curvature has a coupling two-form. -/
theorem exists_isCouplingTwoForm_of_hasHamiltonianCurvature [ConnectedSpace F] [CompactSpace F]
    [T2Space F] [BoundarylessManifold IF F] {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
    {hD : IsEhresmannConnection IM IB ∞ proj D} {σ : SmoothTwoForm IF F} {k : ℕ}
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hk : Module.finrank ℝ EF = 2 * k) (hS : hD.IsSymplectic A σ)
    (hH : hD.HasHamiltonianCurvature A σ) :
    ∃ τ : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ τ := by
  have ho := hAσ.mono
    (SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup hσ.isNondegenerate hk)
  -- A connection two-form `τ` of `hD`, and normalized forms `τ₀ c` closed over `V c ∋ c`.
  obtain ⟨τ, hτσ, hτv, rfl⟩ := hS.exists_restrictsTo_isVerticallyClosed hA hAσ hσ
  choose V hV hcV τ₀ hτ₀d hτ₀τ hτ₀m hτ₀σ hτ₀D using fun c ↦
    hH.exists_mextDeriv_eq_zero_fiberMean_eq_zero_near_fiber (by simp) hA hAσ
      hσ.isNondegenerate hk hτv hτσ c
  -- Any two of the forms `τ₀ c` agree where both are defined, so they glue to a form `τc`
  -- equal to `τ₀ c`, with the same exterior derivative, over `V c`.
  obtain ⟨τc, hτc⟩ := SmoothForm.exists_eq_of_eqOn_inter (η := τ₀) (V := fun c ↦ proj ⁻¹' V c)
    (fun c ↦ (hV c).preimage hA.contMDiff_proj.continuous) (fun p ↦ ⟨proj p, hcV _⟩)
    fun c c' p hp ↦ val_eq_of_fiberMean_eq_zero (V := V c ∩ V c') hD hA hσ.isNondegenerate hk
      (hτ₀σ c) (hτ₀σ c') (hτ₀D c) (hτ₀D c') (fun q hq ↦ hτ₀d c q hq.1)
      (fun q hq ↦ hτ₀d c' q hq.2) (fun d _ ↦ hτ₀m c d) (fun d _ ↦ hτ₀m c' d) p hp
  have hτcτ (p : M) (u v : TangentSpace IM p) (hv : mfderiv IM IB proj p v = 0) :
      τc.val p ![u, v] = τ.val p ![u, v] := by
    rw [(hτc _ p (hcV _)).1]
    exact hτ₀τ _ p u v hv
  refine ⟨τc, (isCouplingTwoForm_iff_fiberMean hD hA hσ.isNondegenerate hk ho).2
    ⟨(SmoothForm.isClosed_def _).2 (funext fun p ↦ ?_),
      hτσ.of_apply_eq hτcτ,
      SmoothTwoForm.horizontalDistribution_eq_of_apply_eq hτcτ, fun c w₁ w₂ ↦ ?_⟩⟩
  · -- Near `p`, `τc` is `τ₀ (proj p)`, which is closed over `V (proj p)`.
    rw [← mextDerivₗ_apply, (hτc _ p (hcV _)).2, mextDerivₗ_apply]
    exact hτ₀d _ p (hcV _)
  · -- Over `c`, `τc` is `τ₀ c`, whose `fiberMean` vanishes.
    rw [← hτ₀m c c w₁ w₂, fiberMean_def, fiberMean_def]
    congr 1
    funext y
    rw [(hτc c _ (by
      rw [Set.mem_preimage, (A.trivAt c).proj_symm_apply' (A.mem_baseSet_trivAt c)]
      exact hcV c)).1]

end TauCeti.IsEhresmannConnection

namespace TauCeti.IsEhresmannConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless] {F : Type}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M]
  {proj : M → B} {A : MapFiber.Atlas F proj} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **The coupling form of a symplectic connection.** Let `A` be a smooth atlas of
`proj : M → B`, with `M` compact, whose coordinate changes preserve a symplectic form `σ` on the
compact, connected model fibre `F`, and let `hD` be a smooth Ehresmann connection on `proj` that
is symplectic for `A` and `σ`. Then:
1. some closed two-form on `M` restricts to `σ` on the fibres and has `D` as its horizontal
   distribution exactly when the holonomy of `hD` around every loop that bounds a smooth disc,
   read in any chart of `A` at its base point, is a Hamiltonian diffeomorphism of `σ`;
2. in that case `hD` has exactly one coupling two-form;
3. if `τ` is a coupling two-form of `hD`, every closed two-form `τ'` that restricts to `σ` and has
   `D` as its horizontal distribution is `τ + proj^* β` for exactly one closed two-form `β`
   on `B`.

Milestone: *Coupling form of a symplectic connection*. -/
theorem exists_isClosed_iff_and_existsUnique_isCouplingTwoForm [CompactSpace M]
    [CompactSpace F] [ConnectedSpace F] {σ : SmoothTwoForm IF F} (hσ : σ.IsSymplectic)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hS : hD.IsSymplectic A σ) :
    ((∃ τ : SmoothTwoForm IM M, τ.IsClosed ∧ A.RestrictsTo σ τ ∧
        SmoothTwoForm.horizontalDistribution IB proj τ = D) ↔
      hD.HasHamiltonianDiscHolonomy A σ) ∧
    (hD.HasHamiltonianDiscHolonomy A σ → ∃! τ : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ τ) ∧
    ∀ τ τ' : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ τ → τ'.IsClosed →
      A.RestrictsTo σ τ' → SmoothTwoForm.horizontalDistribution IB proj τ' = D →
      ∃! β : SmoothTwoForm IB B,
        β.IsClosed ∧ τ' = τ + SmoothForm.mpullback proj hA.contMDiff_proj β := by
  have hfp : IsProperMap proj := hA.contMDiff_proj.continuous.isProperMap
  -- The model fibre is nonempty and carries a nondegenerate form, so its dimension is even.
  obtain ⟨y⟩ := (inferInstance : Nonempty F)
  obtain ⟨k, hk⟩ := (hσ.isNondegenerate.symplecticFormAt y).even_finrank
  -- `TangentSpace IF y` is `EF` by definition, so `hk` is a statement about `EF`.
  replace hk : Module.finrank ℝ EF = 2 * k := hk.trans (two_mul k).symm
  have ho := hAσ.mono
    (SmoothForm.diffeomorphStabilizer_le_orientationPreservingSubgroup hσ.isNondegenerate hk)
  have hex (hH : hD.HasHamiltonianDiscHolonomy A σ) :
      ∃ τ : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ τ :=
    exists_isCouplingTwoForm_of_hasHamiltonianCurvature hA hAσ hσ hk hS
      (hasHamiltonianCurvature_of_hasHamiltonianDiscHolonomy hσ hfp hA hAσ hS hH)
  refine ⟨⟨?_, fun hH ↦ ?_⟩, fun hH ↦ ?_, fun τ τ' h hτ'c hτ' hτ'D ↦ ?_⟩
  · rintro ⟨τ, hτc, hτσ, rfl⟩
    exact hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature hσ hfp hA hAσ hS
      (hasHamiltonianCurvature_of_isClosed hD le_rfl hA hτc hτσ)
  · obtain ⟨τ, h⟩ := hex hH
    exact ⟨τ, h.isClosed, h.restrictsTo, h.horizontalDistribution_eq⟩
  · obtain ⟨τ, h⟩ := hex hH
    exact ⟨τ, h, fun τ' h' ↦ (h.unique hA hσ.isNondegenerate hk ho h').symm⟩
  · exact MapFiber.Atlas.eq_add_mpullback_of_isClosed hA hσ.isNondegenerate h.isClosed hτ'c
      h.restrictsTo hτ' (h.horizontalDistribution_eq.trans hτ'D.symm)

end TauCeti.IsEhresmannConnection

end
