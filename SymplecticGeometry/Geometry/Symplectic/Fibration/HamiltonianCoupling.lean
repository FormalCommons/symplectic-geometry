/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
import SymplecticGeometry.Geometry.Symplectic.Fibration.ClosedNearFiber
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume

/-!
# Existence of the coupling form for Hamiltonian curvature

Let `A` be a smooth atlas of `proj : M → B` whose coordinate changes preserve a symplectic form
`σ` on the compact, connected model fibre `F`, and let `hD` be a smooth Ehresmann connection on
`proj` that is symplectic for `A` and `σ` and has Hamiltonian curvature. This file shows that `hD`
has a coupling two-form (`TauCeti.IsEhresmannConnection.IsCouplingTwoForm`): the existence part
of McDuff–Salamon [McDuffSalamon2017], Theorem 6.4.1, and of Guillemin–Lerman–Sternberg
[GuilleminLermanSternberg1996], Theorem 1.4.1.

The proof glues local forms, as in [McDuffSalamon2017], proof of Theorem 6.4.1. Start from a
two-form `τ` that restricts to `σ`, is vertically closed and has `hD` as its connection
(`TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed`). For every
`c : B`, `HasHamiltonianCurvature.exists_mextDeriv_eq_zero_fiberMean_eq_zero_near_fiber`
(`Fibration/ClosedNearFiber.lean`) gives an open `V c ∋ c` and a form `τ₀ c` that is closed over
`V c`, takes the values of `τ` on pairs with a vertical vector, and whose `fiberMean` vanishes.
Two of these forms are closed over `V c ∩ V c'`, restrict to `σ`, have the connection of `τ` and
have vanishing `fiberMean`, so they agree over `V c ∩ V c'`
(`TauCeti.IsEhresmannConnection.val_eq_of_fiberMean_eq_zero`). Hence the rough form whose value
at `p` is that of `τ₀ (proj p)` agrees with `τ₀ c` over all of `V c`. It is therefore smooth and
closed, being so near every point; it takes the values of `τ` on pairs with a vertical vector,
so it restricts to `σ` and has the connection of `τ`; and its `fiberMean` at `c` is that of
`τ₀ c`, which vanishes. By `TauCeti.IsEhresmannConnection.isCouplingTwoForm_iff_fiberMean`, it
is a coupling two-form.

## Main results

* `TauCeti.IsEhresmannConnection.exists_isCouplingTwoForm_of_hasHamiltonianCurvature`: a
  symplectic connection with Hamiltonian curvature has a coupling two-form.

## Implementation notes

The statement takes `[CompactSpace F]` and `[T2Space F]`, which `IsCouplingTwoForm` needs in
order to be stated, since its normalization is a fibre integral.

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
  -- The form `τg` takes at `p` the value of `τ₀ (proj p)`; it agrees with `τ₀ c` over `V c`.
  let τg : RoughForm IM M ℝ 2 := fun p ↦ (τ₀ (proj p)).val p
  have hτg (c : B) {p : M} (hp : proj p ∈ V c) : τg p = (τ₀ c).val p :=
    val_eq_of_fiberMean_eq_zero (V := V (proj p) ∩ V c) hD hA hσ.isNondegenerate hk
      (hτ₀σ _) (hτ₀σ c) (hτ₀D _) (hτ₀D c) (fun q hq ↦ hτ₀d _ q hq.1)
      (fun q hq ↦ hτ₀d c q hq.2) (fun d _ ↦ hτ₀m _ d) (fun d _ ↦ hτ₀m c d) p ⟨hcV _, hp⟩
  have hτgev (p : M) : ∀ᶠ q in 𝓝 p, τg q = (τ₀ (proj p)).val q :=
    Filter.eventually_of_mem (((hV _).preimage hA.contMDiff_proj.continuous).mem_nhds (hcV _))
      fun q hq ↦ hτg _ hq
  -- `τg` is smooth, since it agrees with a smooth form near every point.
  have hτgs : IsSmoothForm IM ∞ τg := (isSmoothForm_def _ _).2 fun p ↦
    ((τ₀ (proj p)).contMDiff p).congr_of_eventuallyEq ((hτgev p).mono fun q hq ↦ by simp only [hq])
  obtain ⟨τc, hτc⟩ : ∃ τc : SmoothTwoForm IM M, τc.val = τg :=
    ⟨⟨τg, hτgs.mem_smoothBundleForms⟩, rfl⟩
  have hτcτ (p : M) (u v : TangentSpace IM p) (hv : mfderiv IM IB proj p v = 0) :
      τc.val p ![u, v] = τ.val p ![u, v] := by
    rw [hτc]
    exact hτ₀τ _ p u v hv
  refine ⟨τc, (isCouplingTwoForm_iff_fiberMean hD hA hσ.isNondegenerate hk ho).2
    ⟨(SmoothForm.isClosed_def _).2 (funext fun p ↦ ?_),
      SmoothTwoForm.restrictsTo_of_apply_eq hτσ hτcτ,
      SmoothTwoForm.horizontalDistribution_eq_of_apply_eq hτcτ, fun c w₁ w₂ ↦ ?_⟩⟩
  · -- Near `p`, `τc` is `τ₀ (proj p)`, which is closed over `V (proj p)`.
    rw [hτc, mextDeriv_congr_of_eventuallyEq (hτgev p)]
    exact hτ₀d _ p (hcV _)
  · -- Over `c`, `τc` is `τ₀ c`, whose `fiberMean` vanishes.
    rw [← hτ₀m c c w₁ w₂, fiberMean_def, fiberMean_def, hτc]
    congr 1
    funext y
    rw [hτg c (by rw [(A.trivAt c).proj_symm_apply' (A.mem_baseSet_trivAt c)]; exact hcV c)]

end TauCeti.IsEhresmannConnection

end
