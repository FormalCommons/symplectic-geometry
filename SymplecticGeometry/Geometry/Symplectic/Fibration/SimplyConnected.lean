/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Connection
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import SymplecticGeometry.Geometry.Symplectic.Fibration.ContractedExtDeriv
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianCoupling
import SymplecticGeometry.Geometry.Symplectic.Fibration.Thurston
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField

/-!
# Fibrations with simply connected fibre

Let `A` be a smooth atlas of `proj : M → B` with compact total space `M`, whose coordinate changes
preserve a symplectic form `σ` on the connected model fibre `F`. This file shows that, when
every closed one-form on `F` is exact, and in particular when `F` is simply connected, some closed
two-form on `M` restricts to `σ` on the fibres of `A`; with a symplectic form on `B`, some
symplectic form on `M` does. This is McDuff–Salamon [McDuffSalamon2017], Corollary 6.4.3. In
Guillemin–Lerman–Sternberg [GuilleminLermanSternberg1996], the closed form comes from
Theorem 1.4.1 and the symplectic one from the weak coupling construction of §1.5.

The proof does not use the holonomy. Take a vertically closed two-form `τ` that restricts to `σ`
(`TauCeti.SmoothTwoForm.exists_restrictsTo_isVerticallyClosed`); its horizontal spaces form a
smooth Ehresmann connection, which is symplectic
(`TauCeti.IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed`). The curvature of a
symplectic connection, read on a fibre, is a symplectic vector field
(`TauCeti.IsEhresmannConnection.IsSymplectic.smoothCurvatureIn_mem_symplecticVectorFields`), and
its class in `deRhamCohomology IF F 1` vanishes, that group being trivial; so it is Hamiltonian
(`TauCeti.SmoothTwoForm.interiorClass_eq_zero_iff`). Then the connection has a coupling two-form
(`TauCeti.IsEhresmannConnection.exists_isCouplingTwoForm_of_hasHamiltonianCurvature`), which is
closed and restricts to `σ`. For a symplectic form `β` on `B`, the form `τ + K proj^* β` is
symplectic for large `K`
(`TauCeti.MapFiber.Atlas.exists_forall_ge_isSymplectic_add_smul_mpullback`).

The model fibre is compact because `M` is: when `B` is nonempty, `proj` is a proper map with a
trivialization over a nonempty base set (`Bundle.Trivialization.compactSpace_of_isProperMap`);
when `B` is empty, so is `M`, and the zero form will do. Likewise `B` is compact, being the image
of `M`, since every point of `B` lies in the base set of a chart and `F` is nonempty.

## Main results

* `TauCeti.IsEhresmannConnection.IsSymplectic.hasHamiltonianCurvature_of_subsingleton`: a
  symplectic connection whose model fibre has trivial first de Rham cohomology has Hamiltonian
  curvature.
* `TauCeti.MapFiber.Atlas.exists_isClosed_restrictsTo_of_subsingleton_deRhamCohomology`: a closed
  two-form restricting to `σ`, when the first de Rham cohomology of `F` is trivial.
* `TauCeti.MapFiber.Atlas.exists_isClosed_restrictsTo_of_simplyConnectedSpace` and
  `TauCeti.MapFiber.Atlas.exists_isSymplectic_restrictsTo_of_simplyConnectedSpace`: the closed and
  the symplectic form, for a simply connected fibre.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.4 (Corollary 6.4.3), with [McDuffSalamon2019Errata].
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §§1.4–1.5.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless] [T2Space M]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F}

omit [FiniteDimensional ℝ EF] in
/-- **Symplectic connections over a fibre without first cohomology have Hamiltonian
curvature.** Let `A` be a smooth atlas of `proj` with compact model fibre `F`, whose coordinate
changes preserve a symplectic form `σ` on `F`, and suppose that `deRhamCohomology IF F 1` is
trivial. Every smooth Ehresmann connection on `proj` that is symplectic for `A` and `σ` has
Hamiltonian curvature. -/
theorem IsEhresmannConnection.IsSymplectic.hasHamiltonianCurvature_of_subsingleton
    [CompactSpace F] [Subsingleton (deRhamCohomology IF F 1)]
    {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {hD : IsEhresmannConnection IM IB ∞ proj D}
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hS : hD.IsSymplectic A σ) : hD.HasHamiltonianCurvature A σ := by
  refine (hD.hasHamiltonianCurvature_def A σ).2 fun b' b hb v₁ v₂ hv₁ hv₂ ↦ ?_
  -- The curvature on the fibre is a symplectic vector field, whose class vanishes.
  obtain ⟨φ, hφ⟩ := (SmoothTwoForm.interiorClass_eq_zero_iff
    ⟨_, hS.smoothCurvatureIn_mem_symplecticVectorFields hA hAσ hσ hb hv₁ hv₂⟩).1
    (Subsingleton.elim _ _)
  rw [Submodule.coe_mk, coe_smoothCurvatureIn] at hφ
  exact ⟨fun y ↦ φ.val y 0, SmoothForm.contMDiff_apply_zero φ, hφ⟩

namespace MapFiber.Atlas

/-- **Closed connection two-forms for fibres without first cohomology.** Let `A` be a smooth
atlas of `proj : M → B`, with `M` compact, whose coordinate changes preserve a symplectic form
`σ` on the connected model fibre `F` of dimension `2 * k`, where `B`, `M` and `F` are Hausdorff,
without boundary and modelled on finite-dimensional spaces. If `deRhamCohomology IF F 1` is
trivial, some closed two-form on `M` restricts to `σ` on the fibres of `A`. -/
theorem exists_isClosed_restrictsTo_of_subsingleton_deRhamCohomology [CompactSpace M]
    [ConnectedSpace F] [T2Space F] [BoundarylessManifold IF F]
    [Subsingleton (deRhamCohomology IF F 1)] {k : ℕ} (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hk : Module.finrank ℝ EF = 2 * k) :
    ∃ τ : SmoothTwoForm IM M, τ.IsClosed ∧ A.RestrictsTo σ τ := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · -- Over an empty base, `M` is empty and every form will do.
    have : IsEmpty M := proj.isEmpty
    exact ⟨0, (SmoothForm.isClosed_def _).2 (funext isEmptyElim),
      restrictsTo_iff.2 fun b' ↦ isEmptyElim b'⟩
  have hp : IsProperMap proj := hA.contMDiff_proj.continuous.isProperMap
  have : CompactSpace F := (A.trivAt b₀).compactSpace_of_isProperMap (A.mem_baseSet_trivAt b₀) hp
  -- `B` is compact, being the image of `M`.
  have : CompactSpace B := by
    obtain ⟨y⟩ := (inferInstance : Nonempty F)
    have hsurj : Function.Surjective proj := fun b ↦
      ⟨(A.trivAt b).toOpenPartialHomeomorph.symm (b, y),
        (A.trivAt b).proj_symm_apply' (A.mem_baseSet_trivAt b)⟩
    exact ⟨by simpa [hsurj.range_eq] using isCompact_range hA.contMDiff_proj.continuous⟩
  -- A connection two-form, and its connection, which is symplectic.
  obtain ⟨τ, hτσ, hτv⟩ :=
    SmoothTwoForm.exists_restrictsTo_isVerticallyClosed hA hAσ hσ.isClosed
  have hS := (IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed hA hσ hτσ).2 hτv
  obtain ⟨τ', hτ'⟩ := IsEhresmannConnection.exists_isCouplingTwoForm_of_hasHamiltonianCurvature
    hA hAσ hσ hk hS (hS.hasHamiltonianCurvature_of_subsingleton hA hAσ hσ)
  exact ⟨τ', hτ'.isClosed, hτ'.restrictsTo⟩

/-- **Closed connection two-forms for simply connected fibres.** Let `A` be a smooth atlas of
`proj : M → B`, with `M` compact, whose coordinate changes preserve a symplectic form `σ` on the
simply connected model fibre `F` of dimension `2 * k`, where `B`, `M` and `F` are Hausdorff,
without boundary and modelled on finite-dimensional spaces. Then some closed two-form on `M`
restricts to `σ` on the fibres of `A`.

Milestone: *Compatible symplectic forms for fibrations with simply connected fibre*. -/
theorem exists_isClosed_restrictsTo_of_simplyConnectedSpace [CompactSpace M]
    [SimplyConnectedSpace F] [T2Space F] [BoundarylessManifold IF F] {k : ℕ}
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hk : Module.finrank ℝ EF = 2 * k) :
    ∃ τ : SmoothTwoForm IM M, τ.IsClosed ∧ A.RestrictsTo σ τ :=
  have := subsingleton_deRhamCohomology_one_of_simplyConnectedSpace (I := IF) (M := F)
  exists_isClosed_restrictsTo_of_subsingleton_deRhamCohomology hA hAσ hσ hk

/-- **Symplectic forms on fibrations with simply connected fibre.** Let `A` be a smooth atlas of
`proj : M → B`, with `M` compact, whose coordinate changes preserve a symplectic form `σ` on the
simply connected model fibre `F` of dimension `2 * k`, where `B`, `M` and `F` are Hausdorff,
without boundary and modelled on finite-dimensional spaces. If `B` carries a symplectic form, some
symplectic form on `M` restricts to `σ` on the fibres of `A`.

Milestone: *Compatible symplectic forms for fibrations with simply connected fibre*. -/
theorem exists_isSymplectic_restrictsTo_of_simplyConnectedSpace [CompactSpace M]
    [SimplyConnectedSpace F] [T2Space F] [BoundarylessManifold IF F] {k : ℕ}
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hAσ : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hk : Module.finrank ℝ EF = 2 * k) {β : SmoothTwoForm IB B} (hβ : β.IsSymplectic) :
    ∃ η : SmoothTwoForm IM M, η.IsSymplectic ∧ A.RestrictsTo σ η := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_isClosed_restrictsTo_of_simplyConnectedSpace hA hAσ hσ hk
  obtain ⟨K₀, hK₀⟩ :=
    exists_forall_ge_isSymplectic_add_smul_mpullback hA hσ.isNondegenerate hτσ hτ hβ
  exact ⟨_, hK₀ K₀ le_rfl⟩

end MapFiber.Atlas

end TauCeti

end
