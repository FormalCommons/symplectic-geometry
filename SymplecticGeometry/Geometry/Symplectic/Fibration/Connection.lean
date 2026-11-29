/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.HorizontalDistribution
public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Topology.Connected.Clopen
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Symplectic connections

Let `proj : M → B` be a map with an atlas `A` whose model fibre `F` carries a two-form `σ`, and
let `D` be an Ehresmann connection on `proj`. The connection is *symplectic* when parallel
transport along every smooth curve of `B`, read in the model fibre through any two charts of
`A`, pulls `σ` back to itself. For an atlas whose coordinate changes preserve `σ`, the fibres
carry the forms that the charts carry to `σ`, and the condition says that transport is a
symplectomorphism between these fibre forms.

## Main definitions

* `TauCeti.IsEhresmannConnection.IsSymplectic hD A σ`: transport by `D` along every smooth
  curve, read in any two charts of `A`, preserves `σ`.

## Main results

* `TauCeti.IsEhresmannConnection.mdifferentiable_parallelTransportIn`: for a proper map with a
  smooth atlas, transport read in two charts of the atlas is differentiable.
* `TauCeti.IsEhresmannConnection.isSymplectic_iff_forall_exists`: for a proper map with a smooth
  atlas whose coordinate changes preserve `σ`, it suffices to check one pair of charts for each
  curve and pair of times, as a change of charts conjugates transport by coordinate changes
  (`TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange`).
* `IsSymplectic.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer`, in the namespace
  `TauCeti.IsEhresmannConnection`: the diffeomorphisms of the model fibre given by transport in
  the charts of a smooth atlas lie in the stabilizer of `σ`.
* `TauCeti.IsEhresmannConnection.mpullback_comp_fiberInclusionMap_of_eqOn_parallelTransport`:
  a map that agrees with transport on a fibre, composed with the inclusion of that fibre in a
  chart, is transport read in two charts followed by the inclusion of the later fibre, so a form
  pulls back along it as along that composite.
* `TauCeti.SmoothTwoForm.mlieDerivForm_apply_eq_mextDeriv_apply`: for a smooth atlas of `proj`,
  a two-form `τ` and a `C¹` vector field `X` with horizontal values, the Lie derivative of `τ`
  along `X` agrees on pairs of vertical vectors with `dτ` contracted with `X`. By Cartan's formula
  it is `ι_X dτ + d ι_X τ`, and the second term vanishes there because `ι_X τ` is semibasic, so
  that its derivative pulls back to zero on the fibres
  (`Bundle.Trivialization.mextDeriv_apply_eq_zero_of_isSemibasic`).
* `TauCeti.SmoothTwoForm.IsVerticallyClosed.mlieDerivForm_apply_eq_zero`: if moreover `τ` is
  vertically closed, that Lie derivative vanishes on pairs of vertical vectors.
* `TauCeti.SmoothTwoForm.IsVerticallyClosed.hasDerivAt_mpullback_comp_zero`: for a jointly `C¹`
  time-dependent field `X` with complete suspension and horizontal values at time `t`, and a map
  `ι` that the flow of `X` from `s` to `t` carries into one fibre, the pull-back of a vertically
  closed `τ` along the flow from `s` to `u` composed with `ι` has zero velocity at `u = t`. This
  is Tau Ceti's `TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_self`, moved to the base time
  `s` by `TauCeti.timeDependentFlowOf_trans`, combined with the lemma above. Applied to the field
  that the following lemma of `ParallelTransport/Smooth.lean` gives,
  `IsEhresmannConnection.exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet`,
  it shows that over a short interval transport carries the pull-back of `τ` to one fibre to its
  pull-back to the other.
* `TauCeti.SmoothTwoForm.IsVerticallyClosed.mpullback_parallelTransportIn`: for a proper map
  with a smooth atlas `A` and a vertically closed `τ` whose horizontal spaces form an Ehresmann
  connection, transport along any smooth curve, read in two charts of `A`, carries the pull-back
  of `τ` to the later fibre to its pull-back to the earlier one. The times between which this
  holds form a transitive relation (`IsEhresmannConnection.parallelTransportIn_parallelTransportIn`)
  that holds between any two times of an interval that `γ` maps into the base set of one
  trivialization by the short-interval case, so `Continuous.induction₂_of_mapsTo_nhds` gives
  it for all times, as in
  `TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`.
* `TauCeti.SmoothTwoForm.IsVerticallyClosed.isSymplectic`: if moreover `τ` restricts to `σ` on
  the fibres of `A`, its connection is symplectic for `A` and `σ`.
* `TauCeti.IsEhresmannConnection.isSymplectic_add_sum_wedge`: the same holds for
  `τ + ∑ k, proj^* (b k) ∧ α k`, where the one-forms `α k` on `M` are closed on each fibre, since
  adding these wedges keeps `τ` vertically closed and does not change its restriction to the
  fibres.
* `TauCeti.IsEhresmannConnection.IsSymplectic.mextDeriv_apply_eq_zero`: for a proper map with a
  smooth atlas `A`, and a two-form `τ` that restricts to `σ` on the fibres of `A` and whose
  horizontal spaces form a symplectic connection, `dτ(η₁, η₂, v) = 0` at each `x` for vertical
  `η₁ η₂` and horizontal `v`. The field through `v` of
  `IsEhresmannConnection.exists_timeDependentField_eqOn_parallelTransport_apply_eq` has a flow
  that is transport near time `0`, so the pull-backs of `τ` along it to the fibre of `x` stay
  equal to `σ`. So the pull-back of the Lie derivative of `τ` along the field vanishes
  (`TauCeti.mpullback_mlieDerivForm_apply_eq_zero_of_eventuallyEq_const`), and
  `mlieDerivForm_apply_eq_mextDeriv_apply` with `ContinuousAlternatingMap.map_vecCons_rotate`
  turns this into the claim.
* `TauCeti.IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed`: for a smooth atlas with
  compact model fibre, a symplectic `σ`, and a two-form `τ` that restricts to `σ` on the fibres,
  the connection of `τ` is symplectic exactly when `τ` is vertically closed (McDuff–Salamon,
  Lemma 6.3.5). One direction is `IsVerticallyClosed.isSymplectic`; the other
  is `IsSymplectic.mextDeriv_apply_eq_zero` with
  `TauCeti.SmoothTwoForm.isVerticallyClosed_iff_forall_mem_horizontalDistribution`. Compactness
  of `F` makes `proj` proper (`TauCeti.MapFiber.Atlas.isProperMap_proj`).
* `TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed`: if
  moreover the coordinate changes of `A` preserve `σ`, every symplectic connection is the
  connection of a vertically closed two-form that restricts to `σ`. The form that
  `TauCeti.SmoothTwoForm.exists_restrictsTo_horizontalDistribution_eq` builds has that
  connection, and the previous result shows that it is vertically closed.

## Implementation notes

Transport is only meaningful for a proper `proj`; elsewhere the definition takes junk values,
and the results here assume properness.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.3, Lemma 6.3.5.
* [V. Guillemin, E. Lerman, S. Sternberg, *Symplectic Fibrations and Multiplicity
  Diagrams*][GuilleminLermanSternberg1996], §1.2.
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {n : ℕ∞} {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  (hD : IsEhresmannConnection IM IB n proj D) (A : MapFiber.Atlas F proj)
  (σ : SmoothTwoForm IF F)

/-- An Ehresmann connection `D` on `proj` is *symplectic* for an atlas `A` of `proj` and a
two-form `σ` on its model fibre when, for every smooth curve `γ` in `B`, all times `s` and `t`,
and all charts `A.trivAt b` and `A.trivAt b'` whose base sets contain `γ s` and `γ t`, parallel
transport along `γ` from `s` to `t`, read in these charts, pulls `σ` back to `σ`. -/
def IsSymplectic : Prop :=
  ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → ∀ s t : ℝ, ∀ b b' : B,
    γ s ∈ (A.trivAt b).baseSet → γ t ∈ (A.trivAt b').baseSet →
      mpullback IF IF (hD.parallelTransportIn (A.trivAt b) (A.trivAt b') γ s t) σ.val = σ.val

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
theorem isSymplectic_def :
    hD.IsSymplectic A σ ↔ ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → ∀ s t : ℝ, ∀ b b' : B,
      γ s ∈ (A.trivAt b).baseSet → γ t ∈ (A.trivAt b').baseSet →
        mpullback IF IF (hD.parallelTransportIn (A.trivAt b) (A.trivAt b') γ s t) σ.val =
          σ.val :=
  Iff.rfl

variable {hD A σ}

omit [IsManifold IF ∞ F] in
/-- For a `C^n` Ehresmann connection, `1 ≤ n`, on a proper map with a smooth atlas `A`, and a
`C^(n+1)` curve `γ`, transport along `γ` from `s` to `t`, read in charts of `A` whose base
sets contain `γ s` and `γ t`, is differentiable. -/
theorem mdifferentiable_parallelTransportIn (hn : 1 ≤ n) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ)
    {s t : ℝ} {b b' : B} (hs : γ s ∈ (A.trivAt b).baseSet) (ht : γ t ∈ (A.trivAt b').baseSet) :
    MDifferentiable IF IF (hD.parallelTransportIn (A.trivAt b) (A.trivAt b') γ s t) :=
  (hD.contMDiff_parallelTransportIn hn (hA.contMDiff_proj.of_le (by exact_mod_cast le_top)) hfp
    hγ ((hA.contMDiffOn_trivAt_symm b).of_le (by simp)) ((hA.contMDiffOn_trivAt b').of_le (by simp))
    hs ht).mdifferentiable (by simpa using (one_pos.trans_le hn).ne')

/-- **One pair of charts suffices.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper map `proj` with a smooth atlas `A` whose coordinate changes preserve `σ`. Then `D` is
symplectic exactly when, for every smooth curve `γ` and all times `s` and `t`, transport along
`γ` from `s` to `t` pulls `σ` back to `σ` when read in some pair of charts of `A` whose base sets
contain `γ s` and `γ t`. -/
theorem isSymplectic_iff_forall_exists (hn : 1 ≤ n) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) :
    hD.IsSymplectic A σ ↔ ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → ∀ s t : ℝ,
      ∃ b b' : B, γ s ∈ (A.trivAt b).baseSet ∧ γ t ∈ (A.trivAt b').baseSet ∧
        mpullback IF IF (hD.parallelTransportIn (A.trivAt b) (A.trivAt b') γ s t) σ.val =
          σ.val := by
  refine ⟨fun h γ hγ s t ↦ ⟨γ s, γ t, A.mem_baseSet_trivAt _, A.mem_baseSet_trivAt _,
    h γ hγ s t _ _ (A.mem_baseSet_trivAt _) (A.mem_baseSet_trivAt _)⟩,
    fun h γ hγ s t b₂ b₂' hs₂ ht₂ ↦ ?_⟩
  obtain ⟨b, b', hs, ht, hT⟩ := h γ hγ s t
  obtain ⟨φ, hφ, hφe⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hH b₂ b (γ s) hs₂ hs
  obtain ⟨φ', hφ', hφ'e⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hH b' b₂' (γ t) ht ht₂
  have hn' : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hf := hA.contMDiff_proj.of_le hn'
  have hconj : hD.parallelTransportIn (A.trivAt b₂) (A.trivAt b₂') γ s t =
      φ' ∘ hD.parallelTransportIn (A.trivAt b) (A.trivAt b') γ s t ∘ φ := by
    funext v
    rw [comp_apply, comp_apply, hφe, hφ'e]
    exact hD.parallelTransportIn_coordChange hn hf hfp (hγ.of_le hn') hs hs₂ ht v
  have hT' := hD.mdifferentiable_parallelTransportIn hn hfp hA (hγ.of_le hn') hs ht
  have hdiff (ψ : F ≃ₘ⟮IF, IF⟯ F) : MDifferentiable IF IF ψ := ψ.mdifferentiable (by simp)
  have hstab {ψ : F ≃ₘ⟮IF, IF⟯ F} (hψ : ψ ∈ SmoothForm.diffeomorphStabilizer σ) :
      mpullback IF IF ψ σ.val = σ.val :=
    funext (SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 hψ)
  rw [hconj, mpullback_comp (hT'.comp (hdiff φ)) (hdiff φ'), hstab hφ',
    mpullback_comp (hdiff φ) hT', hT, hstab hφ]

/-- **Transport by a symplectic connection is symplectic.** For a symplectic smooth Ehresmann
connection on a proper map with a smooth atlas `A`, transport along a smooth curve from `s` to
`t`, read as a diffeomorphism of the model fibre in two charts of `A` whose base sets contain
`γ s` and `γ t`, lies in the stabilizer of `σ`. -/
theorem IsSymplectic.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer
    {hD : IsEhresmannConnection IM IB ∞ proj D}
    (h : hD.IsSymplectic A σ) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {s t : ℝ} {b b' : B}
    (hs : γ s ∈ (A.trivAt b).baseSet) (ht : γ t ∈ (A.trivAt b').baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b') γ s t le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp))
        (hA.isContMDiff_trivAt b) (hA.isContMDiff_trivAt b') hs ht ∈
      SmoothForm.diffeomorphStabilizer σ := by
  rw [SmoothForm.mem_diffeomorphStabilizer_iff_forall, coe_parallelTransportInDiffeomorph]
  exact congrFun (h γ hγ s t b b' hs ht)

omit [IsManifold IF ∞ F] in
/-- **Pull-backs along a map that is transport on a fibre.** Let `D` be a smooth Ehresmann
connection on a proper map with a smooth atlas `A`, `γ` a smooth curve in `B`, and `ψ : M → M` a
map that agrees with transport along `γ` from `s` to `t` on the fibre over `γ s`. For charts
`A.trivAt b₁` and `A.trivAt b₂` whose base sets contain `γ s` and `γ t`, the pull-back of a form
`α` along `ψ` composed with the inclusion of the fibre over `γ s` is the pull-back, along
transport read in these charts, of the pull-back of `α` to the fibre over `γ t`. -/
theorem mpullback_comp_fiberInclusionMap_of_eqOn_parallelTransport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {hD : IsEhresmannConnection IM IB ∞ proj D} (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ((⊤ : ℕ∞) + 1) γ)
    {s t : ℝ} {b₁ b₂ : B} (hs₁ : γ s ∈ (A.trivAt b₁).baseSet) (ht₂ : γ t ∈ (A.trivAt b₂).baseSet)
    {ψ : M → M} (hψ : Set.EqOn ψ (hD.parallelTransport γ s t) (proj ⁻¹' {γ s}))
    (α : RoughForm IM M V k) :
    mpullback IF IM (ψ ∘ (A.trivAt b₁).fiberInclusionMap hs₁) α =
      mpullback IF IF (hD.parallelTransportIn (A.trivAt b₁) (A.trivAt b₂) γ s t)
        (mpullback IF IM ((A.trivAt b₂).fiberInclusionMap ht₂) α) := by
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj :=
    hA.contMDiff_proj.of_le ENat.coe_top_add_one.le
  -- On the fibre over `γ s`, `ψ` is transport followed by the inclusion of the fibre over `γ t`.
  have hψι : ψ ∘ (A.trivAt b₁).fiberInclusionMap hs₁ = (A.trivAt b₂).fiberInclusionMap ht₂ ∘
      hD.parallelTransportIn (A.trivAt b₁) (A.trivAt b₂) γ s t := funext fun y ↦ by
    rw [comp_apply, comp_apply, hψ ((A.trivAt b₁).proj_fiberInclusionMap hs₁ y),
      hD.fiberInclusionMap_parallelTransportIn le_top hf hfp hγ hs₁ ht₂]
  have hP := hD.mdifferentiable_parallelTransportIn le_top hfp hA hγ hs₁ ht₂
  have hι₂ : MDifferentiable IF IM ((A.trivAt b₂).fiberInclusionMap ht₂) :=
    ((A.trivAt b₂).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b₂)
      ht₂).mdifferentiable (by simp)
  rw [hψι, mpullback_comp hP hι₂]

end IsEhresmannConnection

namespace SmoothTwoForm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {τ : SmoothTwoForm IM M}

/-- **Lie derivatives along horizontal fields.** Let `A` be a smooth atlas of `proj` and `τ` a
two-form on `M`. For a `C¹` vector field `X` on `M` whose values lie in the horizontal spaces of
`τ`, and vertical vectors `η₁ η₂` at `x`, the Lie derivative of `τ` along `X` takes at `x` the
value `dτ(X x, η₁, η₂)` on `(η₁, η₂)`. -/
theorem mlieDerivForm_apply_eq_mextDeriv_apply (hA : A.IsContMDiff ∞ IB IF IM)
    {X : Π x : M, TangentSpace IM x}
    (hX : ContMDiff IM IM.tangent 1 fun y ↦ (X y : TangentBundle IM M))
    (hXh : ∀ x, X x ∈ horizontalDistribution IB proj τ x) {x : M} {η₁ η₂ : TangentSpace IM x}
    (hη₁ : η₁ ∈ (mfderiv IM IB proj x).ker) (hη₂ : η₂ ∈ (mfderiv IM IB proj x).ker) :
    mlieDerivForm X τ.val x ![η₁, η₂] = mextDeriv τ.val x ![X x, η₁, η₂] := by
  -- The contraction `ι_X τ` vanishes on vertical vectors, as `X` is horizontal.
  have hsb : RoughForm.IsSemibasic IB proj (RoughForm.interior X τ.val) := by
    refine RoughForm.isSemibasic_iff_of_degree_one.2 fun y v hv ↦ ?_
    rw [RoughForm.interior_apply]
    exact val_eq_zero_of_mem_horizontalDistribution_of_mem_ker (hXh y) hv
  have hsm : IsSmoothBundleForm (I := IM) (F := ℝ) (V := Trivial M ℝ) 1
      (RoughForm.interior X τ.val) :=
    (isSmoothBundleForm_def 1 _).2 ((τ.isSmoothForm.of_le (by simp)).interior hX).contMDiff
  rw [SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add (hX.mdifferentiable one_ne_zero),
    Pi.add_apply, ContinuousAlternatingMap.add_apply,
    (A.trivAt (proj x)).mextDeriv_apply_eq_zero_of_isSemibasic
      (hA.mdifferentiable_trivAt (by simp) _) ((hA.contMDiffOn_trivAt_symm _).of_le (by simp))
      hsb hsm (A.mem_baseSet_trivAt _) (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩), add_zero,
    RoughForm.interior_apply]

/-- **Lie derivatives of a vertically closed form along horizontal fields.** Let `A` be a smooth
atlas of `proj` and `τ` a two-form on `M` that is vertically closed for `proj`. For a `C¹` vector
field `X` on `M` whose values lie in the horizontal spaces of `τ`, the Lie derivative of `τ` along
`X` vanishes at every point on every pair of vertical vectors. -/
theorem IsVerticallyClosed.mlieDerivForm_apply_eq_zero (hA : A.IsContMDiff ∞ IB IF IM)
    (h : IsVerticallyClosed IB proj τ) {X : Π x : M, TangentSpace IM x}
    (hX : ContMDiff IM IM.tangent 1 fun y ↦ (X y : TangentBundle IM M))
    (hXh : ∀ x, X x ∈ horizontalDistribution IB proj τ x) {x : M} {η₁ η₂ : TangentSpace IM x}
    (hη₁ : η₁ ∈ (mfderiv IM IB proj x).ker) (hη₂ : η₂ ∈ (mfderiv IM IB proj x).ker) :
    mlieDerivForm X τ.val x ![η₁, η₂] = 0 := by
  rw [mlieDerivForm_apply_eq_mextDeriv_apply hA hX hXh hη₁ hη₂]
  exact h.mextDeriv_apply_eq_zero₁₂ hη₁ hη₂ (X x)

section Transport

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {τ : SmoothTwoForm IM M}

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- **Horizontal flows, restricted to fibres.** Let `A` be a smooth atlas of `proj`, `τ` a
vertically closed two-form on `M`, and `X` a jointly `C¹` time-dependent vector field on `M` with
complete suspension, whose values at time `t` lie in the horizontal spaces of `τ`. If `ι : N → M`
is differentiable at `x` and the flow of `X` from `s` to `t` maps the image of `ι` into one fibre
of `proj`, then the pull-backs of `τ` at `x` along the flow from `s` to `u` composed with `ι` have
velocity zero at `u = t`. -/
theorem IsVerticallyClosed.hasDerivAt_mpullback_comp_zero
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    (hA : A.IsContMDiff ∞ IB IF IM) (h : IsVerticallyClosed IB proj τ)
    {X : ℝ → Π y : M, TangentSpace IM y}
    (hc : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod IM) IM.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle IM M))) {s t : ℝ}
    (hXh : ∀ y, X t y ∈ horizontalDistribution IB proj τ y) {ι : N → M} {x : N}
    (hι : MDifferentiableAt IN IM ι x)
    (hιt : ∀ y, proj (timeDependentFlowOf X s t (ι y)) = proj (timeDependentFlowOf X s t (ι x))) :
    HasDerivAt (F := EN [⋀^Fin 2]→L[ℝ] ℝ)
      (fun u ↦ mpullback IN IM (timeDependentFlowOf X s u ∘ ι) τ.val x) 0 t := by
  have hφ (r u : ℝ) : MDifferentiable IM IM (timeDependentFlowOf X r u) :=
    ((contMDiff_timeDependentFlowOf hc le_rfl hX).comp
      ((contMDiff_const (c := (r, u))).prodMk contMDiff_id)).mdifferentiable one_ne_zero
  set g := timeDependentFlowOf X s t ∘ ι
  have hg : MDifferentiableAt IN IM g x := (hφ s t _).comp x hι
  -- By the composition law, the flow from `s` to `u` is the flow from `t` to `u` after `g`.
  refine (hasDerivAt_mpullback_of_eq_comp (χ := timeDependentFlowOf X t) (g := g)
    (Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun y ↦
      (timeDependentFlowOf_trans hc hX s t u (ι y)).symm) hg
    (Filter.Eventually.of_forall fun u ↦ hφ t u _)
    (hasDerivAt_mpullback_timeDependentFlowOf_self hX t (g x)
      ((τ.isSmoothForm.contMDiff.mdifferentiable (by simp)) _))).congr_deriv ?_
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [mpullback_apply]
  -- The derivative of `g` takes vertical values, as `proj` is constant along it.
  have hvert (i : Fin 2) : mfderiv IN IM g x (w i) ∈ (mfderiv IM IB proj (g x)).ker :=
    mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const (.of_forall hιt) _
  have hw : (fun i ↦ mfderiv IN IM g x (w i)) =
      ![mfderiv IN IM g x (w 0), mfderiv IN IM g x (w 1)] :=
    (FinVec.etaExpand_eq _).symm
  rw [hw]
  have hXt : ContMDiff IM IM.tangent 1 fun y ↦ (⟨y, X t y⟩ : TangentBundle IM M) :=
    hX.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  -- The right side is the zero form evaluated at `w`; `rfl` closes it, as the zero form is read
  -- on the tangent spaces of `N`, through which `zero_apply` finds no instance.
  exact (h.mlieDerivForm_apply_eq_zero hA hXt hXh (hvert 0) (hvert 1)).trans rfl

/-- The local step of `IsVerticallyClosed.mpullback_parallelTransportIn`: let `A` be a smooth atlas
of a proper map `proj`, `τ` a vertically closed two-form on `M` whose horizontal spaces form an
Ehresmann connection `hD`, and `γ` a smooth curve that maps the interval `Set.Icc a b` into the
base set of one trivialization of the tangent bundle of `B`. For times `s` and `t` in that
interval, transport along `γ` from `s` to `t`, read in charts of `A` at `γ s` and `γ t`, pulls the
pull-back of `τ` to the fibre over `γ t` back to the pull-back of `τ` to the fibre over `γ s`. -/
private theorem IsVerticallyClosed.mpullback_parallelTransportIn_of_mapsTo_baseSet
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (h : IsVerticallyClosed IB proj τ)
    (hD : IsEhresmannConnection IM IB ∞ proj (horizontalDistribution IB proj τ))
    (hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj) {γ : ℝ → B}
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ((⊤ : ℕ∞) + 1) γ) {a b : ℝ}
    (e : Trivialization EB (π EB (TangentSpace IB))) [MemTrivializationAtlas e]
    (hγe : Set.MapsTo γ (Set.Icc a b) e.baseSet) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) {b₁ b₂ : B} (hs₁ : γ s ∈ (A.trivAt b₁).baseSet)
    (ht₂ : γ t ∈ (A.trivAt b₂).baseSet) :
    mpullback IF IF (hD.parallelTransportIn (A.trivAt b₁) (A.trivAt b₂) γ s t)
        (mpullback IF IM ((A.trivAt b₂).fiberInclusionMap ht₂) τ.val) =
      mpullback IF IM ((A.trivAt b₁).fiberInclusionMap hs₁) τ.val := by
  obtain ⟨X, hc, hX, hXh, -, htrans⟩ :=
    hD.exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet le_top hf hfp hγ' e hγe
  have htr := htrans s hs
  set φ := timeDependentFlowOf X s
  set ι := (A.trivAt b₁).fiberInclusionMap hs₁
  have hι : MDifferentiable IF IM ι :=
    ((A.trivAt b₁).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm b₁)
      hs₁).mdifferentiable (by simp)
  -- The pull-backs of `τ` along `φ u ∘ ι` are constant in `u` on the interval, as `φ u ∘ ι` maps
  -- into the fibre over `γ u`.
  have hconst (v : F) :
      mpullback IF IM (φ t ∘ ι) τ.val v = mpullback IF IM (φ s ∘ ι) τ.val v := by
    have hderiv (u : ℝ) (hu : u ∈ Set.Icc a b) :
        HasDerivAt (F := EF [⋀^Fin 2]→L[ℝ] ℝ) (fun r ↦ mpullback IF IM (φ r ∘ ι) τ.val v) 0 u := by
      have hproj (y : F) : proj (φ u (ι y)) = γ u := by
        rw [htr u hu ((A.trivAt b₁).proj_fiberInclusionMap hs₁ y)]
        exact hD.apply_parallelTransport le_top hf hfp hγ'
          ((A.trivAt b₁).proj_fiberInclusionMap hs₁ y) u
      exact h.hasDerivAt_mpullback_comp_zero hA hc (hX.of_le (by simp)) (hXh u) (hι v)
        fun y ↦ by rw [hproj, hproj]
    have hk := constant_of_has_deriv_right_zero (E := EF [⋀^Fin 2]→L[ℝ] ℝ)
      (f := (fun r ↦ mpullback IF IM (φ r ∘ ι) τ.val v : ℝ → EF [⋀^Fin 2]→L[ℝ] ℝ))
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hderiv r (Set.Ico_subset_Icc_self hr)).hasDerivWithinAt)
    rw [hk t ht, hk s hs]
  -- At time `t`, `φ t ∘ ι` is transport followed by the inclusion of the fibre over `γ t`.
  funext v
  rw [← IsEhresmannConnection.mpullback_comp_fiberInclusionMap_of_eqOn_parallelTransport hfp hA
    hγ' hs₁ ht₂ (htr t ht), hconst v, show φ s ∘ ι = ι from
    funext fun y ↦ timeDependentFlowOf_self X s _]

/-- **Transport preserves the fibre forms of a vertically closed form.** Let `A` be a smooth atlas
of a proper map `proj`, and `τ` a vertically closed two-form on `M` whose horizontal spaces form a
smooth Ehresmann connection `hD`, as they do when `τ` is vertically nondegenerate
(`IsVerticallyNondegenerate.isEhresmannConnection`). For a smooth curve `γ` in `B`, all times `s`
and `t`, and charts `A.trivAt b₁` and `A.trivAt b₂` whose base sets contain `γ s` and `γ t`,
transport along `γ` from `s` to `t`, read in these charts, pulls the pull-back of `τ` to the fibre
over `γ t` back to the pull-back of `τ` to the fibre over `γ s`. -/
theorem IsVerticallyClosed.mpullback_parallelTransportIn
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (h : IsVerticallyClosed IB proj τ)
    (hD : IsEhresmannConnection IM IB ∞ proj (horizontalDistribution IB proj τ)) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {s t : ℝ} {b₁ b₂ : B}
    (hs₁ : γ s ∈ (A.trivAt b₁).baseSet) (ht₂ : γ t ∈ (A.trivAt b₂).baseSet) :
    mpullback IF IF (hD.parallelTransportIn (A.trivAt b₁) (A.trivAt b₂) γ s t)
        (mpullback IF IM ((A.trivAt b₂).fiberInclusionMap ht₂) τ.val) =
      mpullback IF IM ((A.trivAt b₁).fiberInclusionMap hs₁) τ.val := by
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj :=
    hA.contMDiff_proj.of_le ENat.coe_top_add_one.le
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ((⊤ : ℕ∞) + 1) γ := hγ.of_le ENat.coe_top_add_one.le
  -- Times between which transport, read in any two charts, carries one fibre form to the other.
  let R : ℝ → ℝ → Prop := fun u v ↦ ∀ (c₁ c₂ : B) (hu : γ u ∈ (A.trivAt c₁).baseSet)
    (hv : γ v ∈ (A.trivAt c₂).baseSet),
    mpullback IF IF (hD.parallelTransportIn (A.trivAt c₁) (A.trivAt c₂) γ u v)
        (mpullback IF IM ((A.trivAt c₂).fiberInclusionMap hv) τ.val) =
      mpullback IF IM ((A.trivAt c₁).fiberInclusionMap hu) τ.val
  -- The relation is transitive: transport from `u` to `w` passes through the chart at `γ v`.
  have htrans : IsTrans ℝ R := ⟨fun u v w h₁ h₂ c₁ c₃ hu hw ↦ by
    have hv := A.mem_baseSet_trivAt (γ v)
    have hcomp : hD.parallelTransportIn (A.trivAt c₁) (A.trivAt c₃) γ u w =
        hD.parallelTransportIn (A.trivAt (γ v)) (A.trivAt c₃) γ v w ∘
          hD.parallelTransportIn (A.trivAt c₁) (A.trivAt (γ v)) γ u v := funext fun x ↦
      (hD.parallelTransportIn_parallelTransportIn le_top hf hfp hγ' _ hu hv w x).symm
    rw [hcomp, mpullback_comp (hD.mdifferentiable_parallelTransportIn le_top hfp hA hγ' hu hv)
      (hD.mdifferentiable_parallelTransportIn le_top hfp hA hγ' hv hw), h₂ _ _ hv hw, h₁ _ _ hu hv]⟩
  -- It holds between two times of an interval that `γ` maps into the base set of one
  -- trivialization.
  exact hγ.continuous.induction₂_of_mapsTo_nhds
    (fun b ↦ (trivializationAt EB (TangentSpace IB) b).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b)) R
    (fun _ _ _ hmaps _ hu _ hv _ _ ↦
      h.mpullback_parallelTransportIn_of_mapsTo_baseSet hfp hA hD hf hγ' _ hmaps hu hv)
    s t b₁ b₂ hs₁ ht₂

/-- **The connection of a vertically closed form is symplectic.** Let `A` be a smooth atlas of a
proper map `proj`, and `τ` a vertically closed two-form on `M` that restricts to `σ` on the
fibres of `A` and whose horizontal spaces form a smooth Ehresmann connection `hD`. Then `hD` is
symplectic for `A` and `σ`. -/
theorem IsVerticallyClosed.isSymplectic {σ : SmoothTwoForm IF F} (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (h : IsVerticallyClosed IB proj τ)
    (hD : IsEhresmannConnection IM IB ∞ proj (horizontalDistribution IB proj τ))
    (hτ : A.RestrictsTo σ τ) : hD.IsSymplectic A σ :=
  (IsEhresmannConnection.isSymplectic_def hD A σ).2 fun _ hγ _ _ _ _ hs ht ↦ by
    -- Transport carries the fibre forms of `τ`, which are `σ`, to one another.
    have hT := h.mpullback_parallelTransportIn hfp hA hD hγ hs ht
    rwa [MapFiber.Atlas.restrictsTo_iff.1 hτ, MapFiber.Atlas.restrictsTo_iff.1 hτ] at hT

/-- **Wedges with fibrewise closed one-forms keep a connection symplectic.** Let `A` be a smooth
atlas of a proper map `proj`, and `τ` a vertically closed two-form on `M` that restricts to `ρ`
on the fibres of `A`. Let `α k` be one-forms on `M` that pull back to closed forms along the fibre
inclusion of `A.trivAt (proj x)` through each point `x`, and `b k` one-forms on `B`. If the
horizontal spaces of `τ + ∑ k, proj^* (b k) ∧ α k` form a smooth Ehresmann connection `hD'`, then
`hD'` is symplectic for `A` and `ρ`. -/
theorem _root_.TauCeti.IsEhresmannConnection.isSymplectic_add_sum_wedge {ρ : SmoothTwoForm IF F}
    {ι : Type*} [Fintype ι] {b : ι → SmoothForm IB B ℝ 1} {α : ι → SmoothForm IM M ℝ 1}
    (hA : A.IsContMDiff ∞ IB IF IM)
    (hD' : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj
      (τ + ∑ k, SmoothForm.wedge (SmoothForm.mpullback proj hA.contMDiff_proj (b k)) (α k))))
    (hfp : IsProperMap proj) (hr : A.RestrictsTo ρ τ)
    (hvc : SmoothTwoForm.IsVerticallyClosed IB proj τ)
    (hα : ∀ k (x : M), (SmoothForm.mpullback _
      ((A.trivAt (proj x)).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm _)
        (A.mem_baseSet_trivAt (proj x))) (α k)) ∈ closedForms IF F 1) :
    hD'.IsSymplectic A ρ := by
  have hvc' := hvc.add_sum_wedge_mpullback hA.contMDiff_proj Finset.univ b fun k _ x _ hη₁ _ hη₂ ↦
    A.mextDeriv_apply_eq_zero_of_isClosed hA
      ((SmoothForm.isClosed_iff_mem_closedForms _).2 (hα k x))
      (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)
  exact hvc'.isSymplectic hfp hA hD'
    (hr.add_sum_wedge_mpullback one_ne_zero hA.contMDiff_proj Finset.univ _ α)

/-- **A symplectic connection makes `dτ` vanish on two vertical vectors and a horizontal one.**
Let `A` be a smooth atlas of a proper map `proj`, and `τ` a two-form on `M` that restricts to `σ`
on the fibres of `A` and whose horizontal spaces form a smooth Ehresmann connection `hD`. If `hD`
is symplectic for `A` and `σ`, then `dτ(η₁, η₂, v) = 0` at every point `x`, for all vertical `η₁`
and `η₂` and every horizontal `v` at `x`. -/
theorem _root_.TauCeti.IsEhresmannConnection.IsSymplectic.mextDeriv_apply_eq_zero
    {σ : SmoothTwoForm IF F} (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hτ : A.RestrictsTo σ τ)
    {hD : IsEhresmannConnection IM IB ∞ proj (horizontalDistribution IB proj τ)}
    (hS : hD.IsSymplectic A σ) {x : M} {η₁ η₂ v : TangentSpace IM x}
    (hη₁ : η₁ ∈ (mfderiv IM IB proj x).ker) (hη₂ : η₂ ∈ (mfderiv IM IB proj x).ker)
    (hv : v ∈ horizontalDistribution IB proj τ x) :
    mextDeriv τ.val x ![η₁, η₂, v] = 0 := by
  have hn' : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hA.contMDiff_proj.of_le hn'
  -- A horizontal field through `v` whose flow is transport along a curve `γ` through `proj x`.
  obtain ⟨γ, hγ, hγ0, -, a, b, hab, X, -, hX, hXh, htr, hX0⟩ :=
    hD.exists_timeDependentField_eqOn_parallelTransport_apply_eq le_top hf hfp hv
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod IM) IM.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle IM M)) := hX.of_le (by simp)
  have hX0' : ContMDiff IM IM.tangent 1 fun y ↦ (⟨y, X 0 y⟩ : TangentBundle IM M) :=
    hX1.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  -- On the fibre over `γ 0`, the Lie derivative of `τ` along `X 0` pulls back to zero, since the
  -- pull-backs of `τ` along the flow of `X` from `0`, composed with the fibre inclusion, are `σ`
  -- near `0`.
  have hlie : ∀ (c : B) (hc : c ∈ (A.trivAt (proj x)).baseSet), γ 0 = c →
      mpullback IF IM ((A.trivAt (proj x)).fiberInclusionMap hc) (mlieDerivForm (X 0) τ.val) =
        mpullback IF IM ((A.trivAt (proj x)).fiberInclusionMap hc) 0 := by
    rintro c hc rfl
    have hι : MDifferentiable IF IM ((A.trivAt (proj x)).fiberInclusionMap hc) :=
      ((A.trivAt (proj x)).contMDiff_fiberInclusionMap (hA.contMDiffOn_trivAt_symm _)
        hc).mdifferentiable (by simp)
    rw [mpullback_zero]
    funext w
    refine mpullback_mlieDerivForm_apply_eq_zero_of_eventuallyEq_const hX1 (hι w) 0
      ((τ.isSmoothForm.contMDiff.mdifferentiable (by simp)) _) (c := σ.val w) ?_
    filter_upwards [hab] with u hu
    have hu' := A.mem_baseSet_trivAt (γ u)
    rw [IsEhresmannConnection.mpullback_comp_fiberInclusionMap_of_eqOn_parallelTransport hfp hA
      (hγ.of_le hn') hc hu' (htr 0 (mem_of_mem_nhds hab) u hu),
      MapFiber.Atlas.restrictsTo_iff.1 hτ _ _ hu',
      hS γ hγ 0 u _ _ hc hu']
  have hx := A.mem_baseSet_trivAt (proj x)
  have hL := (A.trivAt (proj x)).apply_eq_of_mpullback_fiberInclusionMap_eq
    (hA.mdifferentiable_trivAt (by simp) _) hx (hlie _ hx hγ0)
    (u := ![η₁, η₂]) (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)
  rw [mlieDerivForm_apply_eq_mextDeriv_apply hA hX0' (hXh 0) hη₁ hη₂, hX0] at hL
  -- `(η₁, η₂, v)` is a rotation of `(v, η₁, η₂)`, on which `dτ` vanishes.
  exact ((mextDeriv τ.val x).map_vecCons_rotate v η₁ η₂).symm.trans hL

/-- **Symplectic connections and vertically closed forms.** Let `A` be a smooth atlas of `proj`
with compact model fibre `F`, `σ` a symplectic form on `F`, and `τ` a two-form on `M` that
restricts to `σ` on the fibres of `A`, so that `τ` is vertically nondegenerate and its horizontal
spaces form a smooth Ehresmann connection. That connection is symplectic for `A` and `σ` exactly
when `τ` is vertically closed for `proj`.

Milestone: *Symplectic connections correspond to vertically closed 2-forms*. -/
theorem _root_.TauCeti.IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed [CompactSpace F]
    {σ : SmoothTwoForm IF F} (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsSymplectic)
    (hτ : A.RestrictsTo σ τ) :
    ((hτ.isVerticallyNondegenerate hA hσ.isNondegenerate).isEhresmannConnection
        (hA.isSubmersion ENat.LEInfty.out)).IsSymplectic A σ ↔
      IsVerticallyClosed IB proj τ := by
  have hfp : IsProperMap proj := A.isProperMap_proj
  set hnd := hτ.isVerticallyNondegenerate hA hσ.isNondegenerate
  refine ⟨fun hS ↦ ?_, fun h ↦ h.isSymplectic hfp hA _ hτ⟩
  -- `dτ` vanishes on two vertical vectors and a horizontal one, which suffices.
  exact (isVerticallyClosed_iff_forall_mem_horizontalDistribution hA hτ hσ.isClosed hnd).2
    fun x η₁ hη₁ η₂ hη₂ v hv ↦ hS.mextDeriv_apply_eq_zero hfp hA hτ hη₁ hη₂ hv

/-- **Symplectic connections come from connection two-forms.** Let `A` be a smooth atlas of
`proj` with compact model fibre `F`, whose coordinate changes preserve a symplectic form `σ` on
`F`. Every smooth Ehresmann connection `D` on `proj` that is symplectic for `A` and `σ` is the
connection of a two-form `τ` on `M` that restricts to `σ` on the fibres of `A` and is vertically
closed for `proj`: the horizontal spaces of `τ` are those of `D`. -/
theorem _root_.TauCeti.IsEhresmannConnection.IsSymplectic.exists_restrictsTo_isVerticallyClosed
    [CompactSpace F] {σ : SmoothTwoForm IF F} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
    {hD : IsEhresmannConnection IM IB ∞ proj D} (hA : A.IsContMDiff ∞ IB IF IM)
    (hH : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ)) (hσ : σ.IsSymplectic)
    (hS : hD.IsSymplectic A σ) :
    ∃ τ : SmoothTwoForm IM M, A.RestrictsTo σ τ ∧ IsVerticallyClosed IB proj τ ∧
      horizontalDistribution IB proj τ = D := by
  obtain ⟨τ, hτ, rfl⟩ :=
    exists_restrictsTo_horizontalDistribution_eq hA hH hσ.isNondegenerate hD
  exact ⟨τ, hτ, (IsEhresmannConnection.isSymplectic_iff_isVerticallyClosed hA hσ hτ).1 hS, rfl⟩

end Transport

end SmoothTwoForm

end TauCeti

end
