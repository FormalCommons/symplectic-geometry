/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Covector
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# Global sections with prescribed values and derivative

Tau Ceti's `FiberBundle.contMDiffExtend` gives a global smooth section of a vector bundle through
any vector. This file adds sections whose derivative at the base point is also partly prescribed.

The differential at `b` of a section `s` of a fibre bundle, read in the preferred chart at `s b`,
sends a tangent vector `u` to `(u, D u)`, where `D` is the derivative at `b` of `s` read in the
trivialization at `b` (Tau Ceti's `TauCeti.Manifold.mfderiv_totalSpaceMk`). In a smooth real
vector bundle with fibre `F` over a Hausdorff manifold with finite-dimensional model `E`, for
every vector `p` over `q`, every covector `ξ : E →L[ℝ] ℝ` and every `b : F` there is a global
smooth section `s` through `p` with `D u = ξ u • b` (`ContMDiffSection.exists_mfderiv_eq`). Near
`q` it reads, in the trivialization at `q`, as `y ↦ e p + (f y - f q) • b`, where `f` is a smooth
function with differential `ξ` at `q` (`SmoothBumpFunction.bumpCovector`); Tau Ceti's
`Bundle.Trivialization.exists_contMDiffSection_snd_eventuallyEq` gives a global section with
this coordinate.

The values of a `C^n` section, `n ≤ ∞`, at the points of a finite set can also be prescribed
independently (`ContMDiffSection.exists_forall_apply_eq_of_finite`): add up, over the points,
sections through the prescribed vectors from Tau Ceti's
`ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset`, each supported away from the other
points.

## Main results

* `ContMDiffSection.exists_mfderiv_eq`: smooth sections of a vector bundle with a prescribed value
  and a prescribed derivative of the form `u ↦ ξ u • b` at a point.
* `ContMDiffSection.exists_forall_apply_eq_of_finite`: `C^n` sections with prescribed values at
  the points of a finite set.
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold Topology ContDiff

namespace ContMDiffSection

section Derivative

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- **Sections with a prescribed value and derivative.** In a smooth real vector bundle `V` with
fibre `F` over a Hausdorff manifold with finite-dimensional model `E`, let `p` be a vector over
`q`, `ξ : E →L[ℝ] ℝ` a covector of the model and `b : F`. There is a smooth section `s` with
`s q = p` whose differential at `q`, read in the preferred chart at `p`, sends `u` to
`(u, ξ u • b)`. The finite dimension and the Hausdorff property give the bump functions. -/
theorem exists_mfderiv_eq (q : M) (p : V q) (ξ : E →L[ℝ] ℝ) (b : F) :
    ∃ s : ContMDiffSection I F ∞ V, s q = p ∧ ∀ u : TangentSpace I q,
      mfderiv I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) q u = (u, ξ u • b) := by
  set e := trivializationAt F V q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
  -- A function with differential `ξ` at `q`, and a global section that reads, in the
  -- trivialization `e` near `q`, as `y ↦ e p + (f y - f q) • b`.
  set f : M → ℝ := ⇑((Classical.arbitrary (SmoothBumpFunction I q)).bumpCovector (n := ⊤) ξ)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := ContMDiffMap.contMDiff _
  set g : M → F := fun y ↦ (e ⟨q, p⟩).2 + (f y - f q) • b
  have hg : ContMDiff I 𝓘(ℝ, F) ∞ g :=
    contMDiff_const.add ((hf.sub contMDiff_const).smul contMDiff_const)
  obtain ⟨s, -, -, hev⟩ := e.exists_contMDiffSection_snd_eventuallyEq isCompact_singleton
    e.open_baseSet (Set.singleton_subset_iff.2 hq) le_rfl hg.contMDiffOn
  rw [nhdsSet_singleton] at hev
  have hsq : s q = p := (e.continuousLinearEquivAt ℝ q hq).injective <| by
    simpa [g] using hev.eq_of_nhds
  refine ⟨s, hsq, fun u ↦ ?_⟩
  rw [TauCeti.Manifold.mfderiv_totalSpaceMk ((s.contMDiff q).mdifferentiableAt (by simp))]
  have hfd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ f y - f q) q :=
    ((hf.sub contMDiff_const) q).mdifferentiableAt (by simp)
  have hd : mvfderiv I g q u = ξ u • b := by
    rw [TauCeti.mvfderiv_const_add, mvfderiv_fun_smul hfd mdifferentiableAt_const, mvfderiv_const,
      TauCeti.mvfderiv_sub_const, SmoothBumpFunction.mvfderiv_bumpCovector, smul_zero, zero_add]
    -- `ξ` is a covector on the model space, read on the tangent space `TangentSpace I q = E`.
    exact ContinuousLinearMap.smulRight_apply (M₁ := E) (c := ξ) (f := b) (x := u)
  rw [← hev.mvfderiv_eq] at hd
  exact Prod.ext rfl hd

end Derivative

section FiniteSet

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold I n M] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle n F V I]

/-- **Sections with prescribed values at finitely many points.** In a `C^n` real vector bundle
`V`, `n ≤ ∞`, over a Hausdorff `C^n` manifold with finite-dimensional model, the values of a
`C^n` section at the points of a finite set `S` can be prescribed independently: for every
choice of vectors `v x ∈ V x` there is a `C^n` section `s` with `s x = v x` for each `x ∈ S`. -/
theorem exists_forall_apply_eq_of_finite {S : Set M} (hS : S.Finite) (v : ∀ x, V x) :
    ∃ s : Cₛ^n⟮I; F, V⟯, ∀ x ∈ S, s x = v x := by
  classical
  -- Through each `v x`, a section supported away from the other points of `S`.
  have hU (x : S) : (S \ {(x : M)})ᶜ ∈ 𝓝 (x : M) :=
    (hS.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  choose t htv _ htU using fun x : S ↦
    exists_apply_eq_isCompact_tsupport_subset (I := I) (F := F) (n := n) (x : M) (v x) (hU x)
  have := hS.fintype
  refine ⟨∑ x : S, t x, fun x hx ↦ ?_⟩
  rw [coe_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem ⟨x, hx⟩ (Finset.mem_univ _)]
  · exact htv _
  · intro y _ hyx
    refine (t y).eq_zero_of_notMem_tsupport fun hx' ↦ htU y hx' ⟨hx, ?_⟩
    exact fun h ↦ hyx (Subtype.ext h.symm)

end FiniteSet

end ContMDiffSection

end
