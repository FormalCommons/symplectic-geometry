/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import Mathlib.Topology.PartitionOfUnity

/-!
# Localizing continuous compactly supported forms

Facts about the support of Tau Ceti's rough forms that Tau Ceti does not state.

On a Hausdorff manifold, a continuous compactly supported form of any degree, with values in any
normed space, is a finite sum of continuous compactly supported forms, each supported in a given
neighbourhood of a point (`TauCeti.IsSmoothForm.exists_eq_sum_tsupport_subset`). The pieces are
`ρ i • φ` for a continuous partition of unity `ρ` subordinate to a finite subcover of the support.
The proof is that of Tau Ceti's `TauCeti.IntegrableTopForm.exists_eq_sum_tsupport_subset`, for
continuous forms of any degree in place of integrable top forms.

Along an inducing map `f`, for instance the inclusion of a subset, the pull-back of a form with
compact support in the range of `f` has compact support
(`TauCeti.RoughForm.isCompact_tsupport_mpullback_of_isInducing`), as for a proper map in Tau Ceti's
`TauCeti.RoughForm.isCompact_tsupport_mpullback`. Along a continuous map `f`, the wedge
`η ∧ f^* β` vanishes off `f ⁻¹' tsupport β`
(`TauCeti.RoughForm.tsupport_wedge_mpullback_subset_preimage`), and `f^* α ∧ η` vanishes off
`f ⁻¹' tsupport α` (`TauCeti.RoughForm.tsupport_mpullback_wedge_subset_preimage`).

## Main results

* `TauCeti.RoughForm.isCompact_tsupport_mpullback_of_isInducing`: the pull-back along an inducing
  map of a form with compact support in its range has compact support.
* `TauCeti.RoughForm.tsupport_wedge_mpullback_subset_preimage`: the support of `η ∧ f^* β` lies
  in the preimage under `f` of the support of `β`.
* `TauCeti.RoughForm.tsupport_mpullback_wedge_subset_preimage`: the support of `f^* α ∧ η` lies
  in the preimage under `f` of the support of `α`.
* `TauCeti.RoughForm.tsupport_ofFunction`: the `0`-form of a function has the support of the
  function.
* `TauCeti.IsSmoothForm.exists_eq_sum_tsupport_subset`: a continuous compactly supported form on a
  Hausdorff manifold is a finite sum of continuous compactly supported forms, each supported in a
  given neighbourhood of a point.
* `TauCeti.SmoothForm.sum_funSMulₗ_eq_self`: if smooth functions `χ i` sum to `1` on the support
  of a smooth form `φ`, then the forms `χ i • φ` sum to `φ`.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

section Inducing

variable {E H X E' H' Y F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {k : ℕ}

/-- The pull-back of a form `φ` on `Y` along an inducing map `f : X → Y`, for instance the
inclusion of a subset, has compact support when `φ` has compact support contained in the range
of `f`. -/
theorem RoughForm.isCompact_tsupport_mpullback_of_isInducing [ContinuousAdd F]
    [ContinuousConstSMul ℝ F] {f : X → Y} (hf : IsInducing f)
    {φ : RoughForm I' Y F k} (hφ : IsCompact (_root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ))
    (hφf : _root_.tsupport (α := E' [⋀^Fin k]→L[ℝ] F) φ ⊆ range f) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) (mpullback I I' f φ)) :=
  (hf.isCompact_preimage' hφ hφf).of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin k]→L[ℝ] F) _)
    (tsupport_mpullback_subset_preimage hf.continuous φ)

/-- For a continuous map `f : X → Y`, a `p`-form `η` on `X` and a `q`-form `β` on `Y`, the
support of `η ∧ f^* β` lies in the preimage under `f` of the support of `β`. -/
theorem RoughForm.tsupport_wedge_mpullback_subset_preimage {f : X → Y} (hf : Continuous f)
    {p q : ℕ} (η : RoughForm I X ℝ p) (β : RoughForm I' Y ℝ q) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (RoughForm.wedge η (mpullback I I' f β)) ⊆
      f ⁻¹' _root_.tsupport (α := E' [⋀^Fin q]→L[ℝ] ℝ) β := by
  rw [RoughForm.wedge_def]
  exact (RoughForm.tsupport_wedgeWith_subset_right _ _ _).trans
    (RoughForm.tsupport_mpullback_subset_preimage hf β)

/-- For a continuous map `f : X → Y`, a `p`-form `α` on `Y` and a `q`-form `η` on `X`, the
support of `f^* α ∧ η` lies in the preimage under `f` of the support of `α`. -/
theorem RoughForm.tsupport_mpullback_wedge_subset_preimage {f : X → Y} (hf : Continuous f)
    {p q : ℕ} (α : RoughForm I' Y ℝ p) (η : RoughForm I X ℝ q) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (RoughForm.wedge (mpullback I I' f α) η) ⊆
      f ⁻¹' _root_.tsupport (α := E' [⋀^Fin p]→L[ℝ] ℝ) α := by
  rw [RoughForm.wedge_def]
  exact (RoughForm.tsupport_wedgeWith_subset_left _ _ _).trans
    (RoughForm.tsupport_mpullback_subset_preimage hf α)

end Inducing

section OfFunction

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

variable (I) in
/-- The `0`-form of a function `f` has the same topological support as `f`. -/
theorem RoughForm.tsupport_ofFunction (f : M → F) :
    _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] F) (RoughForm.ofFunction I f) = tsupport f := by
  -- The support is taken in `E [⋀^Fin 0]→L[ℝ] F`, whose zero is that of the fibres
  -- `TangentSpace I x [⋀^Fin 0]→L[ℝ] F` only after unfolding `TangentSpace`, so `simp` cannot
  -- evaluate it and the zero applications close by `rfl`.
  refine congrArg closure (Set.ext fun x ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · rw [← RoughForm.ofFunction_apply (I := I) f x 0, h]; rfl
  · ext v; rw [RoughForm.ofFunction_apply, h]; rfl

end OfFunction

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  [FiniteDimensional ℝ E] [T2Space B]

/-- **A partition of unity localizes a compactly supported continuous form.** If every point `x`
of a Hausdorff manifold has a neighbourhood `V x`, then a continuous compactly supported form `φ`
is a finite sum of continuous compactly supported forms, indexed by the points `x` of a finite
set, each supported in `V x`. -/
theorem IsSmoothForm.exists_eq_sum_tsupport_subset {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : ℕ} {n : WithTop ℕ∞} {φ : RoughForm I B G k} (hφ : IsSmoothForm I n φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) φ)) (V : B → Set B)
    (hV : ∀ x, V x ∈ 𝓝 x) :
    ∃ (t : Finset B) (φ' : t → RoughForm I B G k), (∀ i, IsSmoothForm I 0 (φ' i)) ∧
      (∀ i, IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) (φ' i))) ∧
      (∀ i, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) (φ' i) ⊆ V i) ∧ φ = ∑ i, φ' i := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace H B
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x ↦ interior (V x)) (fun _ ↦ isOpen_interior)
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV x)⟩
  obtain ⟨ρ, hρ, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hc (fun x : t ↦ interior (V x)) (fun _ ↦ isOpen_interior) (locallyFinite_of_finite _)
    fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  refine ⟨t, fun i x ↦ ρ i x • φ x, fun i ↦ hφ.fun_smul_of_continuous (ρ i).continuous,
    fun i ↦ hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _),
    fun i ↦ (tsupport_smul_subset_left _ _).trans ((hρ i).trans interior_subset), ?_⟩
  exact (φ.eq_sum_fun_smul (fun i : t ↦ ρ i) fun x hx ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one hx).trans (Finset.sum_fn _ _).symm

section FunSMul

open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If smooth functions `χ i` sum to `1` on the support of a smooth form `φ`, then the products
`χ i • φ` sum to `φ`. -/
theorem SmoothForm.sum_funSMulₗ_eq_self {ι : Type*} [Fintype ι] {k : ℕ}
    (φ : SmoothForm I M F k) (χ : ι → C^∞⟮I, M; ℝ⟯)
    (hχ : ∀ x ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] F) φ.val, ∑ i, χ i x = 1) :
    ∑ i, SmoothForm.funSMulₗ (χ i) φ = φ := by
  refine Subtype.ext ?_
  rw [RoughForm.eq_sum_fun_smul φ.val (fun i ↦ χ i) hχ]
  funext y
  simp only [Submodule.coe_sum, Finset.sum_apply, SmoothForm.coe_funSMulₗ]

end FunSMul

end TauCeti

end
