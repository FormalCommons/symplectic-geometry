/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.FiberBundle.Associated.Section

/-!
# The section of an associated bundle through a fixed point

Let `P` be a principal `G`-bundle over `B` and let `G` act on `F`. A point `v` of `F` fixed by
every element of `G` gives the section `b ↦ [p, v]` of the associated bundle `P ×_G F`, for any
point `p` of the fibre of `P` over `b`: the class does not depend on `p`, since
`[p • g, v] = [p, g • v] = [p, v]`. In every trivialization of the associated bundle at a point of
the base it reads as the constant `v`, so it is continuous, and it is smooth for the charts of the
charted total space `TauCeti.ManifoldTotalSpace`, with no smoothness hypothesis on the action.

## Main definitions

* `TauCeti.AssociatedBundle.fixedPointSection G P hv`: the section `b ↦ [p, v]` through a fixed
  point `v`, Tau Ceti's `TauCeti.AssociatedBundle.sectionEquiv` applied to the constant
  function `v` on frames.

## Main results

* `TauCeti.AssociatedBundle.fixedPointSection_eq_mk`: its value at `b` is `[p, v]` for every
  point `p` of the fibre of `P` over `b`.
* `TauCeti.AssociatedBundle.trivializationAt_fixedPointSection_snd`: it reads as `v` in the
  trivialization of the associated bundle at any point whose base set contains `b`.
* `TauCeti.AssociatedBundle.continuous_fixedPointSection` and
  `TauCeti.AssociatedBundle.contMDiff_fixedPointSection`: it is continuous, and `C^n` into the
  charted total space.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.12 (sections of associated bundles).
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] {v : F}

variable (G P) in
/-- **The section through a fixed point.** For a point `v` of `F` fixed by every element of `G`,
the section `b ↦ [p, v]` of the associated bundle `P ×_G F`, for any point `p` of the fibre of `P`
over `b` (`TauCeti.AssociatedBundle.fixedPointSection_eq_mk`). It is the section whose function on
frames is the constant `v`. -/
def fixedPointSection (hv : ∀ g : G, g • v = v) (b : B) : AssociatedBundle G P F b :=
  sectionEquiv.symm ⟨fun _ ↦ v, fun _ _ g ↦ (inv_smul_eq_iff.2 (hv g).symm).symm⟩ b

/-- The section through a fixed point `v` takes at `b` the value `[p, v]`, for every point `p` of
the fibre of `P` over `b`. -/
theorem fixedPointSection_eq_mk (hv : ∀ g : G, g • v = v) {b : B} (p : P b) :
    fixedPointSection G P hv b = mk G p v :=
  sectionEquiv_symm_apply _ p

/-- The function on frames of the section through a fixed point `v` is the constant `v`. -/
@[simp]
theorem sectionFunction_fixedPointSection (hv : ∀ g : G, g • v = v) :
    sectionFunction (fixedPointSection G P hv) = fun _ ↦ v :=
  sectionFunction_sectionEquiv_symm _

/-- In the trivialization of the associated bundle at `b₀`, the section through a fixed point `v`
reads as `v` at every point of the base set. -/
theorem trivializationAt_fixedPointSection_snd (hv : ∀ g : G, g • v = v) {b₀ b : B}
    (hb : b ∈ (trivializationAt G P b₀).baseSet) :
    (trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, fixedPointSection G P hv b⟩).2 = v := by
  -- A point `p` of the fibre of `P` over `b`, through which the section is the class `[p, v]`.
  obtain ⟨⟨_, p⟩, rfl⟩ := FiberBundle.surjective_proj G P b
  rw [fixedPointSection_eq_mk hv p, trivializationAt_mk_snd hb, hv]

variable [ContinuousInv G]

/-- The section through a fixed point is continuous. -/
theorem continuous_fixedPointSection (hv : ∀ g : G, g • v = v) :
    Continuous fun b ↦ (⟨b, fixedPointSection G P hv b⟩ : TotalSpace F (AssociatedBundle G P F)) :=
  (continuous_sectionFunction_iff _).1 (by
    rw [sectionFunction_fixedPointSection]
    exact continuous_const)

end TauCeti.AssociatedBundle

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}

variable (n IB IF) in
/-- **The section through a fixed point is smooth**, into the charted total space of the
associated bundle: in the chart at each point of the base it reads as `b ↦ (b, v)`. -/
theorem contMDiff_fixedPointSection (hv : ∀ g : G, g • v = v) :
    ContMDiff IB (IB.prod IF) n fun b ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, fixedPointSection G P hv b⟩ := by
  intro b₀
  rw [ManifoldTotalSpace.contMDiffAt_iff]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt G P b₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt G P b₀)] with b hb
  exact trivializationAt_fixedPointSection_snd hv hb

end TauCeti.AssociatedBundle

end
