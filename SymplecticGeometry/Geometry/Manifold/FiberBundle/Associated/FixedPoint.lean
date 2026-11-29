/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.FiberBundle.Associated.Section
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Basic

/-!
# The section of an associated bundle through a fixed point

Let `P` be a principal `G`-bundle over `B` and let `G` act on `F`. A point `v` of `F` fixed by
every element of `G` gives the section `b ↦ [p, v]` of the associated bundle `P ×_G F`, for any
point `p` of the fibre of `P` over `b`: the class does not depend on `p`, since
`[p • g, v] = [p, g • v] = [p, v]`. In every trivialization of the associated bundle at a point of
the base it reads as the constant `v`, so it is continuous, and it is smooth for the charts of the
charted total space `TauCeti.ManifoldTotalSpace`, with no smoothness hypothesis on the action.

When `P` and the action are `C^n`, `n ≠ 0`, the fibre through `[p, v]` is the image of
`w ↦ [p, w]`, and the derivative of this map at `v` identifies the tangent space of `F` at `v`
with the vertical space of the associated bundle at the value of the section, the kernel of the
derivative of the projection there. In the chart at `b` of
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` the map reads as the fibre inclusion of that chart
after the action of the coordinate of `p`, so the isomorphism is the library's
`Bundle.Trivialization.mfderivFiberInclusionMapEquiv` after the derivative of a diffeomorphism of
`F`. Since `[op g • p, w] = [p, g • w]`, replacing `p` by `op g • p` precomposes it with the
derivative of `w ↦ g • w` at `v`.

## Main definitions

* `TauCeti.AssociatedBundle.fixedPointSection G P hv`: the section `b ↦ [p, v]` through a fixed
  point `v`, Tau Ceti's `TauCeti.AssociatedBundle.sectionEquiv` applied to the constant
  function `v` on frames.
* `TauCeti.AssociatedBundle.mfderivMkEquiv IB IG hn hv p`: the derivative at `v` of
  `w ↦ [p, w]`, as a continuous linear isomorphism from the tangent space of `F` at `v` onto the
  vertical space at `fixedPointSection G P hv b`.

## Main results

* `TauCeti.AssociatedBundle.fixedPointSection_eq_mk`: its value at `b` is `[p, v]` for every
  point `p` of the fibre of `P` over `b`.
* `TauCeti.AssociatedBundle.trivializationAt_fixedPointSection_snd`: it reads as `v` in the
  trivialization of the associated bundle at any point whose base set contains `b`.
* `TauCeti.AssociatedBundle.continuous_fixedPointSection` and
  `TauCeti.AssociatedBundle.contMDiff_fixedPointSection`: it is continuous, and `C^n` into the
  charted total space.
* `TauCeti.AssociatedBundle.fiberInclusionMap_trivAt_mapFiberAtlas_smul`: in the chart at `b`
  of the atlas of the associated bundle, `w ↦ [p, w]` is the fibre inclusion after the action of
  the coordinate of `p`.
* `TauCeti.AssociatedBundle.coe_mfderivMkEquiv_apply`: `mfderivMkEquiv` is that derivative.
* `TauCeti.AssociatedBundle.mfderivMkEquiv_smul_apply`: the isomorphism at `op g • p` is that at
  `p` after the derivative at `v` of `w ↦ g • w`.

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

/-! ### The vertical space along the section -/

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [MulAction G F] [ContinuousSMul G F] {v : F}

/-- The fibre inclusion over `b` of the chart at `b` of the atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` of the associated bundle sends `g • w` to `[p, w]`,
where `g` is the coordinate of `p` in the trivialization of `P` at `b`. -/
theorem fiberInclusionMap_trivAt_mapFiberAtlas_smul {b : B} (p : P b) (w : F) :
    ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b)
        ((trivializationAt G P b ⟨b, p⟩).2 • w) =
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩ := by
  have hx : ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩ ∈
      ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).source := by
    rw [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_source,
      Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact (trivializationAt F (AssociatedBundle G P F) b).mem_source.2
      (FiberBundle.mem_baseSet_trivializationAt F (AssociatedBundle G P F) b)
  have hex : (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) =
      (b, (trivializationAt G P b ⟨b, p⟩).2 • w) := by
    rw [ManifoldTotalSpace.trivAt_mapFiberAtlas, Trivialization.compHomeomorph_apply,
      Homeomorph.symm_apply_apply]
    exact trivializationAt_mk (FiberBundle.mem_baseSet_trivializationAt G P b) p w
  rw [Trivialization.fiberInclusionMap_apply, ← hex]
  exact ((ManifoldTotalSpace.mapFiberAtlas F _).trivAt b).toOpenPartialHomeomorph.left_inv hx

variable [ContMDiffSMul IG IF n G F] [ContMDiffFiberBundle n G P IB IG]

include IG in
variable (IB IG) in
/-- **The vertical space along the section through a fixed point.** For a `C^n` principal
`G`-bundle `P` and a `C^n` action of `G` on `F`, `n ≠ 0`, and a point `v` of `F` fixed by every
element of `G`, the derivative at `v` of the map `w ↦ [p, w]`, for a point `p` of the fibre of `P`
over `b`, as a continuous linear isomorphism from the tangent space of `F` at `v` onto the vertical
space of the associated bundle at `fixedPointSection G P hv b`, the kernel there of the derivative
of the projection (`TauCeti.AssociatedBundle.coe_mfderivMkEquiv_apply`). It changes with `p` by
the derivative of the action (`TauCeti.AssociatedBundle.mfderivMkEquiv_smul_apply`). -/
def mfderivMkEquiv (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b) :
    TangentSpace IF v ≃L[𝕜] (mfderiv (IB.prod IF) IB
      (fun x : ManifoldTotalSpace F (AssociatedBundle G P F) ↦
        ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm x).proj)
      (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
        ⟨b, fixedPointSection G P hv b⟩)).ker :=
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  ((Diffeomorph.smul IG IF n (trivializationAt G P b ⟨b, p⟩).2).mfderivToContinuousLinearEquiv
    hn v).trans <|
    (Trivialization.mfderivFiberInclusionMapEquiv
      (ManifoldTotalSpace.isContMDiff_mapFiberAtlas.mdifferentiable_trivAt hn b) _ _).trans <|
    .ofEq _ _ <| by
      rw [Diffeomorph.smul_apply, fiberInclusionMap_trivAt_mapFiberAtlas_smul,
        fixedPointSection_eq_mk hv p]

/-- `TauCeti.AssociatedBundle.mfderivMkEquiv` is the derivative at `v` of `w ↦ [p, w]`. -/
@[simp]
theorem coe_mfderivMkEquiv_apply (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b)
    (w : TangentSpace IF v) :
    (↑(mfderivMkEquiv IB IG hn hv p w) : TangentSpace (IB.prod IF)
        (ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)
          ⟨b, fixedPointSection G P hv b⟩)) =
      mfderiv IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) v w := by
  have := contMDiffFiberBundle (n := n) (G := G) (P := P) (F := F) (IB := IB) (IF := IF) IG
  set h := Diffeomorph.smul (M := F) IG IF n (trivializationAt G P b ⟨b, p⟩).2
  have hc : (fun w : F ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) =
      ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).trivAt b).fiberInclusionMap
        ((ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b) ∘
        h :=
    funext fun w ↦ (fiberInclusionMap_trivAt_mapFiberAtlas_smul p w).symm
  have he := (ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := n) (F := F)
    (E := AssociatedBundle G P F) (IB := IB) (IF := IF)).mdifferentiable_trivAt hn b
  -- The last factor of `mfderivMkEquiv`, `ContinuousLinearEquiv.ofEq`, leaves vectors unchanged
  -- by definition, and Mathlib states this only for `LinearEquiv.ofEq`.
  have hb := (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).mem_baseSet_trivAt b
  have h₁ : (mfderivMkEquiv IB IG hn hv p w).val =
      (Trivialization.mfderivFiberInclusionMapEquiv he hb (h v)
        (h.mfderivToContinuousLinearEquiv hn v w)).val :=
    rfl
  rw [h₁, hc, h.mfderiv_comp_diffeomorph hn]
  -- `ContinuousLinearMap.comp_apply` does not match the right side, whose tangent spaces of `F`
  -- at `v` and at `h v` agree only by definition.
  exact (Trivialization.coe_mfderivFiberInclusionMapEquiv_apply he hb (h v) _).trans
    (congrArg _ (h.mfderivToContinuousLinearEquiv_apply hn v w))

/-- **The vertical isomorphism along a fixed-point section changes by the action.** The
isomorphism `TauCeti.AssociatedBundle.mfderivMkEquiv` at `op g • p` is that at `p` after the
derivative at `v` of `w ↦ g • w`. -/
theorem mfderivMkEquiv_smul_apply (hn : n ≠ 0) (hv : ∀ g : G, g • v = v) {b : B} (p : P b)
    (g : G) (w : TangentSpace IF v) :
    mfderivMkEquiv IB IG hn hv (op g • p) w =
      mfderivMkEquiv IB IG hn hv p (mfderiv IF IF (g • · : F → F) v w) := by
  set h := Diffeomorph.smul (M := F) IG IF n g
  have hc : (fun w : F ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G (op g • p) w⟩) =
      (fun w : F ↦ ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) ∘ h :=
    funext fun w ↦ by rw [Function.comp_apply, Diffeomorph.smul_apply, mk_smul]
  -- The derivative of `w ↦ [p, w]` at `g • v`, which is `v`, is that at `v`.
  have key : ∀ x, x = v → ∀ u : TangentSpace IF v,
      mfderiv IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) x u =
      mfderiv IF (IB.prod IF) (fun w : F ↦
        ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, mk G p w⟩) v u := by
    rintro _ rfl _
    rfl
  refine Subtype.ext ((coe_mfderivMkEquiv_apply hn hv _ w).trans
    (Eq.trans ?_ (coe_mfderivMkEquiv_apply hn hv p _).symm))
  rw [hc, h.mfderiv_comp_diffeomorph hn]
  -- `h` is `w ↦ g • w` by definition, and `ContinuousLinearMap.comp_apply` does not match, since
  -- the tangent spaces of `F` at `v` and at `h v` agree only by definition.
  exact key _ (hv g) _

end TauCeti.AssociatedBundle

end
