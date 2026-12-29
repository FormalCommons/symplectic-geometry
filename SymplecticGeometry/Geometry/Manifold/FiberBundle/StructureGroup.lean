/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberDiffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Topology.FiberBundle.Associated.Basic
import SymplecticGeometry.Geometry.Manifold.FiberBundle.ChangeModelFiber
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Structure groups of atlases of a map

Let `A` and `A'` be atlases of a map `proj : M → B` with model fibre a manifold `F`
(`TauCeti.MapFiber.Atlas`), and let `H` be a subgroup of the group of `C^n` diffeomorphisms of
`F`. The two atlases are *compatible through `H`* when every coordinate change from a chart of `A`
to a chart of `A'`, over a point of both base sets, is (the underlying map of) an element of `H`.
An atlas *has structure group `H`* when it is compatible with itself through `H`.
A trivialization `e` of `proj` is compatible with `A` through `H` when its coordinate changes
to the charts of `A` lie in `H`; every chart of an atlas with structure group `H` is.
Over `ℝ` and for smooth maps, `Bundle.Trivialization.IsContMDiffCoordChangeMem` adds to this that
`e` is smooth with a smooth inverse (`Bundle.Trivialization.IsContMDiff`).

Compatibility through `H` is symmetric and transitive, so it is an equivalence relation on the
atlases with structure group `H`. Any two `C^n` atlases are compatible through the whole group.
The atlas of the charted total space of an associated bundle `P ×_G F` has structure group `H` as
soon as `H` contains the action of every element of `G`, since its coordinate changes act on `F`
by elements of `G`.

The coordinate changes of an atlas are *locally constant* when each of them, as a function of
the base point, is constant near every point of the overlap of its two base sets.

A reduction of the structure group of `A` from `H` to a subgroup `K` is an atlas `A'` with
`A'.HasStructureGroup K` and `A.CoordChangeMem A' H`.

## Main definitions

* `Bundle.Trivialization.CoordChangeMem e A H`: the coordinate changes from the trivialization `e`
  to the charts of `A` lie in `H`.
* `TauCeti.MapFiber.Atlas.CoordChangeMem A A' H`: the coordinate changes from `A` to `A'` lie
  in `H`, that is, every chart of `A` is compatible with `A'` through `H`.
* `TauCeti.MapFiber.Atlas.HasStructureGroup A H`: the atlas `A` has structure group `H`.
* `TauCeti.MapFiber.Atlas.CoordChangeLocallyConstant A`: the coordinate changes of `A` are
  locally constant in the base point.
* `Bundle.Trivialization.IsContMDiffCoordChangeMem I J e A K`: the trivialization `e` is smooth
  with a smooth inverse (`Bundle.Trivialization.IsContMDiff`), and it is compatible with `A`
  through `K`.

## Main results

* `TauCeti.MapFiber.Atlas.coordChangeMem_top`: two `C^n` atlases are compatible through the group
  of all `C^n` diffeomorphisms.
* `TauCeti.MapFiber.Atlas.CoordChangeMem.coordChangeDiffeomorph_mem` and
  `TauCeti.MapFiber.Atlas.HasStructureGroup.coordChangeDiffeomorph_mem`: for `C^n` atlases, the
  coordinate changes as diffeomorphisms of the fibre lie in `H`.
* `TauCeti.MapFiber.Atlas.HasStructureGroup.fiberDiffeomorph_mem_iff`: for atlases with
  structure group `H`, whether the fibre map of a diffeomorphism over the base, read through two
  charts over `b`, lies in `H` does not depend on the charts.
* `TauCeti.MapFiber.Atlas.CoordChangeMem.symm` and `TauCeti.MapFiber.Atlas.CoordChangeMem.trans`:
  compatibility through `H` is symmetric and transitive.
* `Bundle.Trivialization.inv_eq_coordChange_of_eq_coordChange`: the inverse of a diffeomorphism
  of the fibre that is a coordinate change is the coordinate change back.
* `Bundle.Trivialization.CoordChangeMem.exists_mem_coe_eq_coordChange_trivAt`: if `e` is
  compatible with `A` through `H`, so are the coordinate changes from the charts of `A` to `e`.
* `Bundle.Trivialization.CoordChangeMem.exists_mem_coe_eq_coordChange`: the coordinate changes
  between two trivializations compatible with `A` through `H` lie in `H`.
* `Bundle.Trivialization.CoordChangeMem.glueOfEqOn`: the gluing of two trivializations that are
  compatible with `A` through `H`, over open sets on whose overlap they agree, is compatible with
  `A` through `H`.
* `Bundle.Trivialization.CoordChangeMem.restrOpen`: so is the restriction of a compatible
  trivialization to an open set of the base.
* `TauCeti.MapFiber.Atlas.hasStructureGroup_productAtlas`: the product atlas of `Prod.fst` has
  structure group `H` for every subgroup `H`, since its coordinate changes are the identity; for
  the same reason they are locally constant
  (`TauCeti.MapFiber.Atlas.coordChangeLocallyConstant_productAtlas`).
* `TauCeti.AssociatedBundle.hasStructureGroup_mapFiberAtlas`: the atlas of an associated bundle
  has structure group any subgroup containing the action of its structure group.
* `Bundle.Trivialization.IsContMDiffCoordChangeMem.exists_coe_eq_coordChange_contMDiffOn`: the
  coordinate changes between two smooth trivializations compatible with `A` through `K` are a
  family in `K`, smooth jointly in the base and fibre points, with a smooth inverse family.
* `Bundle.Trivialization.IsContMDiffCoordChangeMem.transFiberwiseHomeomorph`: following such a
  trivialization by the inverse of a smooth homeomorphism `(x, v) ↦ (x, χ x v)` of `U × Z` with
  `χ x ∈ K` keeps the three properties.

## Implementation notes

A coordinate change between two trivializations compatible with `A` goes through the chart of
`A` at the point itself, with Mathlib's `Bundle.Trivialization.coordChange_coordChange`.
Transitivity applies this to a chart of the first atlas and a chart of the third, which are both
compatible with the middle atlas. The coordinate changes of an associated bundle are
Tau Ceti's `TauCeti.AssociatedBundle.coordChange_trivializationAt`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.1.
* [N. Steenrod, *The Topology of Fibre Bundles*][Steenrod1951], §2 (coordinate bundles with a
  structure group, and their equivalence).
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti.MapFiber.Atlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {B : Type*} [TopologicalSpace B] {M : Type*} [TopologicalSpace M] {proj : M → B}
  {A A' A'' : Atlas F proj} {H K : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)}

/-! ### Trivializations compatible with an atlas through a subgroup -/

section Trivialization

variable {e : Trivialization F proj}

/-- A trivialization `e` of `proj` is *compatible with* an atlas `A` of `proj` through a subgroup
`H` of the `C^n` diffeomorphisms of the fibre when, for every chart `A.trivAt b` and every point
`x` of both base sets, the coordinate change from `e` to that chart over `x` is an element of
`H`. -/
def _root_.Bundle.Trivialization.CoordChangeMem (e : Trivialization F proj) (A : Atlas F proj)
    (H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) : Prop :=
  ∀ b, ∀ x ∈ e.baseSet, x ∈ (A.trivAt b).baseSet → ∃ φ ∈ H, ⇑φ = e.coordChange (A.trivAt b) x

theorem _root_.Bundle.Trivialization.coordChangeMem_iff :
    e.CoordChangeMem A H ↔ ∀ b, ∀ x ∈ e.baseSet, x ∈ (A.trivAt b).baseSet →
      ∃ φ ∈ H, ⇑φ = e.coordChange (A.trivAt b) x :=
  Iff.rfl

/-- Compatibility of a trivialization with an atlas through `H` passes to a larger subgroup. -/
theorem _root_.Bundle.Trivialization.CoordChangeMem.mono (h : e.CoordChangeMem A H)
    (hHK : H ≤ K) : e.CoordChangeMem A K :=
  fun b x hx hb ↦ (h b x hx hb).imp fun _ hφ ↦ ⟨hHK hφ.1, hφ.2⟩

/-- Over a point `b` of the base sets of `e₁` and `e₂`, a diffeomorphism `φ` of the model fibre
that is the coordinate change from `e₁` to `e₂` has as its inverse the coordinate change from `e₂`
to `e₁`. This is `Bundle.Trivialization.symm_eq_coordChange_of_eq_coordChange` for an element of
the group of diffeomorphisms of `F`. -/
theorem _root_.Bundle.Trivialization.inv_eq_coordChange_of_eq_coordChange
    {e₁ e₂ : Trivialization F proj} {b : B} (h₁ : b ∈ e₁.baseSet) (h₂ : b ∈ e₂.baseSet)
    {φ : F ≃ₘ^n⟮IF, IF⟯ F} (h : ⇑φ = e₁.coordChange e₂ b) :
    ⇑φ⁻¹ = e₂.coordChange e₁ b := by
  rw [Diffeomorph.coe_inv, ← Diffeomorph.toEquiv_coe_symm]
  exact Trivialization.symm_eq_coordChange_of_eq_coordChange h₁ h₂
    (by rw [Diffeomorph.coe_toEquiv, h])

/-- If a trivialization `e` is compatible with an atlas `A` through `H`, then so are the
coordinate changes in the other direction: over every point `x` of both base sets, the coordinate
change from the chart `A.trivAt b` to `e` is an element of `H`, the inverse of the one from `e` to
`A.trivAt b`. -/
theorem _root_.Bundle.Trivialization.CoordChangeMem.exists_mem_coe_eq_coordChange_trivAt
    (h : e.CoordChangeMem A H) (b : B) {x : B} (hb : x ∈ (A.trivAt b).baseSet)
    (he : x ∈ e.baseSet) : ∃ φ ∈ H, ⇑φ = (A.trivAt b).coordChange e x := by
  obtain ⟨φ, hφH, hφ⟩ := h b x he hb
  exact ⟨φ⁻¹, inv_mem hφH, Trivialization.inv_eq_coordChange_of_eq_coordChange he hb hφ⟩

/-- If two trivializations `e` and `e'` are compatible with an atlas `A` through `H`, then over
every point `x` of both base sets the coordinate change from `e` to `e'` is an element of `H`:
it is the coordinate change from `e` to the chart of `A` at `x`, followed by that from the
chart to `e'`. -/
theorem _root_.Bundle.Trivialization.CoordChangeMem.exists_mem_coe_eq_coordChange
    {e' : Trivialization F proj} (h : e.CoordChangeMem A H) (h' : e'.CoordChangeMem A H) {x : B}
    (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet) : ∃ φ ∈ H, ⇑φ = e.coordChange e' x := by
  obtain ⟨φ, hφH, hφ⟩ := h x x he (A.mem_baseSet_trivAt x)
  obtain ⟨ψ, hψH, hψ⟩ := h'.exists_mem_coe_eq_coordChange_trivAt x (A.mem_baseSet_trivAt x) he'
  refine ⟨ψ * φ, mul_mem hψH hφH, funext fun v ↦ ?_⟩
  rw [Diffeomorph.coe_mul, comp_apply, hφ, hψ,
    Trivialization.coordChange_coordChange _ _ _ he (A.mem_baseSet_trivAt x)]

/-- If two trivializations of `proj` are compatible with `A` through `H`, so is their gluing
`Bundle.Trivialization.glueOfEqOn` over open sets of their base sets on whose overlap they
agree. -/
theorem _root_.Bundle.Trivialization.CoordChangeMem.glueOfEqOn {e' : Trivialization F proj}
    {U U' : Set B} (hU : IsOpen U) (hU' : IsOpen U') (hUe : U ⊆ e.baseSet)
    (hUe' : U' ⊆ e'.baseSet) (heq : EqOn e e' (proj ⁻¹' (U ∩ U'))) (he : e.CoordChangeMem A H)
    (he' : e'.CoordChangeMem A H) : (e.glueOfEqOn e' hU hU' hUe hUe' heq).CoordChangeMem A H := by
  intro b x hx hb
  have hx' := hx
  rw [Trivialization.glueOfEqOn_baseSet] at hx
  rcases hx with hx | hx
  · rw [Trivialization.coordChange_eq_of_eqOn _ e _ hx' (hUe hx)
      fun y hy ↦ e.glueOfEqOn_apply_of_mem_left e' hU hU' hUe hUe' heq (hy.symm ▸ hx)]
    exact he b x (hUe hx) hb
  · rw [Trivialization.coordChange_eq_of_eqOn _ e' _ hx' (hUe' hx)
      fun y hy ↦ e.glueOfEqOn_apply_of_mem_right e' hU hU' hUe hUe' heq (hy.symm ▸ hx)]
    exact he' b x (hUe' hx) hb

/-- If a trivialization is compatible with `A` through `H`, so is its restriction to an open set
of the base. -/
theorem _root_.Bundle.Trivialization.CoordChangeMem.restrOpen (h : e.CoordChangeMem A H)
    {s : Set B} (hs : IsOpen s) : (e.restrOpen s hs).CoordChangeMem A H := by
  intro b x hx hb
  rw [e.coordChange_restrOpen_left hs]
  exact h b x hx.1 hb

end Trivialization

/-! ### Compatibility through a subgroup -/

/-- Two atlases `A` and `A'` of `proj` are *compatible through* a subgroup `H` of the `C^n`
diffeomorphisms of the fibre when every chart `A.trivAt b` of the first is compatible with the
second through `H`: for all charts `A.trivAt b` and `A'.trivAt b'` and every point `x` of both base
sets, the coordinate change from the first to the second over `x` is an element of `H`. -/
def CoordChangeMem (A A' : Atlas F proj) (H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) : Prop :=
  ∀ b, (A.trivAt b).CoordChangeMem A' H

/-- Two atlases are compatible through `H` exactly when every chart of the first is compatible
with the second through `H`. -/
theorem coordChangeMem_iff_forall_coordChangeMem_trivAt :
    A.CoordChangeMem A' H ↔ ∀ b, (A.trivAt b).CoordChangeMem A' H :=
  Iff.rfl

theorem coordChangeMem_iff :
    A.CoordChangeMem A' H ↔ ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A'.trivAt b').baseSet →
      ∃ φ ∈ H, ⇑φ = (A.trivAt b).coordChange (A'.trivAt b') x :=
  Iff.rfl

/-- An atlas `A` *has structure group* `H` when its coordinate changes are elements of `H`. -/
def HasStructureGroup (A : Atlas F proj) (H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) : Prop :=
  A.CoordChangeMem A H

theorem hasStructureGroup_iff :
    A.HasStructureGroup H ↔ ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
      ∃ φ ∈ H, ⇑φ = (A.trivAt b).coordChange (A.trivAt b') x :=
  Iff.rfl

theorem hasStructureGroup_iff_coordChangeMem : A.HasStructureGroup H ↔ A.CoordChangeMem A H :=
  Iff.rfl

/-- Compatibility through `H` passes to a larger subgroup. -/
theorem CoordChangeMem.mono (h : A.CoordChangeMem A' H) (hHK : H ≤ K) : A.CoordChangeMem A' K :=
  fun b ↦ (h b).mono hHK

/-- An atlas with structure group `H` has every larger structure group. -/
theorem HasStructureGroup.mono (h : A.HasStructureGroup H) (hHK : H ≤ K) :
    A.HasStructureGroup K :=
  hasStructureGroup_iff_coordChangeMem.2 (hasStructureGroup_iff_coordChangeMem.1 h |>.mono hHK)

/-- Compatibility through `H` is symmetric: the coordinate changes from `A'` to `A` are the
inverses of those from `A` to `A'`. -/
theorem CoordChangeMem.symm (h : A.CoordChangeMem A' H) : A'.CoordChangeMem A H :=
  fun b' b _ hb' hb ↦ (h b).exists_mem_coe_eq_coordChange_trivAt b' hb' hb

/-- Compatibility through `H` is transitive: a coordinate change from `A` to `A''` over `x` is the
composite of those through the chart of `A'` at `x`. -/
theorem CoordChangeMem.trans (h : A.CoordChangeMem A' H) (h' : A'.CoordChangeMem A'' H) :
    A.CoordChangeMem A'' H :=
  fun b b'' _ hb hb'' ↦ (h b).exists_mem_coe_eq_coordChange (h'.symm b'') hb hb''

/-- Every chart of an atlas with structure group `H` is compatible with the atlas through `H`. -/
theorem HasStructureGroup.coordChangeMem_trivAt (h : A.HasStructureGroup H) (b : B) :
    (A.trivAt b).CoordChangeMem A H :=
  coordChangeMem_iff_forall_coordChangeMem_trivAt.1 (hasStructureGroup_iff_coordChangeMem.1 h) b

/-! ### Locally constant coordinate changes -/

/-- The coordinate changes of an atlas `A` are *locally constant* when, for any two charts
`A.trivAt b` and `A.trivAt b'` and every point `x` of both base sets, the coordinate change
`y ↦ (A.trivAt b).coordChange (A.trivAt b') y` between them equals its value at `x` on a
neighbourhood of `x`. -/
def CoordChangeLocallyConstant (A : Atlas F proj) : Prop :=
  ∀ b b' x, x ∈ (A.trivAt b).baseSet → x ∈ (A.trivAt b').baseSet →
    (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
      fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x

theorem coordChangeLocallyConstant_iff :
    A.CoordChangeLocallyConstant ↔ ∀ b b' x, x ∈ (A.trivAt b).baseSet →
      x ∈ (A.trivAt b').baseSet →
        (fun y ↦ (A.trivAt b).coordChange (A.trivAt b') y) =ᶠ[nhds x]
          fun _ ↦ (A.trivAt b).coordChange (A.trivAt b') x :=
  Iff.rfl

/-! ### Smooth atlases -/

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} [ChartedSpace HM M]

/-- **Smooth atlases are compatible through the whole group.** The coordinate changes between two
`C^n` atlases are `C^n` diffeomorphisms of the fibre. -/
theorem coordChangeMem_top (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM) :
    A.CoordChangeMem A' (⊤ : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) := fun b b' _ hb hb' ↦
  ⟨(A.trivAt b).coordChangeDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt b)
      (hA'.isContMDiff_trivAt b') hb hb', Subgroup.mem_top _,
    Trivialization.coe_coordChangeDiffeomorph ..⟩

/-- A `C^n` atlas has the group of all `C^n` diffeomorphisms of the fibre as structure group. -/
theorem IsContMDiff.hasStructureGroup_top (hA : A.IsContMDiff n IB IF IM) :
    A.HasStructureGroup (⊤ : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) :=
  hasStructureGroup_iff_coordChangeMem.2 (coordChangeMem_top hA hA)

/-- If two `C^n` atlases `A` and `A'` are compatible through `H`, then the coordinate change from
`A.trivAt b` to `A'.trivAt b'` over a point of both base sets, as a diffeomorphism of the fibre,
is an element of `H`. -/
theorem CoordChangeMem.coordChangeDiffeomorph_mem (h : A.CoordChangeMem A' H)
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM) {b b' x : B}
    (hb : x ∈ (A.trivAt b).baseSet) (hb' : x ∈ (A'.trivAt b').baseSet) :
    (A.trivAt b).coordChangeDiffeomorph (A'.trivAt b') (hA.isContMDiff_trivAt b)
      (hA'.isContMDiff_trivAt b') hb hb' ∈ H := by
  obtain ⟨φ, hφ, hφe⟩ := coordChangeMem_iff.1 h b b' x hb hb'
  convert hφ
  ext v
  rw [Trivialization.coe_coordChangeDiffeomorph, hφe]

/-- In a `C^n` atlas with structure group `H`, the coordinate change from `A.trivAt b` to
`A.trivAt b'` over a point of both base sets, as a diffeomorphism of the fibre, is an element of
`H`. -/
theorem HasStructureGroup.coordChangeDiffeomorph_mem (h : A.HasStructureGroup H)
    (hA : A.IsContMDiff n IB IF IM) {b b' x : B} (hb : x ∈ (A.trivAt b).baseSet)
    (hb' : x ∈ (A.trivAt b').baseSet) :
    (A.trivAt b).coordChangeDiffeomorph (A.trivAt b') (hA.isContMDiff_trivAt b)
      (hA.isContMDiff_trivAt b') hb hb' ∈ H :=
  (hasStructureGroup_iff_coordChangeMem.1 h).coordChangeDiffeomorph_mem hA hA hb hb'

/-- **Chart independence of the fibre maps.** Let `A` and `A'` be `C^n` atlases of `proj` and
`proj'` with structure group `H`, and `Φ` a `C^n` diffeomorphism over the base. Over a point `b`
of the base sets of `A.trivAt b₀` and `A'.trivAt b₁`, the fibre map of `Φ` read through these
charts lies in `H` if and only if the one read through the charts at `b` does. -/
theorem HasStructureGroup.fiberDiffeomorph_mem_iff {EM' : Type*} [NormedAddCommGroup EM']
    [NormedSpace 𝕜 EM'] {HM' : Type*} [TopologicalSpace HM'] {IM' : ModelWithCorners 𝕜 EM' HM'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] {proj' : M' → B}
    {A' : Atlas F proj'} (hH : A.HasStructureGroup H) (hH' : A'.HasStructureGroup H)
    (hA : A.IsContMDiff n IB IF IM) (hA' : A'.IsContMDiff n IB IF IM') (Φ : M ≃ₘ^n⟮IM, IM'⟯ M')
    (h : ∀ p, proj' (Φ p) = proj p) {b₀ b₁ b : B} (hb₀ : b ∈ (A.trivAt b₀).baseSet)
    (hb₁ : b ∈ (A'.trivAt b₁).baseSet) :
    (A.trivAt b₀).fiberDiffeomorph (A'.trivAt b₁) (hA.isContMDiff_trivAt b₀)
        (hA'.isContMDiff_trivAt b₁) Φ h hb₀ hb₁ ∈ H ↔
      (A.trivAt b).fiberDiffeomorph (A'.trivAt b) (hA.isContMDiff_trivAt b)
        (hA'.isContMDiff_trivAt b) Φ h (A.mem_baseSet_trivAt b) (A'.mem_baseSet_trivAt b) ∈ H := by
  rw [Trivialization.fiberDiffeomorph_eq_coordChangeDiffeomorph_trans (A.trivAt b) _
      (hA.isContMDiff_trivAt b) _ Φ h (A.mem_baseSet_trivAt b) hb₁,
    Trivialization.fiberDiffeomorph_eq_trans_coordChangeDiffeomorph (A.trivAt b)
      (A'.trivAt b) _ (hA'.isContMDiff_trivAt b) Φ h _ (A'.mem_baseSet_trivAt b),
    ← Diffeomorph.mul_def, ← Diffeomorph.mul_def,
    H.mul_mem_cancel_right (hH.coordChangeDiffeomorph_mem hA hb₀ (A.mem_baseSet_trivAt b)),
    H.mul_mem_cancel_left (hH'.coordChangeDiffeomorph_mem hA' (A'.mem_baseSet_trivAt b) hb₁)]

/-- The product atlas has structure group `H` for every subgroup `H` of the `C^n` diffeomorphisms
of `F`, since each of its coordinate changes is the identity element. -/
theorem hasStructureGroup_productAtlas (H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)) :
    (productAtlas B F).HasStructureGroup H := by
  rw [hasStructureGroup_iff]
  intro b b' x _ _
  exact ⟨1, one_mem H, by rw [coordChange_trivAt_productAtlas, Diffeomorph.coe_one]⟩

/-- The coordinate changes of the product atlas are locally constant, since each of them is the
identity. -/
theorem coordChangeLocallyConstant_productAtlas :
    (productAtlas B F).CoordChangeLocallyConstant :=
  coordChangeLocallyConstant_iff.2 fun b b' x _ _ ↦
    Filter.Eventually.of_forall fun y ↦ by simp only [coordChange_trivAt_productAtlas]

end TauCeti.MapFiber.Atlas

/-! ### Associated bundles -/

namespace TauCeti.AssociatedBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω} {B : Type*} [TopologicalSpace B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  (IG : ModelWithCorners 𝕜 EG HG) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [MulAction G F] [ContinuousSMul G F] [ContMDiffSMul IG IF n G F]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- **The structure group of an associated bundle.** If a subgroup `H` of the `C^n`
diffeomorphisms of `F` contains the action of every element of `G`, then the atlas of the charted
total space of the associated bundle `P ×_G F` has structure group `H`: its coordinate changes act
by the transition functions of `P`. -/
theorem hasStructureGroup_mapFiberAtlas {H : Subgroup (F ≃ₘ^n⟮IF, IF⟯ F)}
    (hH : ∀ g : G, Diffeomorph.smul IG IF n g ∈ H) :
    (ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle G P F)).HasStructureGroup H := by
  rw [MapFiber.Atlas.hasStructureGroup_iff]
  intro b b' x hb hb'
  rw [ManifoldTotalSpace.baseSet_trivAt_mapFiberAtlas, baseSet_trivializationAt] at hb hb'
  refine ⟨Diffeomorph.smul IG IF n
    ((trivializationAt G P b).coordChange (trivializationAt G P b') x 1), hH _, funext fun v ↦ ?_⟩
  rw [ManifoldTotalSpace.coordChange_mapFiberAtlas, coordChange_trivializationAt hb hb',
    Diffeomorph.smul_apply]

end TauCeti.AssociatedBundle

/-! ### Smooth trivializations compatible with an atlas through a subgroup -/

section IsContMDiffCoordChangeMem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {p : M → B} {A : TauCeti.MapFiber.Atlas Z p} {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

/-- A trivialization `e` of `p` is *smooth and compatible with `A` through `K`* when it is smooth
on its source with a smooth inverse on its target (`Bundle.Trivialization.IsContMDiff`), and its
coordinate changes with the charts of `A` lie in `K` (`Bundle.Trivialization.CoordChangeMem`).
The models with corners `I` of the total space and `J` of the base are explicit; that of the
fibre is the one of `K`. -/
structure Bundle.Trivialization.IsContMDiffCoordChangeMem (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ F G) (e : Trivialization Z p) (A : TauCeti.MapFiber.Atlas Z p)
    (K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)) : Prop where
  /-- The trivialization is smooth on its source, with a smooth inverse on its target. -/
  isContMDiff : e.IsContMDiff ∞ J IZ I
  /-- The coordinate changes with the charts of `A` lie in `K`. -/
  coordChangeMem : e.CoordChangeMem A K

variable {e : Trivialization Z p}

/-- A trivialization is smooth and compatible with `A` through `K` exactly when it is smooth with
a smooth inverse and its coordinate changes with `A` lie in `K`. -/
theorem Bundle.Trivialization.isContMDiffCoordChangeMem_iff :
    e.IsContMDiffCoordChangeMem I J A K ↔ e.IsContMDiff ∞ J IZ I ∧ e.CoordChangeMem A K :=
  ⟨fun h ↦ ⟨h.isContMDiff, h.coordChangeMem⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The restriction of a smooth trivialization compatible with `A` through `K` to an open set of
the base is again smooth and compatible with `A` through `K`. -/
theorem Bundle.Trivialization.IsContMDiffCoordChangeMem.restrOpen
    (he : e.IsContMDiffCoordChangeMem I J A K) {s : Set B} (hs : IsOpen s) :
    (e.restrOpen s hs).IsContMDiffCoordChangeMem I J A K :=
  ⟨he.isContMDiff.restrOpen hs, he.coordChangeMem.restrOpen hs⟩

/-- The gluing `Bundle.Trivialization.glueOfEqOn` of two smooth trivializations compatible with
`A` through `K`, over open sets of their base sets on whose overlap they agree, is again smooth
and compatible with `A` through `K`. -/
theorem Bundle.Trivialization.IsContMDiffCoordChangeMem.glueOfEqOn
    {e' : Trivialization Z p} {U U' : Set B} (hU : IsOpen U) (hU' : IsOpen U')
    (hUe : U ⊆ e.baseSet) (hUe' : U' ⊆ e'.baseSet)
    (heq : EqOn e e' (p ⁻¹' (U ∩ U'))) (he : e.IsContMDiffCoordChangeMem I J A K)
    (he' : e'.IsContMDiffCoordChangeMem I J A K) :
    (e.glueOfEqOn e' hU hU' hUe hUe' heq).IsContMDiffCoordChangeMem I J A K :=
  ⟨he.isContMDiff.glueOfEqOn hU hU' hUe hUe' heq he'.isContMDiff,
    he.coordChangeMem.glueOfEqOn hU hU' hUe hUe' heq he'.coordChangeMem⟩

/-- The coordinate changes between two smooth trivializations `e` and `e'` compatible with `A`
through `K` form a family `g : B → K`: over every point `x` of both base sets, `g x` is the
coordinate change from `e` to `e'` and `(g x)⁻¹` the one from `e'` to `e`. The maps
`(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are smooth over the overlap of the base sets. -/
theorem Bundle.Trivialization.IsContMDiffCoordChangeMem.exists_coe_eq_coordChange_contMDiffOn
    {e' : Trivialization Z p} (he : e.IsContMDiffCoordChangeMem I J A K)
    (he' : e'.IsContMDiffCoordChangeMem I J A K) :
    ∃ g : B → K, (∀ x ∈ e.baseSet ∩ e'.baseSet,
        ⇑(g x : Z ≃ₘ⟮IZ, IZ⟯ Z) = e.coordChange e' x ∧
          ⇑((g x)⁻¹ : Z ≃ₘ⟮IZ, IZ⟯ Z) = e'.coordChange e x) ∧
      ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ (g q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2)
        ((e.baseSet ∩ e'.baseSet) ×ˢ univ) ∧
      ContMDiffOn (J.prod IZ) IZ ∞ (fun q : B × Z ↦ ((g q.1)⁻¹ : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2)
        ((e.baseSet ∩ e'.baseSet) ×ˢ univ) := by
  have hg (x : B) : ∃ k : K, x ∈ e.baseSet ∩ e'.baseSet →
      ⇑(k : Z ≃ₘ⟮IZ, IZ⟯ Z) = e.coordChange e' x := by
    by_cases hx : x ∈ e.baseSet ∩ e'.baseSet
    · obtain ⟨k, hk, hk'⟩ := he.coordChangeMem.exists_mem_coe_eq_coordChange he'.coordChangeMem
        hx.1 hx.2
      exact ⟨⟨k, hk⟩, fun _ ↦ hk'⟩
    · exact ⟨1, fun h ↦ absurd h hx⟩
  choose g hg using hg
  have hg' (x : B) (hx : x ∈ e.baseSet ∩ e'.baseSet) :
      ⇑((g x)⁻¹ : Z ≃ₘ⟮IZ, IZ⟯ Z) = e'.coordChange e x :=
    Trivialization.inv_eq_coordChange_of_eq_coordChange hx.1 hx.2 (hg x hx)
  refine ⟨g, fun x hx ↦ ⟨hg x hx, hg' x hx⟩, ?_, ?_⟩
  · exact (e.contMDiffOn_coordChange_uncurry e' he.isContMDiff.contMDiffOn_symm
      he'.isContMDiff.contMDiffOn).congr fun q hq ↦ by rw [hg q.1 hq.1]
  · exact ((e'.contMDiffOn_coordChange_uncurry e he'.isContMDiff.contMDiffOn_symm
      he.isContMDiff.contMDiffOn).mono (prod_mono (inter_comm _ _).subset subset_rfl)).congr
        fun q hq ↦ by rw [hg' q.1 hq.1]

/-- Let `e` be a smooth trivialization compatible with `A` through `K`, `U` an open subset of its
base set, and `Φ` a homeomorphism of `U × Z` of the form `Φ (x, v) = (x, χ x v)` for a family
`χ : U → K`. If `Φ` and its inverse are smooth, then `e` followed by the inverse of `Φ`
(`Bundle.Trivialization.transFiberwiseHomeomorph`) is smooth and compatible with `A` through
`K`: its coordinate change with a chart of `A` over `x` is `χ x` followed by that of `e`. -/
theorem Bundle.Trivialization.IsContMDiffCoordChangeMem.transFiberwiseHomeomorph
    (he : e.IsContMDiffCoordChangeMem I J A K)
    {U : TopologicalSpace.Opens B} (hU : (U : Set B) ⊆ e.baseSet) {Φ : U × Z ≃ₜ U × Z}
    {χ : U → K} (hχ : ∀ q, Φ q = (q.1, (χ q.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) q.2))
    (hΦ : ContMDiff (J.prod IZ) (J.prod IZ) ∞ Φ)
    (hΦ_symm : ContMDiff (J.prod IZ) (J.prod IZ) ∞ Φ.symm) :
    (e.transFiberwiseHomeomorph hU Φ.symm
      (Homeomorph.fst_symm_apply_of_apply_eq_prodMk hχ)).IsContMDiffCoordChangeMem I J A K := by
  refine ⟨he.isContMDiff.transFiberwiseHomeomorph hU Φ.symm _ hΦ_symm hΦ,
    Trivialization.coordChangeMem_iff.2 fun y x hx hy ↦ ?_⟩
  rw [Trivialization.transFiberwiseHomeomorph_baseSet] at hx
  obtain ⟨k, hk, hk'⟩ := Trivialization.coordChangeMem_iff.1 he.coordChangeMem y x (hU hx) hy
  refine ⟨k * χ ⟨x, hx⟩, K.mul_mem hk (χ _).property, ?_⟩
  rw [Trivialization.coordChange_transFiberwiseHomeomorph_symm_left e hU
      (χ := fun q ↦ (χ q : Z ≃ₘ⟮IZ, IZ⟯ Z).toHomeomorph) hχ _ hx,
    Diffeomorph.coe_mul, hk', Diffeomorph.coe_toHomeomorph]

/-- Every chart of a smooth atlas with structure group `K` is a smooth trivialization compatible
with the atlas through `K`. -/
theorem TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffCoordChangeMem_trivAt
    (hA : A.IsContMDiff ∞ J IZ I) (hAK : A.HasStructureGroup K) (b : B) :
    (A.trivAt b).IsContMDiffCoordChangeMem I J A K :=
  ⟨hA.isContMDiff_trivAt b, hAK.coordChangeMem_trivAt b⟩

end IsContMDiffCoordChangeMem

end
