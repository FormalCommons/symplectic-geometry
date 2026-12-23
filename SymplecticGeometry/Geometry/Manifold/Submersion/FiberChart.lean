/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Local trivializations of the fibers of a submersion

Let `f : M → N` be a `C^n` submersion at `x`, with complement `F` of the model of `N` in the model
of `M`, and with `M` modelled without boundary. In the charts of the submersion `f` reads as the
first projection `E ≃ E'' × F → E''`, so the inverse of the domain chart, applied to the chart of
`N` in the first factor and to the identity of `F` in the second, is a fiber chart: a partial
diffeomorphism `σ` from a box `V ×ˢ D` of `N × F` onto an open neighbourhood of `x` in `M`, with
`f (σ (b, v)) = b` (`Manifold.IsSubmersionAtOfComplement.exists_fiberChart`). Restricting it
to a box inside a neighbourhood of `x` gives one whose image lies in that neighbourhood
(`Manifold.IsSubmersionAtOfComplement.exists_fiberChart_subset`). Its inverse is
`y ↦ (f y, v)`, with `v` the second coordinate of the domain chart at `y`, so it is smooth, and
`σ` is a diffeomorphism onto its image, not only a smooth open embedding. The maps are those
of the proof of Tau Ceti's
`Manifold.IsSubmersionAtOfComplement.exists_contMDiffOn_uncurry_section`, which builds from the
same charts a smooth family of local sections of `f`, and the computation of `f` in the charts
is Tau Ceti's `Manifold.IsSubmersionAtOfComplement.codChart_extend_apply`.

For such a `σ` and a point `b`, the fiber transport `PartialDiffeomorph.fiberTransport σ b` sends
`y` to `σ (b, (σ.symm y).2)`: it keeps the fiber coordinate of `y` and moves it into the fiber over
`b`. On the image of `σ` it is jointly smooth in `(b, y)`
(`PartialDiffeomorph.contMDiffOn_fiberTransport`), it is the identity on the fiber over `b`
(`PartialDiffeomorph.fiberTransport_eq_self`), and between the parts of two fibers in the image
of `σ` the transports are inverse bijections (`PartialDiffeomorph.bijOn_fiberTransport`,
`PartialDiffeomorph.invOn_fiberTransport`), restrictions of the jointly smooth map.
Each point of the image of `σ` is the transport, to its own base point, of every point with the
same fiber coordinate (`PartialDiffeomorph.eq_fiberTransport_of_snd_symm_eq`).

When `σ` lies over `N` for a map `f` differentiable at `σ q`, the differential of `f` sends
`dσ v` to the component of `v` in `N` (`PartialDiffeomorph.mfderiv_mfderiv_apply_eq_fst`), so
`dσ` sends the vectors tangent to `{b} × F` into the kernel of `df`; conversely, each vector in
that kernel is `dσ (0, (dσ⁻¹ u).2)` (`PartialDiffeomorph.mfderiv_mk_zero_snd_mfderiv_symm`), and
is `0` when `(dσ⁻¹ u).2` is (`PartialDiffeomorph.eq_zero_of_snd_mfderiv_symm_eq_zero`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 E'' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

namespace Manifold.IsSubmersionAtOfComplement

variable {f : M → N} {x : M}

/-- The fiber chart of `exists_fiberChart`, built from the charts `φ` of `M` and `ψ` of `N` and
the splitting `e` in which `f` reads as the first projection, `ψ (f y) = (e (φ y)).1`. -/
private theorem exists_fiberChart_of_charts [I.Boundaryless] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N G} {e : E ≃L[𝕜] E'' × F} (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    (hψ : ψ ∈ IsManifold.maximalAtlas J n N) (hx : x ∈ φ.source)
    (hmaps : MapsTo f φ.source ψ.source) (hfd : ContMDiffOn I J n f φ.source)
    (hf : ∀ y ∈ φ.source, ψ.extend J (f y) = (e (φ.extend I y)).1) :
    ∃ (V : Set N) (D : Set F) (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n),
      IsOpen V ∧ f x ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ x ∈ σ.target ∧
      ∀ q ∈ σ.source, f (σ q) = q.1 := by
  -- The box `U ×ˢ D` around `e (φ x)` inside the image of the chart target.
  have hW : IsOpen (e.symm ⁻¹' (φ.extend I).target) :=
    φ.isOpen_extend_target.preimage e.symm.continuous
  have hxW : e (φ.extend I x) ∈ e.symm ⁻¹' (φ.extend I).target := by
    rw [mem_preimage, e.symm_apply_apply]
    exact (φ.extend I).map_source (by rwa [φ.extend_source])
  obtain ⟨U, D, hU, hD, hxU, hxD, hUD⟩ := isOpen_prod_iff.1 hW _ _ hxW
  let V := ψ.source ∩ ψ.extend J ⁻¹' U
  -- The candidate chart: read `b` through `ψ`, keep `v`, and undo the splitting and `φ`.
  let σ₀ : N × F → M := fun q ↦ (φ.extend I).symm (e.symm (ψ.extend J q.1, q.2))
  -- On the box, `σ₀` lands in the source of `φ`, `φ` reads it back as `(ψ b, v)`, and it lies
  -- over `b`, since `f` reads as the first projection in the charts and `ψ` is injective.
  have hσ₀ {q : N × F} (hq : q ∈ V ×ˢ D) :
      σ₀ q ∈ φ.source ∧ e (φ.extend I (σ₀ q)) = (ψ.extend J q.1, q.2) ∧ f (σ₀ q) = q.1 := by
    have hw : e.symm (ψ.extend J q.1, q.2) ∈ (φ.extend I).target :=
      hUD (mk_mem_prod hq.1.2 hq.2)
    have hs : σ₀ q ∈ φ.source := by
      have := (φ.extend I).map_target hw
      rwa [φ.extend_source] at this
    have he : e (φ.extend I (σ₀ q)) = (ψ.extend J q.1, q.2) := by
      simp only [σ₀, (φ.extend I).right_inv hw, e.apply_symm_apply]
    refine ⟨hs, he, ?_⟩
    have hq₁ : q.1 ∈ (ψ.extend J).source := by rw [ψ.extend_source]; exact hq.1.1
    have hfs : f (σ₀ q) ∈ (ψ.extend J).source := by rw [ψ.extend_source]; exact hmaps hs
    exact (ψ.extend J).injOn hfs hq₁ (by rw [hf _ hs, he])
  -- The partial diffeomorphism. Its inverse is `y ↦ (f y, v)`, with `v` the coordinate in `F` of
  -- `φ y` after the splitting, on the points of the source of `φ` that it sends into the box.
  let σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n :=
    { toFun := σ₀
      invFun := fun y ↦ (f y, (e (φ.extend I y)).2)
      source := V ×ˢ D
      target := φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))
      map_source' := fun (q : N × F) (hq : q ∈ V ×ˢ D) ↦ ⟨(hσ₀ hq).1, by
        rw [mem_preimage, mem_preimage, (hσ₀ hq).2.1]; exact mk_mem_prod hq.1.2 hq.2⟩
      map_target' := fun (y : M) (hy : y ∈ φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))) ↦
        ⟨⟨hmaps hy.1, by rw [mem_preimage, hf _ hy.1]; exact hy.2.1⟩, hy.2.2⟩
      -- The maps are inverse: by `hσ₀` on the box, and by the formula `hf` for `f` on the target.
      left_inv' := fun (q : N × F) (hq : q ∈ V ×ˢ D) ↦
        Prod.ext (hσ₀ hq).2.2 (by simp only [(hσ₀ hq).2.1])
      right_inv' := fun (y : M) (hy : y ∈ φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))) ↦ by
        have hy' : y ∈ (φ.extend I).source := by rw [φ.extend_source]; exact hy.1
        simp only [σ₀, hf _ hy.1, Prod.mk.eta, e.symm_apply_apply, (φ.extend I).left_inv hy']
      -- Both sets are open, and both maps are built from charts, their inverses, `f` and linear
      -- maps, so they are `C^n` where they are defined.
      open_source := (ψ.isOpen_extend_preimage hU).prod hD
      open_target := φ.isOpen_extend_preimage ((hU.prod hD).preimage e.continuous)
      contMDiffOn_toFun := by
        have h₁ : ContMDiffOn (J.prod 𝓘(𝕜, F)) 𝓘(𝕜, E'' × F) n
            (fun q : N × F ↦ (ψ.extend J q.1, q.2)) (V ×ˢ D) :=
          ((ψ.contMDiffOn_extend hψ).comp contMDiffOn_fst
            fun (q : N × F) (hq : q ∈ V ×ˢ D) ↦ hq.1.1).prodMk_space contMDiffOn_snd
        have h₂ := (e.symm : (E'' × F) →L[𝕜] E).contMDiff.comp_contMDiffOn h₁
        refine (contMDiffOn_extend_symm hφ).comp h₂ fun q hq ↦ ?_
        rw [← φ.extend_target']
        exact hUD (mk_mem_prod hq.1.2 hq.2)
      contMDiffOn_invFun := by
        refine (hfd.mono inter_subset_left).prodMk ?_
        exact ((ContinuousLinearMap.snd 𝕜 E'' F).comp (e : E →L[𝕜] E'' × F)).contMDiff
          |>.comp_contMDiffOn ((φ.contMDiffOn_extend hφ).mono inter_subset_left) }
  -- The box is open, `x` is in the target, and `σ` lies over `N` by `hσ₀`.
  refine ⟨V, D, σ, ψ.isOpen_extend_preimage hU, ⟨hmaps hx, ?_⟩, hD, rfl,
    ⟨hx, mk_mem_prod hxU hxD⟩, fun q hq ↦ (hσ₀ hq).2.2⟩
  rw [mem_preimage, hf _ hx]
  exact hxU

/-- **Fiber charts of a submersion.** If `f : M → N` is a `C^n` submersion at `x` with complement
`F`, and `M` is modelled without boundary, there are open sets `V ∋ f x` of `N` and `D` of `F` and
a partial diffeomorphism `σ` from `V ×ˢ D` onto an open neighbourhood of `x`, with
`f (σ q) = q.1` for every `q ∈ V ×ˢ D`. -/
theorem exists_fiberChart [I.Boundaryless] (h : IsSubmersionAtOfComplement F I J n f x) :
    ∃ (V : Set N) (D : Set F) (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n),
      IsOpen V ∧ f x ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ x ∈ σ.target ∧
      ∀ q ∈ σ.source, f (σ q) = q.1 :=
  exists_fiberChart_of_charts h.domChart_mem_maximalAtlas h.codChart_mem_maximalAtlas
    h.mem_domChart_source h.mapsto_domChart_source_codChart_source h.contMDiffOn
    fun _ hy ↦ by rw [h.codChart_extend_apply hy, projection_apply]

/-- **Fiber charts of a submersion inside a neighbourhood.** If `f : M → N` is a `C^n` submersion
at `x` with complement `F`, and `M` is modelled without boundary, then for every neighbourhood
`O` of `x` there are open sets `V ∋ f x` of `N` and `D` of `F` and a partial diffeomorphism `σ`
from `V ×ˢ D` onto an open neighbourhood of `x` contained in `O`, with `f (σ q) = q.1` for every
`q ∈ V ×ˢ D`. -/
theorem exists_fiberChart_subset [I.Boundaryless] (h : IsSubmersionAtOfComplement F I J n f x)
    {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ (V : Set N) (D : Set F) (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n),
      IsOpen V ∧ f x ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ x ∈ σ.target ∧ σ.target ⊆ O ∧
      ∀ q ∈ σ.source, f (σ q) = q.1 := by
  obtain ⟨V, D, σ, -, -, -, -, hx, hσ⟩ := h.exists_fiberChart
  obtain ⟨q₀, hq₀, rfl⟩ : ∃ q ∈ σ.source, σ q = x := ⟨_, σ.map_target hx, σ.right_inv hx⟩
  -- The points of the source that `σ` maps into the interior of `O` form an open set around
  -- `q₀`; restrict `σ` to a box around `q₀` inside it.
  have hU : IsOpen (σ.source ∩ σ ⁻¹' interior O) :=
    σ.contMDiffOn.continuousOn.isOpen_inter_preimage σ.open_source isOpen_interior
  obtain ⟨V', D', hV', hD', hxV', hxD', hVD⟩ :=
    isOpen_prod_iff.1 hU q₀.1 q₀.2 ⟨hq₀, mem_interior_iff_mem_nhds.2 hO⟩
  refine ⟨V', D', σ.restrOpen _ (hV'.prod hD'), hV', ?_, hD', ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [hσ q₀ hq₀]
    exact hxV'
  · rw [σ.restrOpen_source, inter_eq_right.2 (hVD.trans inter_subset_left)]
  · rw [σ.restrOpen_target]
    refine ⟨σ.map_source hq₀, ?_⟩
    rw [mem_preimage, σ.left_inv hq₀]
    exact ⟨hxV', hxD'⟩
  · intro y hy
    rw [σ.restrOpen_target] at hy
    rw [← σ.right_inv hy.1]
    exact interior_subset (hVD hy.2).2
  · rw [σ.restrOpen_source] at hq
    simpa using hσ q hq.1

end Manifold.IsSubmersionAtOfComplement

namespace PartialDiffeomorph

variable (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n)

/-- **The fiber transport** of a partial diffeomorphism `σ` from `N × F` to `M`, to a point
`b : N`: the map `y ↦ σ (b, (σ.symm y).2)`, which keeps the coordinate in `F` of `σ.symm y` and
replaces its coordinate in `N` by `b`. For a fiber chart of a submersion `f : M → N`
(`Manifold.IsSubmersionAtOfComplement.exists_fiberChart`) it carries the part of each fiber in
the image of `σ` to the fiber over `b`. -/
def fiberTransport (b : N) (y : M) : M :=
  σ (b, (σ.symm y).2)

theorem fiberTransport_def (b : N) (y : M) : σ.fiberTransport b y = σ (b, (σ.symm y).2) :=
  (rfl)

variable {σ} {V : Set N} {D : Set F}

/-- The first coordinate of `σ.symm y` is `f y` when `σ` lies over `N`, that is when
`f (σ q) = q.1` on the source of `σ`. -/
theorem fst_symm_apply {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1) {y : M}
    (hy : y ∈ σ.target) : (σ.symm y).1 = f y := by
  have h := hσ _ (σ.map_target hy)
  rw [σ.right_inv hy] at h
  rw [symm_toPartialEquiv]
  exact h.symm

/-- For `y` in the image of `σ` and `b ∈ V`, the point `(b, (σ.symm y).2)` lies in the source
`V ×ˢ D` of `σ`. -/
theorem mk_snd_symm_mem_source (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : (b, (σ.symm y).2) ∈ σ.source := by
  have := σ.map_target hy
  rw [hs] at this ⊢
  exact ⟨hb, this.2⟩

theorem fiberTransport_mem_target (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : σ.fiberTransport b y ∈ σ.target :=
  σ.map_source (mk_snd_symm_mem_source hs hb hy)

/-- On a point `σ q` of the image of `σ`, the fiber transport to `b` is `σ (b, q.2)`. -/
theorem fiberTransport_apply {b : N} {q : N × F} (hq : q ∈ σ.source) :
    σ.fiberTransport b (σ q) = σ (b, q.2) := by
  rw [fiberTransport_def, symm_toPartialEquiv, σ.left_inv hq]

/-- The fiber transport to `b`, read through `σ`, replaces the coordinate in `N` by `b`. -/
theorem symm_fiberTransport (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : σ.symm (σ.fiberTransport b y) = (b, (σ.symm y).2) :=
  σ.left_inv (mk_snd_symm_mem_source hs hb hy)

/-- The fiber transport to `b` lands in the fiber over `b`. -/
theorem apply_fiberTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M} (hy : y ∈ σ.target) :
    f (σ.fiberTransport b y) = b :=
  hσ _ (mk_snd_symm_mem_source hs hb hy)

/-- **The fiber transport at the base point is the identity**: it fixes each point of the image
of `σ` whose coordinate in `N` is already `b`. -/
theorem fiberTransport_eq_self {b : N} {y : M} (hy : y ∈ σ.target) (hb : (σ.symm y).1 = b) :
    σ.fiberTransport b y = y := by
  rw [fiberTransport_def, ← hb, Prod.mk.eta]
  exact σ.right_inv hy

/-- A point `y` of the image of `σ` over `N` is the transport, to its own base point `f y`, of any
point `y'` with the same coordinate in `F`. -/
theorem eq_fiberTransport_of_snd_symm_eq {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    {y y' : M} (hy : y ∈ σ.target) (h : (σ.symm y').2 = (σ.symm y).2) :
    y = σ.fiberTransport (f y) y' := by
  rw [fiberTransport_def, h, ← fst_symm_apply hσ hy, Prod.mk.eta]
  exact (σ.right_inv hy).symm

/-- Transporting to `b` and then to `b'` is transporting to `b'`. -/
theorem fiberTransport_fiberTransport (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) (b' : N)
    {y : M} (hy : y ∈ σ.target) :
    σ.fiberTransport b' (σ.fiberTransport b y) = σ.fiberTransport b' y := by
  rw [fiberTransport_def, symm_fiberTransport hs hb hy, fiberTransport_def]

/-- **Joint smoothness of the fiber transport**: `(b, y) ↦ σ.fiberTransport b y` is `C^n` on
`V ×ˢ σ.target` when the source of `σ` is `V ×ˢ D`. -/
theorem contMDiffOn_fiberTransport (hs : σ.source = V ×ˢ D) :
    ContMDiffOn (J.prod I) I n (fun p : N × M ↦ σ.fiberTransport p.1 p.2) (V ×ˢ σ.target) := by
  have h₁ : ContMDiffOn (J.prod I) (J.prod 𝓘(𝕜, F)) n (fun p : N × M ↦ (p.1, (σ.symm p.2).2))
      (V ×ˢ σ.target) :=
    contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn
      (σ.symm.contMDiffOn.comp contMDiffOn_snd fun p hp ↦ hp.2))
  exact σ.contMDiffOn.comp h₁ fun p hp ↦ mk_snd_symm_mem_source hs hp.1 hp.2

/-- The fiber transports between the parts of the fibers over `b₀` and over `b` in the image of
`σ` are inverse to each other, when `σ` lies over `N` with source `V ×ˢ D` and `b₀, b ∈ V`. -/
theorem invOn_fiberTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b₀ b : N} (hb₀ : b₀ ∈ V) (hb : b ∈ V) :
    InvOn (σ.fiberTransport b₀) (σ.fiberTransport b) (σ.target ∩ f ⁻¹' {b₀})
      (σ.target ∩ f ⁻¹' {b}) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [fiberTransport_fiberTransport hs hb b₀ hy.1]
    exact fiberTransport_eq_self hy.1 ((fst_symm_apply hσ hy.1).trans hy.2)
  · rw [fiberTransport_fiberTransport hs hb₀ b hy.1]
    exact fiberTransport_eq_self hy.1 ((fst_symm_apply hσ hy.1).trans hy.2)

/-- **The fiber transport between two fibers is a bijection** of the parts of the fibers over `b₀`
and over `b` in the image of `σ`, when `σ` lies over `N` with source `V ×ˢ D` and `b₀, b ∈ V`. -/
theorem bijOn_fiberTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b₀ b : N} (hb₀ : b₀ ∈ V) (hb : b ∈ V) :
    BijOn (σ.fiberTransport b) (σ.target ∩ f ⁻¹' {b₀}) (σ.target ∩ f ⁻¹' {b}) := by
  refine (invOn_fiberTransport hσ hs hb₀ hb).bijOn
    (fun y hy ↦ ⟨fiberTransport_mem_target hs hb hy.1, apply_fiberTransport hσ hs hb hy.1⟩)
    fun y hy ↦ ⟨fiberTransport_mem_target hs hb₀ hy.1, apply_fiberTransport hσ hs hb₀ hy.1⟩

section MFDeriv

variable {f : M → N} {q : N × F}

/-- **The differential of a partial diffeomorphism over `N`.** If `σ` lies over `N` for a map
`f : M → N` that is differentiable at `σ q`, then the differential of `f` sends `dσ v` to the
component `v.1` of `v` in `N`. -/
theorem mfderiv_mfderiv_apply_eq_fst (hσ : ∀ q ∈ σ.source, f (σ q) = q.1) (hn : n ≠ 0)
    (hq : q ∈ σ.source) (hf : MDifferentiableAt I J f (σ q))
    (v : TangentSpace (J.prod 𝓘(𝕜, F)) q) :
    mfderiv I J f (σ q) (mfderiv (J.prod 𝓘(𝕜, F)) I σ q v) = v.1 := by
  have hev : f ∘ σ =ᶠ[𝓝 q] Prod.fst :=
    Filter.eventually_of_mem (σ.open_source.mem_nhds hq) fun q' hq' ↦ hσ q' hq'
  have hcomp := mfderiv_comp q hf (σ.mdifferentiableAt hn hq)
  rw [hev.mfderiv_eq, mfderiv_fst] at hcomp
  exact (congrArg (fun L ↦ L v) hcomp).symm

/-- **Vertical vectors come from the fiber factor.** If `σ` lies over `N` for a map `f : M → N`
that is differentiable at `σ q`, then each vector `u` at `σ q` in the kernel of the differential
of `f` is the image under `dσ` of `(0, (dσ⁻¹ u).2)`. -/
theorem mfderiv_mk_zero_snd_mfderiv_symm (hσ : ∀ q ∈ σ.source, f (σ q) = q.1) (hn : n ≠ 0)
    (hq : q ∈ σ.source) (hf : MDifferentiableAt I J f (σ q)) {u : TangentSpace I (σ q)}
    (hu : mfderiv I J f (σ q) u = 0) :
    mfderiv (J.prod 𝓘(𝕜, F)) I σ q (0, (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u).2) = u := by
  have hinv : mfderiv (J.prod 𝓘(𝕜, F)) I σ q (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u) = u :=
    σ.symm.mfderiv_symm_apply_mfderiv_apply_of_mem_target hn hq u
  have hfst : (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u).1 = 0 := by
    have h := mfderiv_mfderiv_apply_eq_fst hσ hn hq hf
      (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u)
    rw [hinv] at h
    exact h.symm.trans hu
  have he : ((0 : E''), (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u).2) =
      mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u :=
    Prod.ext hfst.symm rfl
  exact (congrArg (mfderiv (J.prod 𝓘(𝕜, F)) I σ q) he).trans hinv

/-- **Vertical vectors are determined by their fiber component.** If `σ` lies over `N` for a map
`f : M → N` that is differentiable at `σ q`, then a vector `u` at `σ q` in the kernel of the
differential of `f` whose image under `dσ⁻¹` has fiber component `0` is itself `0`. -/
theorem eq_zero_of_snd_mfderiv_symm_eq_zero (hσ : ∀ q ∈ σ.source, f (σ q) = q.1) (hn : n ≠ 0)
    (hq : q ∈ σ.source) (hf : MDifferentiableAt I J f (σ q)) {u : TangentSpace I (σ q)}
    (hu : mfderiv I J f (σ q) u = 0)
    (h : (mfderiv I (J.prod 𝓘(𝕜, F)) σ.symm (σ q) u).2 = 0) : u = 0 := by
  rw [← mfderiv_mk_zero_snd_mfderiv_symm hσ hn hq hf hu, h]
  exact map_zero (mfderiv (J.prod 𝓘(𝕜, F)) I σ q)

end MFDeriv

end PartialDiffeomorph

end
