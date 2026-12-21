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
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Local trivializations of the fibres of a submersion

Let `f : M → N` be a `C^n` submersion at `x`, with complement `F` of the model of `N` in the model
of `M`, and with `M` modelled without boundary. In the charts of the submersion `f` reads as the
first projection `E ≃ E'' × F → E''`, so the inverse of the domain chart, applied to the chart of
`N` in the first factor and to the identity of `F` in the second, is a fibre chart: a partial
diffeomorphism `σ` from a box `V ×ˢ D` of `N × F` onto an open neighbourhood of `x` in `M`, with
`f (σ (b, v)) = b` (`Manifold.IsSubmersionAtOfComplement.exists_fibreChart`). Its inverse is
`y ↦ (f y, v)`, with `v` the second coordinate of the domain chart at `y`, so it is smooth, and
`σ` is a diffeomorphism onto its image, not only a smooth open embedding. The maps are those
of the proof of Tau Ceti's
`Manifold.IsSubmersionAtOfComplement.exists_contMDiffOn_uncurry_section`, which builds from the
same charts a smooth family of local sections of `f`, and the computation of `f` in the charts
is Tau Ceti's `Manifold.IsSubmersionAtOfComplement.codChart_extend_apply`.

For such a `σ` and a point `b`, the fibre transport `PartialDiffeomorph.fibreTransport σ b` sends
`y` to `σ (b, (σ.symm y).2)`: it keeps the fibre coordinate of `y` and moves it into the fibre over
`b`. On the image of `σ` it is jointly smooth in `(b, y)`
(`PartialDiffeomorph.contMDiffOn_fibreTransport`), it is the identity on the fibre over `b`
(`PartialDiffeomorph.fibreTransport_eq_self`), and between the parts of two fibres in the image
of `σ` the transports are inverse bijections (`PartialDiffeomorph.bijOn_fibreTransport`,
`PartialDiffeomorph.invOn_fibreTransport`), restrictions of the jointly smooth map.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 E'' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

namespace Manifold.IsSubmersionAtOfComplement

variable {f : M → N} {x : M}

/-- The fibre chart of `exists_fibreChart`, built from the charts `φ` of `M` and `ψ` of `N` and
the splitting `e` in which `f` reads as the first projection, `ψ (f y) = (e (φ y)).1`. -/
private theorem exists_fibreChart_of_charts [I.Boundaryless] {φ : OpenPartialHomeomorph M H}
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
  let σ₀ : N × F → M := fun q ↦ (φ.extend I).symm (e.symm (ψ.extend J q.1, q.2))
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
  let σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n :=
    { toFun := σ₀
      invFun := fun y ↦ (f y, (e (φ.extend I y)).2)
      source := V ×ˢ D
      target := φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))
      map_source' := fun (q : N × F) (hq : q ∈ V ×ˢ D) ↦ ⟨(hσ₀ hq).1, by
        rw [mem_preimage, mem_preimage, (hσ₀ hq).2.1]; exact mk_mem_prod hq.1.2 hq.2⟩
      map_target' := fun (y : M) (hy : y ∈ φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))) ↦
        ⟨⟨hmaps hy.1, by rw [mem_preimage, hf _ hy.1]; exact hy.2.1⟩, hy.2.2⟩
      left_inv' := fun (q : N × F) (hq : q ∈ V ×ˢ D) ↦
        Prod.ext (hσ₀ hq).2.2 (by simp only [(hσ₀ hq).2.1])
      right_inv' := fun (y : M) (hy : y ∈ φ.source ∩ φ.extend I ⁻¹' (e ⁻¹' (U ×ˢ D))) ↦ by
        have hy' : y ∈ (φ.extend I).source := by rw [φ.extend_source]; exact hy.1
        simp only [σ₀, hf _ hy.1, Prod.mk.eta, e.symm_apply_apply, (φ.extend I).left_inv hy']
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
  refine ⟨V, D, σ, ψ.isOpen_extend_preimage hU, ⟨hmaps hx, ?_⟩, hD, rfl,
    ⟨hx, mk_mem_prod hxU hxD⟩, fun q hq ↦ (hσ₀ hq).2.2⟩
  rw [mem_preimage, hf _ hx]
  exact hxU

/-- **Fibre charts of a submersion.** If `f : M → N` is a `C^n` submersion at `x` with complement
`F`, and `M` is modelled without boundary, there are open sets `V ∋ f x` of `N` and `D` of `F` and
a partial diffeomorphism `σ` from `V ×ˢ D` onto an open neighbourhood of `x`, with
`f (σ q) = q.1` for every `q ∈ V ×ˢ D`. -/
theorem exists_fibreChart [I.Boundaryless] (h : IsSubmersionAtOfComplement F I J n f x) :
    ∃ (V : Set N) (D : Set F) (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n),
      IsOpen V ∧ f x ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ x ∈ σ.target ∧
      ∀ q ∈ σ.source, f (σ q) = q.1 :=
  exists_fibreChart_of_charts h.domChart_mem_maximalAtlas h.codChart_mem_maximalAtlas
    h.mem_domChart_source h.mapsto_domChart_source_codChart_source h.contMDiffOn
    fun _ hy ↦ by rw [h.codChart_extend_apply hy, projection_apply]

end Manifold.IsSubmersionAtOfComplement

namespace PartialDiffeomorph

variable (σ : PartialDiffeomorph (J.prod 𝓘(𝕜, F)) I (N × F) M n)

/-- **The fibre transport** of a partial diffeomorphism `σ` from `N × F` to `M`, to a point
`b : N`: the map `y ↦ σ (b, (σ.symm y).2)`, which keeps the coordinate in `F` of `σ.symm y` and
replaces its coordinate in `N` by `b`. For a fibre chart of a submersion `f : M → N`
(`Manifold.IsSubmersionAtOfComplement.exists_fibreChart`) it carries the part of each fibre in
the image of `σ` to the fibre over `b`. -/
def fibreTransport (b : N) (y : M) : M :=
  σ (b, (σ.symm y).2)

theorem fibreTransport_def (b : N) (y : M) : σ.fibreTransport b y = σ (b, (σ.symm y).2) :=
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

theorem fibreTransport_mem_source (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : (b, (σ.symm y).2) ∈ σ.source := by
  have := σ.map_target hy
  rw [hs] at this ⊢
  exact ⟨hb, this.2⟩

theorem fibreTransport_mem_target (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : σ.fibreTransport b y ∈ σ.target :=
  σ.map_source (fibreTransport_mem_source hs hb hy)

/-- The fibre transport to `b`, read through `σ`, replaces the coordinate in `N` by `b`. -/
theorem symm_fibreTransport (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M}
    (hy : y ∈ σ.target) : σ.symm (σ.fibreTransport b y) = (b, (σ.symm y).2) :=
  σ.left_inv (fibreTransport_mem_source hs hb hy)

/-- The fibre transport to `b` lands in the fibre over `b`. -/
theorem apply_fibreTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) {y : M} (hy : y ∈ σ.target) :
    f (σ.fibreTransport b y) = b :=
  hσ _ (fibreTransport_mem_source hs hb hy)

/-- **The fibre transport at the base point is the identity**: it fixes each point of the image
of `σ` whose coordinate in `N` is already `b`. -/
theorem fibreTransport_eq_self {b : N} {y : M} (hy : y ∈ σ.target) (hb : (σ.symm y).1 = b) :
    σ.fibreTransport b y = y := by
  rw [fibreTransport_def, ← hb, Prod.mk.eta]
  exact σ.right_inv hy

/-- Transporting to `b` and then to `b'` is transporting to `b'`. -/
theorem fibreTransport_fibreTransport (hs : σ.source = V ×ˢ D) {b : N} (hb : b ∈ V) (b' : N)
    {y : M} (hy : y ∈ σ.target) :
    σ.fibreTransport b' (σ.fibreTransport b y) = σ.fibreTransport b' y := by
  rw [fibreTransport_def, symm_fibreTransport hs hb hy, fibreTransport_def]

/-- **Joint smoothness of the fibre transport**: `(b, y) ↦ σ.fibreTransport b y` is `C^n` on
`V ×ˢ σ.target` when the source of `σ` is `V ×ˢ D`. -/
theorem contMDiffOn_fibreTransport (hs : σ.source = V ×ˢ D) :
    ContMDiffOn (J.prod I) I n (fun p : N × M ↦ σ.fibreTransport p.1 p.2) (V ×ˢ σ.target) := by
  have h₁ : ContMDiffOn (J.prod I) (J.prod 𝓘(𝕜, F)) n (fun p : N × M ↦ (p.1, (σ.symm p.2).2))
      (V ×ˢ σ.target) :=
    contMDiffOn_fst.prodMk (contMDiff_snd.comp_contMDiffOn
      (σ.symm.contMDiffOn.comp contMDiffOn_snd fun p hp ↦ hp.2))
  exact σ.contMDiffOn.comp h₁ fun p hp ↦ fibreTransport_mem_source hs hp.1 hp.2

/-- The fibre transports between the parts of the fibres over `b₀` and over `b` in the image of
`σ` are inverse to each other, when `σ` lies over `N` with source `V ×ˢ D` and `b₀, b ∈ V`. -/
theorem invOn_fibreTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b₀ b : N} (hb₀ : b₀ ∈ V) (hb : b ∈ V) :
    InvOn (σ.fibreTransport b₀) (σ.fibreTransport b) (σ.target ∩ f ⁻¹' {b₀})
      (σ.target ∩ f ⁻¹' {b}) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [fibreTransport_fibreTransport hs hb b₀ hy.1]
    exact fibreTransport_eq_self hy.1 ((fst_symm_apply hσ hy.1).trans hy.2)
  · rw [fibreTransport_fibreTransport hs hb₀ b hy.1]
    exact fibreTransport_eq_self hy.1 ((fst_symm_apply hσ hy.1).trans hy.2)

/-- **The fibre transport between two fibres is a bijection** of the parts of the fibres over `b₀`
and over `b` in the image of `σ`, when `σ` lies over `N` with source `V ×ˢ D` and `b₀, b ∈ V`. -/
theorem bijOn_fibreTransport {f : M → N} (hσ : ∀ q ∈ σ.source, f (σ q) = q.1)
    (hs : σ.source = V ×ˢ D) {b₀ b : N} (hb₀ : b₀ ∈ V) (hb : b ∈ V) :
    BijOn (σ.fibreTransport b) (σ.target ∩ f ⁻¹' {b₀}) (σ.target ∩ f ⁻¹' {b}) := by
  refine (invOn_fibreTransport hσ hs hb₀ hb).bijOn
    (fun y hy ↦ ⟨fibreTransport_mem_target hs hb hy.1, apply_fibreTransport hσ hs hb hy.1⟩)
    fun y hy ↦ ⟨fibreTransport_mem_target hs hb₀ hy.1, apply_fibreTransport hσ hs hb₀ hy.1⟩

end PartialDiffeomorph

end
