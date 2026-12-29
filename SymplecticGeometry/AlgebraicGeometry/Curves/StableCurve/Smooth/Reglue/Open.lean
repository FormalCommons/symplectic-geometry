/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Converse
import Mathlib.Analysis.Complex.OpenMapping
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffNodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Smooth
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The regluing with an extra point is open onto the fibre away from the nodes that stay

The regluing with an extra point `TreeCurve.reglueMove` sends a point `w` of the plumbed domain
`TreeCurve.regluePlumbedDomain` of a component `v` to a point of the universal curve
`Moduli (Option (K ⊕ M))` over the regluing `TreeCurve.reglueBase`
(`TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`). This file shows that,
for `((σ, τ), x)` near `((0, 0), x₀)`, it is open onto that fibre at every `w ≠ 0` at no node that
stays: the image of a neighbourhood of `w` in the plumbed domain is a neighbourhood of the image of
`w` within the fibre (`TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`). It proves this along
any complex line `s ↦ w + s • u` with `u` not proportional to `w`: the image of a neighbourhood of
`0` in `ℂ` is already a neighbourhood of the image of `w` within the fibre
(`TreeCurve.eventually_reglueMove_line_image_mem_nhdsWithin`), and the first statement follows.
This is one half of the argument that the image of the plumbed domain is open in the fibre.

The open half is a fact about the product chart `fibreCoordChart h t` of the universal curve off
the node locus (`Smooth/UniversalCurve/Basic.lean`) alone
(`image_mem_nhdsWithin_of_analyticAt_fibreCoordChart`): a map `g` from a complex normed space
that stays in the source of the chart near `z₀`, lies over one point `B` there, has an analytic
fibre coordinate and is not constant near `z₀` sends neighbourhoods of `z₀` onto neighbourhoods
of `g z₀` within the fibre over `B`. By the open mapping theorem
(`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`), the fibre coordinate is either constant
near `z₀`, and then so is `g`, since the chart is injective, or it maps neighbourhoods of `z₀`
onto neighbourhoods of its value; a point of the fibre near `g z₀` is then in the source of the
chart, and its fibre coordinate is that of some `g z`, so it is `g z`.

For the regluing, the source of the chart for some `t` contains `reglueMove v w`, since that
point is off the node locus
(`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`). Move `w`
along a complex line `s ↦ w + s • u` with `u` not proportional to `w`
(`Matrix.exists_det_ne_zero_of_ne_zero`). For `s` near `0`, the regluing stays in the source of
the chart (`eventually_mem_fibreCoordChart_source_of_continuousWithinAt`), lies over
`reglueBase`, and its fibre coordinate is the affine reading of the cross ratio
`TreeCurve.reglueMoveCrossRatios` at the quadruple of the chart
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`), which is analytic in
`s` (`TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios`). It is not constant near `0`:
otherwise two points `w` and `w + s • u` of one component with `s ≠ 0`, which are not
proportional, would have the same regluing, and by
`TreeCurve.eventually_reglueMove_eq_iff_exists_regluePlumbingRel` they would be related by the
plumbing at a branch from `v` to `v`, which a tree does not have.

## Main results

* `image_mem_nhdsWithin_of_analyticAt_fibreCoordChart`, in the namespace
  `SymplecticGeometry.StableCurve`: a nonconstant map with analytic fibre coordinate into the
  source of a product chart, over one point, is open onto that fibre.
* `TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`: near `((0, 0), x₀)`, the regluing with
  an extra point maps neighbourhoods of a nonzero point of the plumbed domain at no node that stays
  onto neighbourhoods of its image within the fibre over `reglueBase`.
* `TreeCurve.eventually_reglueMove_line_image_mem_nhdsWithin`: the same along a complex line
  through that point in a direction not proportional to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix ContDiff

namespace SymplecticGeometry.StableCurve

/-- **An analytic family in the source of a product chart is open onto its fibre.** Let `g` map
a neighbourhood of `z₀` in a complex normed space `E` into the source of `fibreCoordChart h t`,
over one point `B` of `Moduli L`, with an analytic fibre coordinate, and let `g` not be constant
near `z₀`. Then `g` maps every neighbourhood of `z₀` onto a neighbourhood of `g z₀` within the
fibre of `proj h` over `B`. -/
theorem image_mem_nhdsWithin_of_analyticAt_fibreCoordChart {L : Type*} [Fintype L]
    (h : 3 ≤ Fintype.card L) (t : Fin 3 ↪ L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : E → Moduli (Option L)} {z₀ : E} {B : Moduli L}
    (hsrc : ∀ᶠ z in 𝓝 z₀, g z ∈ (fibreCoordChart h t).source)
    (hproj : ∀ᶠ z in 𝓝 z₀, proj h (g z) = B)
    (hf : AnalyticAt ℂ (fun z ↦ (fibreCoordChart h t (g z)).2) z₀)
    (hc : ¬ ∀ᶠ z in 𝓝 z₀, g z = g z₀) {U : Set E} (hU : U ∈ 𝓝 z₀) :
    g '' U ∈ 𝓝[proj h ⁻¹' {B}] (g z₀) := by
  set φ := fibreCoordChart h t
  have hS := hsrc.and hproj
  have h0 := hS.self_of_nhds
  -- Two points of the source over `B` with the same fibre coordinate are equal.
  have hinj {y y' : Moduli (Option L)} (hy : y ∈ φ.source) (hy' : y' ∈ φ.source)
      (hB : proj h y = proj h y') (h2 : (φ y).2 = (φ y').2) : y = y' :=
    φ.injOn hy hy' (Prod.ext (by rw [fst_fibreCoordChart, fst_fibreCoordChart, hB]) h2)
  rcases hf.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · refine absurd ?_ hc
    filter_upwards [hS, hconst] with z hz hfz
    exact hinj hz.1 h0.1 (hz.2.trans h0.2.symm) hfz
  · have hV := hopen (image_mem_map (inter_mem hU hS))
    have h2 : Tendsto (fun y ↦ (φ y).2) (𝓝 (g z₀)) (𝓝 (φ (g z₀)).2) :=
      continuous_snd.continuousAt.comp (φ.continuousAt h0.1)
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds h0.1), nhdsWithin_le_nhds (h2 hV),
      self_mem_nhdsWithin] with y hy hyV hyB
    obtain ⟨z, ⟨hzU, hz⟩, hfz⟩ := hyV
    exact ⟨z, hzU, hinj hz.1 hy (hz.2.trans (mem_singleton_iff.1 (mem_preimage.1 hyB)).symm) hfz⟩

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)

/-- Step of `TreeCurve.eventually_reglueMove_line_image_mem_nhdsWithin`: along an analytic curve `γ`
in `ℂ²` on which, near `0`, the regluing with an extra point has the cross ratios
`reglueMoveCrossRatios` and lies over one point `B`, it stays near `0` in the source of a product
chart that contains its value at `γ 0`, with an analytic fibre coordinate. -/
private theorem eventually_mem_source_and_analyticAt_reglueMove (h : 3 ≤ Fintype.card (K ⊕ M))
    {hC : C.IsStable} {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {B : Moduli (K ⊕ M)}
    {t : Fin 3 ↪ K ⊕ M} {γ : ℂ → Fin 2 → ℂ} (hγ : ContDiff ℂ ω γ)
    (ht : C.reglueMove hC y Z σ τ x v (γ 0) ∈ (fibreCoordChart h t).source)
    (hprojE : ∀ᶠ s in 𝓝 (0 : ℂ), proj h (C.reglueMove hC y Z σ τ x v (γ s)) = B)
    (hcoeE : ∀ᶠ s in 𝓝 (0 : ℂ),
      (C.reglueMove hC y Z σ τ x v (γ s) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
        C.reglueMoveCrossRatios hz y Z σ τ x (γ s)) :
    (∀ᶠ s in 𝓝 (0 : ℂ), C.reglueMove hC y Z σ τ x v (γ s) ∈ (fibreCoordChart h t).source) ∧
      AnalyticAt ℂ (fun s ↦ (fibreCoordChart h t (C.reglueMove hC y Z σ τ x v (γ s))).2) 0 := by
  set R := C.reglueMove hC y Z σ τ x v
  set G := C.reglueMoveCrossRatios hz y Z σ τ x
  -- The value at the quadruple of the chart is finite at `γ 0` and continuous along `γ`.
  have hfin : G (γ 0) t.snocNone ≠ OnePoint.infty := by
    rw [← hcoeE.self_of_nhds]
    exact ((mem_fibreCoordChart_source_iff h t).1 ht).2
  have hxγ : ContDiff ℂ ω fun s : ℂ ↦ (x, γ s) := contDiff_const.prodMk hγ
  have hRc : ContinuousAt (fun s ↦ (R (γ s) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ)
      t.snocNone) 0 :=
    (ContinuousAt.comp_of_eq (g := fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 t.snocNone)
      (C.continuousAt_reglueMoveCrossRatios_of_ne_infty y hz σ τ hfin)
      hxγ.continuous.continuousAt rfl).congr (hcoeE.mono fun s hs ↦ (congrFun hs _).symm)
  refine ⟨?_, ?_⟩
  · have hU := eventually_mem_fibreCoordChart_source_of_continuousWithinAt h t
      (f := fun s ↦ R (γ s)) (s := univ) (x := 0) ht
      (continuousAt_const.congr (hprojE.mono fun s hs ↦ hs.symm)).continuousWithinAt
      hRc.continuousWithinAt
    rwa [nhdsWithin_univ] at hU
  · -- The fibre coordinate is the affine reading of `G` along `γ`.
    refine (ContDiffAt.comp (g := fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        OnePoint.affineChart (C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 t.snocNone)) 0
      (C.contDiffAt_affineChart_reglueMoveCrossRatios (𝕜 := ℂ) (n := ω) y hz σ τ t.snocNone hfin)
      hxγ.contDiffAt).analyticAt.congr ?_
    filter_upwards [hcoeE] with s hs
    rw [fibreCoordChart_apply, hs]
    rfl

/-- Step of `TreeCurve.eventually_reglueMove_line_image_mem_nhdsWithin`, for fixed `(σ, τ, x)` at
which the regluing with an extra point has the cross ratios `reglueMoveCrossRatios` and lies over
`reglueBase` at the nonzero points of the plumbed domain of `v` at no node that stays, lies off the
node locus at `w`, and takes different values at `w` and at every nonzero point of that plumbed
domain not proportional to `w`. -/
private theorem reglueMove_line_image_mem_nhdsWithin_of_forall (h : 3 ≤ Fintype.card (K ⊕ M))
    {hC : C.IsStable} {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ}
    {v : C.V} {w : Fin 2 → ℂ}
    (hcoe : ∀ w' : Fin 2 → ℂ, w' ≠ 0 → w' ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w' → ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
        (C.reglueMove hC y Z σ τ x v w' : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
          C.reglueMoveCrossRatios hz y Z σ τ x w')
    (hproj : ∀ w' : Fin 2 → ℂ, w' ≠ 0 → w' ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w' →
        proj h (C.reglueMove hC y Z σ τ x v w') = C.reglueBase hC y Z σ τ x)
    (hoff : C.reglueMove hC y Z σ τ x v w ∉ nodeLocus (K ⊕ M))
    (hrel : ∀ w' : Fin 2 → ℂ, w' ≠ 0 → w' ∈ C.regluePlumbedDomain Z σ τ v →
      (of ![w, w']).det ≠ 0 → C.reglueMove hC y Z σ τ x v w ≠ C.reglueMove hC y Z σ τ x v w')
    (hw : w ≠ 0) (hwP : w ∈ C.regluePlumbedDomain Z σ τ v) (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    {u : Fin 2 → ℂ} (hu : (of ![w, u]).det ≠ 0) {N : Set ℂ} (hN : N ∈ 𝓝 0) :
    (fun s : ℂ ↦ C.reglueMove hC y Z σ τ x v (w + s • u)) ''
        {s ∈ N | w + s • u ∈ C.regluePlumbedDomain Z σ τ v} ∈
      𝓝[proj h ⁻¹' {C.reglueBase hC y Z σ τ x}] (C.reglueMove hC y Z σ τ x v w) := by
  set R := C.reglueMove hC y Z σ τ x v
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
  obtain ⟨t, ht⟩ := exists_mem_fibreCoordChart_source h hoff
  -- The line `γ` through `w` in the direction `u`.
  set γ : ℂ → Fin 2 → ℂ := fun s ↦ w + s • u
  have hγ0 : γ 0 = w := by simp [γ]
  have hγ : Tendsto γ (𝓝 0) (𝓝 w) := hγ0 ▸ (by fun_prop : Continuous γ).tendsto 0
  have hdet (s : ℂ) : (of ![w, γ s]).det = s * (of ![w, u]).det := by
    simp only [γ, det_fin_two, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  -- Near `0`, `s` is in `N`, and the line stays in the plumbed domain, off `0` and off the nodes
  -- that stay.
  have hgood : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ N ∧ γ s ∈ C.regluePlumbedDomain Z σ τ v ∧ γ s ≠ 0 ∧
      ¬ C.IsAtStayingNode Z σ τ v (γ s) :=
    (eventually_mem_set.2 hN).and <| hγ.eventually
      (inter_mem ((C.isOpen_regluePlumbedDomain Z σ τ v).mem_nhds hwP) <|
        inter_mem (eventually_ne_nhds hw)
        ((C.isOpen_setOf_not_isAtStayingNode Z σ τ v).mem_nhds hn))
  have hprojE : ∀ᶠ s in 𝓝 (0 : ℂ), proj h (R (γ s)) = C.reglueBase hC y Z σ τ x :=
    hgood.mono fun s hs ↦ hproj _ hs.2.2.1 hs.2.1 hs.2.2.2
  have hcoeE : ∀ᶠ s in 𝓝 (0 : ℂ),
      (R (γ s) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
        C.reglueMoveCrossRatios hz y Z σ τ x (γ s) :=
    hgood.mono fun s hs ↦ hcoe _ hs.2.2.1 hs.2.1 hs.2.2.2 z hz
  -- Near `0`, the regluing along the line stays in the source of the chart, with an analytic
  -- fibre coordinate.
  obtain ⟨hsrc, hf⟩ := C.eventually_mem_source_and_analyticAt_reglueMove y h hz
    (by fun_prop : ContDiff ℂ ω γ) (by rwa [hγ0]) hprojE hcoeE
  -- The regluing is not constant along the line: `w` and `γ s` with `s ≠ 0` are not proportional.
  have hc : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), R (γ s) = R (γ 0) := fun hconst ↦ by
    obtain ⟨s, ⟨hs, hgs⟩, hs0⟩ := (((hconst.and hgood).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℂ))
    refine hrel (γ s) hgs.2.2.1 hgs.2.1 (by rw [hdet]; exact mul_ne_zero hs0 hu) ?_
    rw [hs, hγ0]
  have hmem := image_mem_nhdsWithin_of_analyticAt_fibreCoordChart h t hsrc hprojE hf hc
    (hgood.mono fun s hs ↦ (⟨hs.1, hs.2.1⟩ : s ∈ {s ∈ N | γ s ∈ C.regluePlumbedDomain Z σ τ v}))
  rwa [hγ0] at hmem

/-- **The regluing with an extra point is open onto the fibre along a complex line away from the
nodes that stay.** Under the hypotheses of `TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`,
for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v`,
every `w ≠ 0` in the plumbed domain of `(σ, τ)` on `v` at no node that stays, every direction `u`
not proportional to `w` (`(Matrix.of ![w, u]).det ≠ 0`) and every neighbourhood `N` of `0` in
`ℂ`, the image of the parameters `s ∈ N` with `w + s • u` in the plumbed domain under
`s ↦ C.reglueMove hC y Z σ τ x v (w + s • u)` is a neighbourhood of
`C.reglueMove hC y Z σ τ x v w` within the fibre of `proj h` over `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_reglueMove_line_image_mem_nhdsWithin
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
    (h : 3 ≤ Fintype.card (K ⊕ M)) (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w → ∀ u : Fin 2 → ℂ, (of ![w, u]).det ≠ 0 →
        ∀ N ∈ 𝓝 (0 : ℂ),
        (fun s : ℂ ↦ C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (w + s • u)) ''
            {s ∈ N | w + s • u ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v} ∈
          𝓝[proj h ⁻¹' {C.reglueBase hC y Z p.1.1 p.1.2 p.2}]
            (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) := by
  have hsep := hD.branchCoordsSeparated
  filter_upwards [C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hsep,
    C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ h hC hdet hyC hsep,
    C.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hsep,
    C.eventually_reglueMove_eq_iff_exists_regluePlumbingRel y hy hZ hC hdet hyC hD]
    with p hc hp ho hr v w hw hwP hn u hu N hN
  refine C.reglueMove_line_image_mem_nhdsWithin_of_forall y h (hc v) (hp v) (ho v w hw hwP hn)
    (fun w' hw' hwP' hd heq ↦ ?_) hw hwP hn hu hN
  -- A branch from `v` to `v` would be a loop of the tree.
  obtain ⟨e, he, he', -⟩ := (hr v v w w' hwP hwP' hw hw' (.inr hd)).1 heq
  exact C.isTree.isAcyclic.src_ne_tgt e (he.trans he'.symm)

/-- **The regluing with an extra point is open onto the fibre away from the nodes that stay.** Let
`C` be stable, let every `Z e` be invertible, and let `y` be homogeneous coordinates of the actual
special points of `C` (`hyC`) such that two special points of one component with dependent
coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of radius `2` in
the coordinates `Z e` be pairwise disjoint on each component and miss its marks
(`TreeCurve.RadiusTwoDiscs`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v`, every `w ≠ 0` in the plumbed domain of `(σ, τ)`
on `v` at no node that stays, and every neighbourhood `N` of `w`, the image of
`N ∩ C.regluePlumbedDomain Z σ τ v` under `C.reglueMove hC y Z σ τ x v` is a neighbourhood of
`C.reglueMove hC y Z σ τ x v w` within the fibre of `proj h` over `C.reglueBase hC y Z σ τ x`. -/
theorem eventually_reglueMove_image_mem_nhdsWithin
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
    (h : 3 ≤ Fintype.card (K ⊕ M)) (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w → ∀ N ∈ 𝓝 w,
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v '' (N ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v) ∈
          𝓝[proj h ⁻¹' {C.reglueBase hC y Z p.1.1 p.1.2 p.2}]
            (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) := by
  filter_upwards [C.eventually_reglueMove_line_image_mem_nhdsWithin y hy hZ h hC hdet hyC hD]
    with p hp v w hw hwP hn N hN
  -- Move along a line through `w` in a direction `u` not proportional to `w`.
  obtain ⟨u, hu⟩ := exists_det_ne_zero_of_ne_zero hw
  have hγ : Tendsto (fun s : ℂ ↦ w + s • u) (𝓝 0) (𝓝 w) := by
    simpa using ((by fun_prop : Continuous fun s : ℂ ↦ w + s • u).tendsto 0)
  refine mem_of_superset (hp v w hw hwP hn u hu _ (hγ hN)) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, hs, rfl⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
