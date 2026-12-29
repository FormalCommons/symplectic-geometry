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

/-!
# The regluing with an extra point is open onto the fibre away from the nodes that stay

The regluing with an extra point `TreeCurve.reglueMove` sends a point `w` of the plumbed domain
`TreeCurve.regluePlumbedDomain` of a component `v` to a point of the universal curve
`Moduli (Option (K ⊕ M))` over the regluing `TreeCurve.reglueBase`
(`TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`). This file shows that,
for `((σ, τ), x)` near `((0, 0), x₀)`, it is open onto that fibre at every `w ≠ 0` at no node that
stays: the image of a neighbourhood of `w` in the plumbed domain is a neighbourhood of the image of
`w` within the fibre (`TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`). This is one half of
the argument that the image of the plumbed domain is open in the fibre.

The proof reads the regluing in the product chart `fibreCoordChart h t` of the universal curve off
the node locus (`Smooth/UniversalCurve.lean`), whose source contains `reglueMove v w`, since that
point is off the node locus
(`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`). Move `w`
along a complex line `s ↦ w + s • u` with `u` not proportional to `w`. For `s` near `0`, the base
coordinate of the chart is the constant `reglueBase`, and its fibre coordinate `f s` is the affine
reading of the cross ratio `TreeCurve.reglueMoveCrossRatios` at the quadruple of the chart
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`), which is analytic in
`s` (`TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios`). By the open mapping theorem
(`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`), either `f` is constant near `0`, or it
maps neighbourhoods of `0` onto neighbourhoods of `f 0`. In the first case two points `w` and
`w + s • u` of one component with `s ≠ 0`, which are not proportional, have the same regluing; by
`TreeCurve.eventually_reglueMove_eq_iff_exists_regluePlumbingRel` they are then related by the
plumbing at a branch from `v` to `v`, which a tree does not have. In the second case, a point of
the fibre near `reglueMove v w` is in the source of the chart, its fibre coordinate is `f s` for
some small `s`, and since it has the base coordinate `reglueBase` too, it is the regluing at
`w + s • u`.

## Main results

* `TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`: near `((0, 0), x₀)`, the regluing with
  an extra point maps neighbourhoods of a nonzero point of the plumbed domain at no node that stays
  onto neighbourhoods of its image within the fibre over `reglueBase`.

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

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)

/-- Step of `TreeCurve.eventually_reglueMove_image_mem_nhdsWithin`, for fixed `(σ, τ, x)` at which
the regluing with an extra point has the cross ratios `reglueMoveCrossRatios` and lies over
`reglueBase` at the nonzero points of the plumbed domain of `v` at no node that stays, lies off the
node locus at `w`, and takes different values at `w` and at every nonzero point of that plumbed
domain not proportional to `w`. -/
private theorem reglueMove_image_mem_nhdsWithin_of_forall (h : 3 ≤ Fintype.card (K ⊕ M))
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
    {N : Set (Fin 2 → ℂ)} (hN : N ∈ 𝓝 w) :
    C.reglueMove hC y Z σ τ x v '' (N ∩ C.regluePlumbedDomain Z σ τ v) ∈
      𝓝[proj h ⁻¹' {C.reglueBase hC y Z σ τ x}] (C.reglueMove hC y Z σ τ x v w) := by
  set R := C.reglueMove hC y Z σ τ x v
  set B := C.reglueBase hC y Z σ τ x
  obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
  set G := C.reglueMoveCrossRatios hz y Z σ τ x
  obtain ⟨t, ht⟩ := exists_mem_fibreCoordChart_source h hoff
  set φ := fibreCoordChart h t
  -- A direction `u` not proportional to `w`, and the line `γ` through `w` in that direction.
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → ℂ, (of ![w, u]).det ≠ 0 := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 ↦ hw (funext fun i ↦ by fin_cases i <;> assumption)
      exact ⟨![1, 0], by simpa [det_fin_two, h0] using h1⟩
    · exact ⟨![0, 1], by simpa [det_fin_two] using h0⟩
  set γ : ℂ → Fin 2 → ℂ := fun s ↦ w + s • u
  have hγ0 : γ 0 = w := by simp [γ]
  have hγ : Tendsto γ (𝓝 0) (𝓝 w) := hγ0 ▸ (by fun_prop : Continuous γ).tendsto 0
  have hdet (s : ℂ) : (of ![w, γ s]).det = s * (of ![w, u]).det := by
    simp only [γ, det_fin_two, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  -- Near `0`, the line stays in `N`, in the plumbed domain, off `0` and off the nodes that stay.
  have hgood : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ N ∧ γ s ∈ C.regluePlumbedDomain Z σ τ v ∧ γ s ≠ 0 ∧
      ¬ C.IsAtStayingNode Z σ τ v (γ s) :=
    hγ.eventually (inter_mem hN <| inter_mem ((C.isOpen_regluePlumbedDomain Z σ τ v).mem_nhds hwP)
      <| inter_mem (eventually_ne_nhds hw)
        ((C.isOpen_setOf_not_isAtStayingNode Z σ τ v).mem_nhds hn))
  have hprojE : ∀ᶠ s in 𝓝 (0 : ℂ), proj h (R (γ s)) = B :=
    hgood.mono fun s hs ↦ hproj _ hs.2.2.1 hs.2.1 hs.2.2.2
  have hcoeE : ∀ᶠ s in 𝓝 (0 : ℂ),
      (R (γ s) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) = G (γ s) :=
    hgood.mono fun s hs ↦ hcoe _ hs.2.2.1 hs.2.1 hs.2.2.2 z hz
  -- The value at the quadruple of the chart is finite at `w` and continuous along the line.
  have hfin : G w t.snocNone ≠ OnePoint.infty := by
    have h1 := ((mem_fibreCoordChart_source_iff h t).1 ht).2
    rwa [hcoe w hw hwP hn z hz] at h1
  have hGc : ContinuousAt (fun s ↦ G (γ s) t.snocNone) 0 :=
    ContinuousAt.comp_of_eq (g := fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 t.snocNone)
      (C.continuousAt_reglueMoveCrossRatios_of_ne_infty y hz σ τ hfin)
      (by fun_prop : Continuous fun s : ℂ ↦ (x, γ s)).continuousAt (by rw [hγ0])
  have hRc : ContinuousAt (fun s ↦ (R (γ s) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ)
      t.snocNone) 0 :=
    hGc.congr (hcoeE.mono fun s hs ↦ (congrFun hs _).symm)
  -- Near `0`, the regluing along the line stays in the source of the chart.
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℂ), R (γ s) ∈ φ.source := by
    have hpc : ContinuousAt (fun s ↦ proj h (R (γ s))) 0 :=
      continuousAt_const.congr (hprojE.mono fun s hs ↦ hs.symm)
    have hu0 : R (γ 0) ∈ uniqueCoordLocus t := by
      rw [hγ0]
      exact ((mem_fibreCoordChart_source_iff h t).1 ht).1
    have hU := eventually_mem_uniqueCoordLocus_of_continuousWithinAt t h
      (f := fun s ↦ R (γ s)) (s := univ) (x := 0) hu0
      hpc.continuousWithinAt hRc.continuousWithinAt
    rw [nhdsWithin_univ] at hU
    have hne : (R (γ 0) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) t.snocNone ≠
        OnePoint.infty := by
      rw [hγ0]
      exact ((mem_fibreCoordChart_source_iff h t).1 ht).2
    filter_upwards [hU, hRc.eventually_ne hne] with s h1 h2
    exact (mem_fibreCoordChart_source_iff h t).2 ⟨h1, h2⟩
  -- The fibre coordinate `f` along the line is analytic at `0`.
  set f : ℂ → ℂ := fun s ↦ OnePoint.affineChart (G (γ s) t.snocNone)
  have hf : AnalyticAt ℂ f 0 := by
    have hA := C.contDiffAt_affineChart_reglueMoveCrossRatios (𝕜 := ℂ) (n := ω) y hz σ τ
      t.snocNone hfin
    rw [← hγ0] at hA
    exact (ContDiffAt.comp (g := fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        OnePoint.affineChart (C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 t.snocNone)) 0 hA
      (by fun_prop : ContDiff ℂ ω fun s : ℂ ↦ (x, γ s)).contDiffAt).analyticAt
  -- The set of `s` at which all of the above holds, and the chart reads `(B, f s)`.
  have hS : ∀ᶠ s in 𝓝 (0 : ℂ), (γ s ∈ N ∧ γ s ∈ C.regluePlumbedDomain Z σ τ v ∧ γ s ≠ 0) ∧
      R (γ s) ∈ φ.source ∧ φ (R (γ s)) = (B, f s) := by
    filter_upwards [hgood, hsrc, hprojE, hcoeE] with s hs hs' hp hc
    refine ⟨⟨hs.1, hs.2.1, hs.2.2.1⟩, hs', ?_⟩
    rw [fibreCoordChart_apply, hp, hc]
  have h0S := hS.self_of_nhds
  rw [hγ0] at h0S
  rcases hf.eventually_constant_or_nhds_le_map_nhds with hc | hopen
  · -- `f` is not constant near `0`: otherwise `w` and a point `γ s` have the same regluing.
    exfalso
    obtain ⟨s, ⟨hfs, hsS⟩, hs0⟩ :=
      (((hc.and hS).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
        (f := 𝓝[≠] (0 : ℂ))
    refine hrel (γ s) hsS.1.2.2 hsS.1.2.1 (by rw [hdet]; exact mul_ne_zero hs0 hu) ?_
    refine φ.injOn h0S.2.1 hsS.2.1 ?_
    rw [h0S.2.2, hsS.2.2, hfs]
  · -- `f` maps neighbourhoods of `0` onto neighbourhoods of `f 0`.
    have hU : f '' {s | (γ s ∈ N ∧ γ s ∈ C.regluePlumbedDomain Z σ τ v ∧ γ s ≠ 0) ∧
        R (γ s) ∈ φ.source ∧ φ (R (γ s)) = (B, f s)} ∈ 𝓝 (f 0) :=
      hopen (image_mem_map hS)
    have hm : (φ (R w)).2 = f 0 := by rw [h0S.2.2]
    have h2 : Tendsto (fun y ↦ (φ y).2) (𝓝 (R w)) (𝓝 (f 0)) :=
      hm ▸ (continuous_snd.continuousAt.comp (φ.continuousAt ht))
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds ht), nhdsWithin_le_nhds (h2 hU),
      self_mem_nhdsWithin] with y hy hyU hyB
    obtain ⟨s, hsS, hfs⟩ := hyU
    refine ⟨γ s, ⟨hsS.1.1, hsS.1.2.1⟩, φ.injOn hsS.2.1 hy ?_⟩
    rw [hsS.2.2, hfs]
    exact Prod.ext ((fst_fibreCoordChart h t y).trans hyB).symm rfl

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
  have hsep := hD.branchCoordsSeparated
  filter_upwards [C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hsep,
    C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ h hC hdet hyC hsep,
    C.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hsep,
    C.eventually_reglueMove_eq_iff_exists_regluePlumbingRel y hy hZ hC hdet hyC hD]
    with p hc hp ho hr v w hw hwP hn N hN
  refine C.reglueMove_image_mem_nhdsWithin_of_forall y h (hc v) (hp v) (ho v w hw hwP hn)
    (fun w' hw' hwP' hd heq ↦ ?_) hw hwP hn hN
  -- A branch from `v` to `v` would be a loop of the tree.
  obtain ⟨e, he, he', -⟩ := (hr v v w w' hwP hwP' hw hw' (.inr hd)).1 heq
  exact C.isTree.isAcyclic.src_ne_tgt e (he.trans he'.symm)

end TreeCurve

end SymplecticGeometry.StableCurve

end
