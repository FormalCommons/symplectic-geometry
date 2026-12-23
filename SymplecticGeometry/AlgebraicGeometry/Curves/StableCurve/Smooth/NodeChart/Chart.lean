/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodeChart
import SymplecticGeometry.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# The node charts of the universal curve

This file proves that the universal curve `Moduli (Option L)` has a node chart, in the sense of
`IsNodeChart` of `StableMap/NodeChart.lean`, at every point of the node locus `nodeLocus L`, in
the form that `NodalCurveFamily.exists_nodeChart` asks for. The chart is made of the base point
and the two node coordinates `l.nodeCoordFst f`, `l.nodeCoordSnd f` of
`Smooth/NodeChart/Basic.lean`, rescaled by a constant.

Let `x₀` be the point of the universal curve over the class of a stable tree `C` given by the node
of a flag `f`, and `z`, `w` the values in `ℂ` of the node coordinates. Near `x₀` a point is
determined by its base point and its node coordinates, so on an open neighbourhood of
`x₀` the map `y ↦ (proj y, z y, w y)` is an embedding
(`TreeCurve.ChartLabels.exists_isOpen_mem_isEmbedding_domRestrict_proj_nodeCoords`, by
`ContinuousOn.exists_isOpen_isEmbedding_domRestrict`).

Choose a closed neighbourhood `K` of `x₀` inside it, on which the node coordinates are
finite, smooth and fibrewise complex linear off the nodes, vanish together exactly at the nodes,
and which no section of a mark over base points near that of `x₀` meets
(`StableCurve.eventually_forall_markSection_ne` of `NodeLocus.lean`). Then pick `ε > 0` and an open
set `V` of the base such that every point `(b, z, w)` of the model `z w = t_f b`, with `b ∈ V`,
`‖z‖ < ε` and `‖w‖ < ε`, is the base point and the pair of node coordinates of a point of the
interior of `K`. Rescaling by `ε`, the map `φ y = (proj y, ε⁻¹ z y, ε⁻¹ w y)` sends the points of
the interior of `K` over `V` with `‖z‖ < ε` and `‖w‖ < ε` onto `nodeModel V (ε⁻² t_f)`
(`TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`). As every point of the node locus is
the node of a flag of a stable tree of its base point, this gives a node chart at every point of
`nodeLocus L` (`StableCurve.exists_isNodeChart_of_mem_nodeLocus`).

This is the local model of a node used by Robbin–Salamon [RobbinSalamon2006] in the proof of their
Theorem 5.6, for the cross-ratio coordinates of McDuff–Salamon [McDuffSalamon2012], Appendix D.

## Main results

* `TreeCurve.ChartLabels.exists_isOpen_mem_isEmbedding_domRestrict_proj_nodeCoords`: on an open
  neighbourhood of the node, the base point and the node coordinates are an embedding.
* `SymplecticGeometry.StableCurve.TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`: the
  rescaled node coordinates form a node chart of the universal curve at the node, onto the model
  `z w = ε⁻² t_f`, whose domain meets no section of a mark over its base.
* `SymplecticGeometry.StableCurve.exists_isNodeChart_of_mem_nodeLocus`: the universal curve has a
  node chart at every point of the node locus, whose domain meets no section of a mark over its
  base.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], proof of Theorem 5.6.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

namespace ChartLabels

open Filter OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} (l : C.ChartLabels) (f : C.Flag) [Fintype L]

/-- **Near the node, the base point and the node coordinates are an embedding.** Let `x₀` be the
point of the universal curve over the class of `C` given by the node of `f`. On some open
neighbourhood `W` of `x₀`, the map `y ↦ (proj y, l.nodeCoordFst f y, l.nodeCoordSnd f y)` is a
topological embedding. -/
theorem exists_isOpen_mem_isEmbedding_domRestrict_proj_nodeCoords [DecidableEq L]
    (hC : C.IsStable) (h : 3 ≤ Fintype.card L) :
    ∃ W : Set (Moduli (Option L)), IsOpen W ∧
      (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)) ∈ W ∧
      IsEmbedding (W.domRestrict fun y ↦ (proj h y, l.nodeCoordFst f y, l.nodeCoordSnd f y)) := by
  have hN := l.eventually_forall_eq_of_proj_eq_of_nodeCoordFst_eq_of_nodeCoordSnd_eq f hC h
  obtain ⟨W, hWo, hxW, -, he⟩ :=
    ((continuous_proj h).prodMk ((l.continuous_nodeCoordFst f).prodMk
      (l.continuous_nodeCoordSnd f))).continuousOn.exists_isOpen_isEmbedding_domRestrict
      (fun y hy y' _ hyy' ↦ by
        simp only [Prod.mk.injEq] at hyy'
        exact (interior_subset hy y' hyy'.1.symm hyy'.2.1.symm hyy'.2.2.symm).symm)
      isOpen_interior isCompact_singleton
      (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hN))
  exact ⟨W, hWo, Set.singleton_subset_iff.1 hxW, he⟩

/-- The image of the rescaled node coordinates: if the node coordinates are finite on `N`, and
every point `(b, z, w)` with `b ∈ V`, `‖z‖ < ε`, `‖w‖ < ε` and `z w = t_f b` is the base point
and pair of node coordinates of a point of `N`, then `y ↦ (proj y, ε⁻¹ (z y, w y))` maps the
points of `N` over `V` with `‖z y‖ < ε` and `‖w y‖ < ε` onto `nodeModel V (ε⁻² t_f)`. -/
private theorem image_smul_nodeCoords_eq_nodeModel (h : 3 ≤ Fintype.card L)
    {N : Set (Moduli (Option L))} {V : Set (Moduli L)} {ε : ℝ} (hε : 0 < ε)
    (hfin : ∀ y ∈ N, l.nodeCoordFst f y ≠ ∞ ∧ l.nodeCoordSnd f y ≠ ∞)
    (hsurj : ∀ b ∈ V, ∀ z w : ℂ, ‖z‖ < ε → ‖w‖ < ε →
      z * w = affineChart ((b : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node _ f))) →
      ∃ y ∈ N, proj h y = b ∧ l.nodeCoordFst f y = z ∧ l.nodeCoordSnd f y = w) :
    (fun y ↦ (proj h y, ε⁻¹ • (affineChart (l.nodeCoordFst f y),
        affineChart (l.nodeCoordSnd f y)))) ''
      (N ∩ proj h ⁻¹' V ∩ {y | ‖affineChart (l.nodeCoordFst f y)‖ < ε ∧
        ‖affineChart (l.nodeCoordSnd f y)‖ < ε}) =
      nodeModel V (fun b ↦ ((ε : ℂ) ^ 2)⁻¹ *
        affineChart ((b : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node _ f)))) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hsmul : ∀ z : ℂ, ‖z‖ < ε → ‖(ε⁻¹ : ℝ) • z‖ < 1 := fun z hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    exact (inv_mul_lt_one₀ hε).2 hz
  have hmul : ∀ z : ℂ, ‖z‖ < 1 → ‖(ε : ℂ) * z‖ < ε := fun z hz ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε hz
  ext ⟨b, z, w⟩
  simp only [Set.mem_image, mem_nodeModel_iff]
  constructor
  · rintro ⟨y, ⟨⟨hyN, hyV⟩, hZy, hWy⟩, hy⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, rfl⟩ := hy
    refine ⟨hyV, hsmul _ hZy, hsmul _ hWy, ?_⟩
    rw [l.proj_coordQuad_node_eq_coe_mul f h (coe_affineChart_of_ne_infty (hfin y hyN).1).symm
      (coe_affineChart_of_ne_infty (hfin y hyN).2).symm, affineChart_coe, Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring
  · rintro ⟨hb, hz, hw, hzw⟩
    obtain ⟨y, hyN, rfl, h₁, h₂⟩ := hsurj b hb _ _ (hmul z hz) (hmul w hw) (by
      rw [mul_mul_mul_comm, hzw, ← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hεC), one_mul])
    have hεz : ε⁻¹ • ((ε : ℂ) * z) = z := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne',
        Complex.ofReal_one, one_mul]
    have hεw : ε⁻¹ • ((ε : ℂ) * w) = w := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne',
        Complex.ofReal_one, one_mul]
    refine ⟨y, ⟨⟨hyN, hb⟩, ?_, ?_⟩, ?_⟩
    · simpa only [h₁, affineChart_coe] using hmul z hz
    · simpa only [h₂, affineChart_coe] using hmul w hw
    · simp only [h₁, h₂, affineChart_coe, Prod.smul_mk, hεz, hεw]

end ChartLabels

open Filter OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} [Fintype L] [DecidableEq L]

open scoped Manifold Moduli ContDiff in
/-- **The node chart of the universal curve at a node.** Let `x₀` be the point of the universal
curve over the class of a stable tree `C` given by the node of `f`, `z`, `w` the values in `ℂ`
of its two node coordinates and `t_f` the gluing parameter of `f`, the value in `ℂ` of the cross
ratio of the base point at `l.coordQuad (.node l f)`. For some `ε > 0`, the map
`φ y = (proj y, ε⁻¹ z y, ε⁻¹ w y)` is a node chart of the universal curve at `x₀`, onto the model
`z w = ε⁻² t_f` over an open neighbourhood `V` of the base point of `x₀`, and its domain `U`
contains the point `markSection i b` of no mark `i` over any `b ∈ V`. -/
theorem exists_isNodeChart_fiberHomeomorph_nodeOfFlag [hL : Fact (3 ≤ Fintype.card L)]
    (hC : C.IsStable) (f : C.Flag) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set (Moduli (Option L))) (V : Set (Moduli L)),
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus L → Moduli (Option L)) curveSmoothLocusVerticalStructure
        (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)) U V
        (fun b ↦ ((ε : ℂ) ^ 2)⁻¹ * affineChart ((b : (Fin 4 ↪ L) → OnePoint ℂ)
          ((C.chartLabels hC).coordQuad (.node _ f))))
        (fun y ↦ (proj hL.out y, ε⁻¹ • (affineChart ((C.chartLabels hC).nodeCoordFst f y),
          affineChart ((C.chartLabels hC).nodeCoordSnd f y)))) ∧
      ∀ i, ∀ b ∈ V, markSection i b ∉ U := by
  set h := hL.out
  set l := C.chartLabels hC
  set x₀ : Moduli (Option L) := (fiberHomeomorph hC (nodeOfFlag C.data f)).val
  set Z : Moduli (Option L) → ℂ := fun y ↦ affineChart (l.nodeCoordFst f y)
  set W : Moduli (Option L) → ℂ := fun y ↦ affineChart (l.nodeCoordSnd f y)
  have hx₀ : x₀ ∈ nodeLocus L :=
    (coe_fiberHomeomorph_mem_nodeLocus_iff hC _).2 (nodeSet_eq_range_nodeOfFlag C.data ▸ ⟨f, rfl⟩)
  -- The neighbourhoods of the node on which the local properties hold.
  obtain ⟨U₁, hU₁, hfin, hsm⟩ :=
    l.exists_mem_nhds_contMDiffOn_affineChart_nodeCoordFst_nodeCoordSnd f hC
  obtain ⟨U₂, hU₂, hlin⟩ :=
    l.exists_mem_nhds_isComplexLinear_mfderiv_affineChart_nodeCoordFst_nodeCoordSnd f hC
  obtain ⟨N₀, hN₀o, hxN₀, hemb⟩ :=
    l.exists_isOpen_mem_isEmbedding_domRestrict_proj_nodeCoords f hC h
  obtain ⟨V₁, N₁, hV₁o, hbV₁, hN₁o, hxN₁, hmark⟩ :=
    mem_nhds_prod_iff'.1 (eventually_forall_markSection_ne hx₀ (proj h x₀))
  have hnl := l.eventually_mem_nodeLocus_of_nodeCoordFst_eq_zero_of_nodeCoordSnd_eq_zero f hC
  have hs₁ := l.eventually_mem_fibreCoordChart_source_nodeTripleFst f hC h
  have hs₂ := l.eventually_mem_fibreCoordChart_source_nodeTripleSnd f hC h
  -- A closed neighbourhood `K` of the node inside all of them.
  obtain ⟨K, hK, -, hKS⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (inter_mem (inter_mem (inter_mem (inter_mem (inter_mem hU₁ hU₂)
      (hN₀o.mem_nhds hxN₀)) (hN₁o.mem_nhds hxN₁)) hnl) hs₁) hs₂)
  simp only [Set.subset_inter_iff] at hKS
  obtain ⟨⟨⟨⟨⟨⟨hKU₁, hKU₂⟩, hKN₀⟩, hKN₁⟩, hKnl⟩, hKs₁⟩, hKs₂⟩ := hKS
  set N := interior K
  have hN : N ∈ 𝓝 x₀ := interior_mem_nhds.2 hK
  have hNK : N ⊆ K := interior_subset
  have hfin₁ : ∀ y ∈ K, (Z y : OnePoint ℂ) = l.nodeCoordFst f y := fun y hy ↦
    coe_affineChart_of_ne_infty (hfin y (hKU₁ hy)).1
  have hfin₂ : ∀ y ∈ K, (W y : OnePoint ℂ) = l.nodeCoordSnd f y := fun y hy ↦
    coe_affineChart_of_ne_infty (hfin y (hKU₁ hy)).2
  -- The radius `ε` and the open set `V` of the base.
  obtain ⟨V₀, P, hV₀o, hbV₀, hPo, h0P, hVP⟩ := mem_nhds_prod_iff'.1
    ((l.eventually_exists_mem_proj_eq_and_nodeCoords_eq f hC h hN).and
      ((continuous_fst.tendsto _).eventually (l.eventually_apply_coordQuad_node_ne_infty f hC h)))
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hPo _ h0P
  set V := V₀ ∩ V₁
  have hVo : IsOpen V := hV₀o.inter hV₁o
  set U := N ∩ proj h ⁻¹' V ∩ {y | ‖Z y‖ < ε ∧ ‖W y‖ < ε}
  have hUK : U ⊆ K := fun y hy ↦ hNK hy.1.1
  have hZc : ContinuousOn Z K := affineChart.continuousOn.comp
    (l.continuous_nodeCoordFst f).continuousOn fun y hy ↦ by
      simpa [affineChart_source] using (hfin y (hKU₁ hy)).1
  have hWc : ContinuousOn W K := affineChart.continuousOn.comp
    (l.continuous_nodeCoordSnd f).continuousOn fun y hy ↦ by
      simpa [affineChart_source] using (hfin y (hKU₁ hy)).2
  have hUo : IsOpen U := by
    have := ((hZc.mono hNK).prodMk (hWc.mono hNK)).isOpen_inter_preimage isOpen_interior
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) :
          IsOpen ({p : ℂ × ℂ | ‖p.1‖ < ε} ∩ {p : ℂ × ℂ | ‖p.2‖ < ε}))
    convert this.inter (hVo.preimage (continuous_proj h)) using 1
    ext y
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hZ₀ : Z x₀ = 0 :=
    (congrArg affineChart (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC)).trans
      (affineChart_coe 0)
  have hW₀ : W x₀ = 0 :=
    (congrArg affineChart (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC)).trans
      (affineChart_coe 0)
  refine ⟨ε, hε, U, V,
    { isOpen_source := hUo
      mem_source := ⟨⟨mem_of_mem_nhds hN, hbV₀, hbV₁⟩, by simp [hZ₀, hW₀, hε]⟩
      isOpen_base := hVo
      contMDiffOn_gluingParam := ?_
      isEmbedding := ?_
      image_eq := ?_
      fst_apply := fun _ _ ↦ rfl
      apply_self := by
        -- Fold the node coordinates back into `Z` and `W`, to rewrite with `hZ₀` and `hW₀`.
        change (_, ε⁻¹ • (Z x₀, W x₀)) = _
        rw [hZ₀, hW₀, Prod.mk_zero_zero, smul_zero]
      notMem_range_iff := ?_
      contMDiffOn_snd := ?_
      isComplexLinear := ?_ }, ?_⟩
  · exact contMDiffOn_const.mul ((Moduli.contMDiffOn_affineChart_coe _).mono fun b hb ↦
      (hVP (Set.mk_mem_prod hb.1 h0P)).2)
  · -- On `U`, the chart is the embedding of `N₀` followed by a continuous map.
    have hΦU := hemb.comp (IsEmbedding.inclusion (hUK.trans hKN₀))
    have hφc : Continuous (U.domRestrict fun y ↦ (proj h y, ε⁻¹ • (Z y, W y))) :=
      ((continuous_proj h).comp continuous_subtypeVal).prodMk
        ((((hZc.mono hUK).prodMk (hWc.mono hUK)).domRestrict).const_smul (ε⁻¹ : ℝ))
    refine IsEmbedding.of_comp hφc (g := fun p : Moduli L × ℂ × ℂ ↦
      (p.1, (((ε : ℂ) * p.2.1 : ℂ) : OnePoint ℂ), (((ε : ℂ) * p.2.2 : ℂ) : OnePoint ℂ)))
      (continuous_fst.prodMk
        ((continuous_coe.comp (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
          (continuous_coe.comp (continuous_const.mul (continuous_snd.comp continuous_snd))))) ?_
    convert hΦU using 1
    funext ⟨y, hy⟩
    simp only [Function.comp_apply, Set.domRestrict_apply, Set.inclusion,
      Prod.smul_mk, Prod.mk.injEq, true_and, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne', Complex.ofReal_one, one_mul]
    exact ⟨hfin₁ y (hUK hy), hfin₂ y (hUK hy)⟩
  · exact l.image_smul_nodeCoords_eq_nodeModel f h hε (fun y hy ↦ hfin y (hKU₁ (hNK hy)))
      fun b hb z w hz hw hzw ↦ (hVP (Set.mk_mem_prod hb.1 (hεP (a := (z, w)) (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt hz hw)))).1 hzw
  · -- The nodes in `U` are the points where both node coordinates vanish.
    intro y hy
    have hyK := hUK hy
    rw [Subtype.range_coe, Set.mem_compl_iff, not_not, Prod.smul_mk, Prod.mk_eq_zero,
      smul_eq_zero, smul_eq_zero]
    simp only [inv_eq_zero, hε.ne', false_or]
    constructor
    · intro hyN
      refine ⟨by_contra fun hz ↦ ?_, by_contra fun hw ↦ ?_⟩
      · exact fibreCoordChart_source_subset_compl_nodeLocus h _
          (hKs₁ hyK fun h' ↦ hz (coe_injective ((hfin₁ y hyK).trans h'))) hyN
      · exact fibreCoordChart_source_subset_compl_nodeLocus h _
          (hKs₂ hyK fun h' ↦ hw (coe_injective ((hfin₂ y hyK).trans h'))) hyN
    · rintro ⟨hz, hw⟩
      exact hKnl hyK ((hfin₁ y hyK).symm.trans (congrArg _ hz))
        ((hfin₂ y hyK).symm.trans (congrArg _ hw))
  · exact (contDiff_const_smul (𝕜 := ℝ) (F := ℂ × ℂ) (ε⁻¹ : ℝ)).contMDiff.comp_contMDiffOn
      (hsm.mono fun y hy ↦ hKU₁ (hUK hy))
  · intro y hy
    have hd : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) (fun y : curveSmoothLocus L ↦
          (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))) y :=
      (((hsm.mono fun y hy ↦ hKU₁ (hUK hy)) y hy).contMDiffAt
        ((hUo.preimage continuous_subtypeVal).mem_nhds hy)).mdifferentiableAt (by simp)
    have := hlin y (hKU₂ (hUK hy))
    -- The coordinates of the chart are a constant multiple of the pair of node coordinates.
    change IsComplexLinear _ _ ((mfderiv _ _ (ε⁻¹ • fun y : curveSmoothLocus L ↦
      (affineChart (l.nodeCoordFst f y), affineChart (l.nodeCoordSnd f y))) y).toLinearMap ∘ₗ _)
    rw [const_smul_mfderiv hd]
    exact this.smul ε⁻¹
  · -- No section of a mark over `V` meets `U ⊆ K ⊆ N₁`.
    rintro i b hb hU
    exact hmark (Set.mk_mem_prod hb.2 (hKN₁ (hUK hU))) i rfl

end TreeCurve

open OnePoint TauCeti NodalGluing in
open scoped Manifold Moduli in
/-- **The universal curve has a node chart at every point of the node locus.** For every point
`x` of `nodeLocus L`, some map `φ : Moduli (Option L) → Moduli L × ℂ × ℂ` over the base is a node
chart at `x` of the universal curve, with projection `proj`, smooth locus `curveSmoothLocus L`
and the complex structures `curveSmoothLocusVerticalStructure` of its fibres: it sends an open
neighbourhood `U` of `x` homeomorphically onto `nodeModel V t` for an open set `V` of the base and
a smooth function `t`. Moreover `U` contains the point `markSection i b` of no mark `i` over any
`b ∈ V`.

The point `x` is the node of a flag `f` of a stable tree `C` of its base point
(`TreeCurve.exists_toModuli_eq`, `TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`), and the chart
is that of `TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`, made of the node coordinates
of `f`, with `t` a constant multiple of the gluing parameter of `f`. -/
theorem exists_isNodeChart_of_mem_nodeLocus {L : Type*} [Fintype L]
    [hL : Fact (3 ≤ Fintype.card L)] {x : Moduli (Option L)} (hx : x ∈ nodeLocus L) :
    ∃ (U : Set (Moduli (Option L))) (V : Set (Moduli L)) (t : Moduli L → ℂ)
      (φ : Moduli (Option L) → Moduli L × ℂ × ℂ),
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus L → Moduli (Option L)) curveSmoothLocusVerticalStructure
        x U V t φ ∧ ∀ i, ∀ b ∈ V, markSection i b ∉ U := by
  classical
  obtain ⟨C, hC, hCx⟩ := TreeCurve.exists_toModuli_eq (proj hL.out x)
  obtain ⟨p, hp⟩ := (TreeCurve.fiberHomeomorph hC).surjective ⟨x, hCx.symm⟩
  have hpN : p ∈ Set.range (nodeOfFlag C.data) := by
    rw [← nodeSet_eq_range_nodeOfFlag, ← TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff hC, hp]
    exact hx
  obtain ⟨f, rfl⟩ := hpN
  obtain ⟨ε, -, U, V, hφ, hmk⟩ := TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag hC f
  rw [hp] at hφ
  exact ⟨U, V, _, _, hφ, hmk⟩

end StableCurve

end SymplecticGeometry

end
