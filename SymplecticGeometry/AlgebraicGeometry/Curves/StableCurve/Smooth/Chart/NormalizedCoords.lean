/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective
import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
import TauCeti.Topology.Constructions.Pi

/-!
# The cross-ratio chart determines the normalized coordinates on the components

Let `C` be a stable tree of spheres with chart labels `l := C.chartLabels hC`. This file shows
that near the class `C.toModuli hC`, the cross-ratio chart `TreeCurve.crossRatioChart C hC`
determines, for every component `v` of `C`, the normalized coordinates of a point of
`Moduli L` with respect to the triple `l.triple v`
(`TreeCurve.exists_mem_nhds_normalizedCoords_eq_of_crossRatioChart_eq`). Together with
`TreeCurve.exists_mem_nhds_eq_of_forall_normalizedCoords_eq` this gives the injectivity of the
chart near `C.toModuli hC` (`TreeCurve.exists_mem_nhds_injOn_crossRatioChart`), as in
McDuff–Salamon [McDuffSalamon2012], Appendix D.

The proof shows, label by label, that near `C.toModuli hC` the normalized coordinate of a label
`j` on `v` agrees with a function of the chart.

* If `j` is the representative `l.rep` of the point that its mark projects to on `v`, either
  that point is a triple point, and `j` is a label of `l.triple v`, whose coordinate is `0`, `1`
  or `∞`; or it names a stratum coordinate whose label is `j`, and the coordinate of `j` is that
  coordinate of the chart.
* Otherwise the mark of `j` projects onto `v` at the flag point of a node `f` of `v`. Let `u` be
  the other end of `f`, and read the quadruple of `f` as `a, b, c, d` with `a`, `b`
  representatives on `v`, `c` the representative of the flag point of `f` on `v`, and `c`, `d`,
  `a` representatives on `u`; for the second end of `f` this is the quadruple of `f` with its
  pairs exchanged, which has the same cross ratio (`apply_eq_apply_of_coe_eq_swap_pairs`). The
  coordinate of `j` with respect to `c, b, a` is the product of the node coordinate, the value at
  `c, b, a, d`, and of the coordinate of `j` on `u` with respect to `c, d, a`
  (`apply_eq_coe_mul`). Changes of the normalizing triple
  (`normalizedCoords_eq_crossRatio_normalizedCoords`) pass from `c, b, a` to `l.triple v` on
  `v`, and from `l.triple u` to `c, d, a` on `u`; all these triples have distinct coordinates at
  `C`, hence nearby.

The recursion in the second case is on the number of labels whose marks project onto `v` at the
same point as `j`: on `u` the mark of `j` projects to a point that fewer labels project to.

## Main results

* `TreeCurve.exists_mem_nhds_normalizedCoords_eq_of_crossRatioChart_eq` (in the namespace
  `SymplecticGeometry.StableCurve`):
  on a neighbourhood of the class of a stable tree, two points with the same value of the
  cross-ratio chart have the same normalized coordinates with respect to the triples of the
  chart labels.
* `TreeCurve.exists_mem_nhds_injOn_crossRatioChart`: the cross-ratio chart is injective on a
  neighbourhood of the class of a stable tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Filter Function OnePoint Set Topology TauCeti NodalGluing

variable {L : Type*} [Fintype L] {C : TreeCurve L} (hC : C.IsStable)

/-- A function on `Moduli L` that agrees, near the class of `C`, with a function of the
cross-ratio chart at `C`. -/
private def IsChartFun (g : Moduli L → OnePoint ℂ) : Prop :=
  ∃ F : (Fin (Fintype.card L - 3) → ℂ) → OnePoint ℂ,
    ∀ᶠ w in 𝓝 (C.toModuli hC), g w = F (C.crossRatioChart hC w)

private theorem isChartFun_const (z : OnePoint ℂ) : IsChartFun hC fun _ ↦ z :=
  ⟨fun _ ↦ z, .of_forall fun _ ↦ rfl⟩

private theorem IsChartFun.congr {g g' : Moduli L → OnePoint ℂ} (h : IsChartFun hC g)
    (h' : ∀ᶠ w in 𝓝 (C.toModuli hC), g w = g' w) : IsChartFun hC g' := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, (h'.and hF).mono fun w hw ↦ hw.1 ▸ hw.2⟩

private theorem IsChartFun.crossRatio {g₀ g₁ g₂ g₃ : Moduli L → OnePoint ℂ}
    (h₀ : IsChartFun hC g₀) (h₁ : IsChartFun hC g₁) (h₂ : IsChartFun hC g₂)
    (h₃ : IsChartFun hC g₃) :
    IsChartFun hC fun w ↦ OnePoint.crossRatio (g₀ w) (g₁ w) (g₂ w) (g₃ w) := by
  obtain ⟨F₀, h₀⟩ := h₀
  obtain ⟨F₁, h₁⟩ := h₁
  obtain ⟨F₂, h₂⟩ := h₂
  obtain ⟨F₃, h₃⟩ := h₃
  refine ⟨fun y ↦ OnePoint.crossRatio (F₀ y) (F₁ y) (F₂ y) (F₃ y), ?_⟩
  filter_upwards [h₀, h₁, h₂, h₃] with w e₀ e₁ e₂ e₃
  rw [e₀, e₁, e₂, e₃]

/-- A function that is the product of two finite functions of the chart is a function of the
chart. -/
private theorem IsChartFun.of_coe_mul {g₁ g₂ g : Moduli L → OnePoint ℂ} (h₁ : IsChartFun hC g₁)
    (h₂ : IsChartFun hC g₂) (hne₁ : ∀ᶠ w in 𝓝 (C.toModuli hC), g₁ w ≠ ∞)
    (hne₂ : ∀ᶠ w in 𝓝 (C.toModuli hC), g₂ w ≠ ∞)
    (h : ∀ᶠ w in 𝓝 (C.toModuli hC), ∀ x y : ℂ, g₁ w = x → g₂ w = y → g w = (x * y : ℂ)) :
    IsChartFun hC g := by
  obtain ⟨F₁, h₁⟩ := h₁
  obtain ⟨F₂, h₂⟩ := h₂
  refine ⟨fun y ↦ ((OnePoint.affineChart (F₁ y) * OnePoint.affineChart (F₂ y) : ℂ) :
    OnePoint ℂ), ?_⟩
  filter_upwards [h₁, h₂, hne₁, hne₂, h] with w e₁ e₂ n₁ n₂ e
  rw [← e₁, ← e₂]
  exact e _ _ (OnePoint.coe_affineChart_of_ne_infty n₁).symm
    (OnePoint.coe_affineChart_of_ne_infty n₂).symm

/-- The cross ratio that a coordinate of the chart reads is a function of the chart. -/
private theorem isChartFun_apply_coordQuad (x : (C.chartLabels hC).CoordIndex) :
    IsChartFun hC fun w ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).coordQuad x) := by
  refine ⟨fun y ↦ (y ((C.chartLabels hC).coordIndexEquiv x) : OnePoint ℂ), ?_⟩
  filter_upwards [(isOpen_crossRatioChartSource hC).mem_nhds
    (toModuli_mem_crossRatioChartSource hC)] with w hw
  rw [crossRatioChart_coordIndexEquiv]
  exact (OnePoint.coe_affineChart_of_ne_infty ((mem_crossRatioChartSource_iff hC).1 hw x)).symm

/-- Near the class of `C`, the normalized coordinates of three labels with respect to a triple
stay distinct where they are distinct at `C`. -/
private theorem eventually_injective_normalizedCoords {t s : Fin 3 ↪ L}
    (h : Injective fun k ↦ normalizedCoords C.crossRatios t (s k)) :
    ∀ᶠ w : Moduli L in 𝓝 (C.toModuli hC),
      Injective fun k ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t (s k) := by
  rw [← coe_toModuli C hC] at h
  have hc : Continuous fun (w : Moduli L) (k : Fin 3) ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t (s k) := by
    fun_prop
  exact hc.continuousAt.preimage_mem_nhds (TauCeti.isOpen_setOf_injective.mem_nhds h)

/-- **Change of the normalizing triple, as functions of the chart.** If the marks of two
triples `t` and `s` project onto a component `v` at pairwise distinct points, the coordinates
of `s` with respect to `t` are functions of the chart, and so is the coordinate of `i` with
respect to `t`, then so is the coordinate of `i` with respect to `s`. -/
private theorem isChartFun_normalizedCoords_of_isChartFun {v : C.V} {t s : Fin 3 ↪ L}
    (ht : Injective fun k ↦ C.pointToward v (t k)) (hs : Injective fun k ↦ C.pointToward v (s k))
    (hst : ∀ k, IsChartFun hC fun w ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t (s k))
    {i : L} (hi : IsChartFun hC fun w ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t i) :
    IsChartFun hC fun w ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) s i := by
  have hinj := eventually_injective_normalizedCoords hC
    ((injective_pointToward_iff_injective_normalizedCoords ht _).1 hs)
  refine (IsChartFun.crossRatio hC (hst 0) (hst 1) (hst 2) hi).congr hC ?_
  filter_upwards [hinj] with w hw
  exact (normalizedCoords_eq_crossRatio_normalizedCoords w.property hw i).symm

/-- **The coordinate of a representative.** If `j` is the representative of the point that its
mark projects to on `v`, its normalized coordinate with respect to the triple of `v` is a
function of the chart: a constant if that point is a triple point, and otherwise the stratum
coordinate of that point. -/
private theorem isChartFun_normalizedCoords_triple_of_rep {v : C.V} {j : L}
    (hj : (C.chartLabels hC).rep v (C.pointToward v j) = j) :
    IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).triple v) j := by
  set l := C.chartLabels hC
  have h := C.pointToward_mem_specialPoints v j
  rw [Marking.specialPoints_eq_image] at h
  obtain ⟨p, hpv, hpx⟩ := h
  beta_reduce at hpx
  rw [mem_ofPred_eq] at hpv
  subst hpv
  by_cases hT : l.IsTriplePoint p
  · obtain ⟨k, hk⟩ := (l.isTriplePoint_def p).1 hT
    have hjk : j = l.triple (C.marking.specialPoint p).1 k := by
      rw [← hj, ← hpx, ← hk, l.rep_pointToward_triple]
    subst hjk
    simp only [normalizedCoords_apply_self]
    exact isChartFun_const hC _
  · let i : l.StratumIndex := .mk p hT
    have hlab : i.label = j := by
      rw [ChartLabels.StratumIndex.label_def, ChartLabels.StratumIndex.val_mk, hpx, hj]
    have hval : i.val = p := ChartLabels.StratumIndex.val_mk p hT
    have hnm : j ∉ range (l.triple (C.marking.specialPoint p).1) := by
      have h := i.label_notMem_range_triple
      rwa [hlab, hval] at h
    refine (isChartFun_apply_coordQuad hC (.stratum i)).congr hC (.of_forall fun w ↦ ?_)
    rw [normalizedCoords_of_notMem _ hnm]
    refine congrArg (fun q ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q) (DFunLike.ext' ?_)
    rw [ChartLabels.coe_coordQuad_stratum, Fin.Embedding.coe_snoc_three, hlab, hval]

/-- **The step across a node.** Let `u ≠ v` be components, and `a, b, c, d` labels: `a`, `b`
and `c` representatives on `v` whose marks project to pairwise distinct points of `v`, those of
`c` and `d` to the flag point toward `u`; and `c`, `d`, `a` representatives on `u` whose marks
project to pairwise distinct points of `u`. If the value at `c, b, a, d` is a function of the
chart, then so is the coordinate on `v` of a label `j ≠ c` whose mark projects onto `v` at the
flag point toward `u` and onto `u` elsewhere, once its coordinate on `u` is. -/
private theorem isChartFun_normalizedCoords_triple_of_flag {v u : C.V} (huv : u ≠ v)
    {a b c d j : L} {q₁ : Fin 4 ↪ L} (hq₁ : ⇑q₁ = ![c, b, a, d])
    (hq : IsChartFun hC fun w ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q₁)
    (hav : C.pointToward v a ≠ C.flagPointToward v u)
    (hbv : C.pointToward v b ≠ C.flagPointToward v u)
    (habv : C.pointToward v a ≠ C.pointToward v b)
    (hcv : C.pointToward v c = C.flagPointToward v u)
    (hdv : C.pointToward v d = C.flagPointToward v u)
    (hcu : C.pointToward u c ≠ C.flagPointToward u v)
    (hdu : C.pointToward u d ≠ C.flagPointToward u v)
    (hcdu : C.pointToward u c ≠ C.pointToward u d)
    (hra : (C.chartLabels hC).rep v (C.pointToward v a) = a)
    (hrb : (C.chartLabels hC).rep v (C.pointToward v b) = b)
    (hrc : (C.chartLabels hC).rep v (C.pointToward v c) = c)
    (hrau : (C.chartLabels hC).rep u (C.pointToward u a) = a)
    (hrcu : (C.chartLabels hC).rep u (C.pointToward u c) = c)
    (hrdu : (C.chartLabels hC).rep u (C.pointToward u d) = d)
    (hjv : C.pointToward v j = C.flagPointToward v u)
    (hju : C.pointToward u j ≠ C.flagPointToward u v) (hjc : j ≠ c)
    (ih : IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).triple u) j) :
    IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).triple v) j := by
  set l := C.chartLabels hC
  have hau : C.pointToward u a = C.flagPointToward u v :=
    pointToward_eq_flagPointToward_of_pointToward_ne huv.symm hav
  -- The triple `c, b, a` on `v`.
  set T₁ := Fin.Embedding.init q₁
  have hT₁ : ⇑T₁ = ![c, b, a] := by
    ext k
    fin_cases k <;> simp [T₁, hq₁]
  have hT₁v : Injective fun k ↦ C.pointToward v (T₁ k) := by
    rw [hT₁]
    refine Fin.injective_three_iff.2 ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val]
    · exact hcv ▸ hbv.symm
    · exact hcv ▸ hav.symm
    · exact habv.symm
  have hlv := l.injective_pointToward_triple v
  have hlu := l.injective_pointToward_triple u
  have hdirv : ∀ k, IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (l.triple v) (T₁ k) := by
    intro k
    rw [hT₁]
    fin_cases k
    · exact isChartFun_normalizedCoords_triple_of_rep hC hrc
    · exact isChartFun_normalizedCoords_triple_of_rep hC hrb
    · exact isChartFun_normalizedCoords_triple_of_rep hC hra
  -- From `c, b, a` back to the triple of `v`.
  have hback : ∀ k, IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) T₁ (l.triple v k) := fun k ↦
    isChartFun_normalizedCoords_of_isChartFun hC hlv hT₁v hdirv
      (by simp only [normalizedCoords_apply_self]; exact isChartFun_const hC _)
  refine isChartFun_normalizedCoords_of_isChartFun hC hT₁v hlv hback ?_
  -- The coordinate of `j` with respect to `c, b, a`.
  have hjb : j ≠ b := fun h ↦ hbv (h ▸ hjv)
  have hja : j ≠ a := fun h ↦ hav (h ▸ hjv)
  have hda : d ≠ a := fun h ↦ hav (h ▸ hdv)
  have hcd : c ≠ d := fun h ↦ hcdu (h ▸ rfl)
  have hca : c ≠ a := fun h ↦ hav (h ▸ hcv)
  have hcb : c ≠ b := fun h ↦ hbv (h ▸ hcv)
  have hba : b ≠ a := fun h ↦ habv (h ▸ rfl)
  by_cases hjd : j = d
  · subst hjd
    have h3 : q₁ 3 = j := by simp [hq₁]
    refine hq.congr hC (.of_forall fun w ↦ ?_)
    rw [← h3]
    exact (normalizedCoords_init_last _ q₁).symm
  -- The quadruples `c, d, a, j` and `c, b, a, j`.
  let q₂ : Fin 4 ↪ L := ⟨![c, d, a, j], Fin.injective_four_iff.2 (by
    simp [hcd, hca, Ne.symm hjc, hda, Ne.symm hjd, Ne.symm hja])⟩
  let q : Fin 4 ↪ L := ⟨![c, b, a, j], Fin.injective_four_iff.2 (by
    simp [hcb, hca, Ne.symm hjc, hba, Ne.symm hjb, Ne.symm hja])⟩
  have hqT : Fin.Embedding.init q = T₁ := by
    refine DFunLike.ext' ?_
    rw [hT₁]
    ext k
    fin_cases k <;> rfl
  -- The value at `c, d, a, j` is the coordinate of `j` on `u` with respect to `c, d, a`.
  set T₂ := Fin.Embedding.init q₂
  have hT₂ : ⇑T₂ = ![c, d, a] := by
    ext k
    fin_cases k <;> rfl
  have hT₂u : Injective fun k ↦ C.pointToward u (T₂ k) := by
    rw [hT₂]
    refine Fin.injective_three_iff.2 ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val]
    · exact hcdu
    · exact hau ▸ hcu
    · exact hau ▸ hdu
  have hdiru : ∀ k, IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (l.triple u) (T₂ k) := by
    intro k
    rw [hT₂]
    fin_cases k
    · exact isChartFun_normalizedCoords_triple_of_rep hC hrcu
    · exact isChartFun_normalizedCoords_triple_of_rep hC hrdu
    · exact isChartFun_normalizedCoords_triple_of_rep hC hrau
  have hq₂ : IsChartFun hC fun w ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q₂ :=
    (isChartFun_normalizedCoords_of_isChartFun hC hlu hT₂u hdiru ih).congr hC
      (.of_forall fun w ↦ normalizedCoords_init_last _ q₂)
  -- Both factors are finite at `C`, hence nearby.
  have hfin₁ : (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) q₁ ≠ ∞ := by
    rw [coe_toModuli, crossRatios_eq_crossRatio (v := v)] <;>
      simp only [hq₁, Matrix.cons_val]
    · rw [hcv, hdv, OnePoint.crossRatio_fourth_eq_first hbv.symm hav.symm habv.symm]
      exact OnePoint.coe_ne_infty 0
    · exact hcv ▸ hbv.symm
    · exact hcv ▸ hav.symm
    · exact habv.symm
  have hfin₂ : (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) q₂ ≠ ∞ := by
    rw [coe_toModuli, Ne, crossRatios_eq_infty_iff_of_pairwise_ne (v := u)] <;>
      simp only [q₂, Function.Embedding.coeFn_mk, Matrix.cons_val]
    · exact hau ▸ hju
    · exact hcdu
    · exact hau ▸ hcu
    · exact hau ▸ hdu
  refine (IsChartFun.of_coe_mul hC (g := fun w : Moduli L ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q)
    hq hq₂ ((Moduli.continuous_coe_apply q₁).continuousAt.eventually_ne hfin₁)
    ((Moduli.continuous_coe_apply q₂).continuousAt.eventually_ne hfin₂)
    (.of_forall fun w x y hx hy ↦ apply_eq_coe_mul w.property hq₁ rfl rfl hx hy)).congr hC
    (.of_forall fun w ↦ ?_)
  have h := normalizedCoords_init_last (w : (Fin 4 ↪ L) → OnePoint ℂ) q
  rw [hqT] at h
  exact h.symm

/-- **Every normalized coordinate on a component is a function of the chart near `C`.** By
strong induction on the number of labels whose marks project onto `v` at the same point as
that of `j`. -/
private theorem isChartFun_normalizedCoords_triple (v : C.V) (j : L) :
    IsChartFun hC fun w ↦
      normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).triple v) j := by
  classical
  set l := C.chartLabels hC
  suffices ∀ n, ∀ v j, (Finset.univ.filter fun k ↦ C.pointToward v k = C.pointToward v j).card =
      n → IsChartFun hC fun w ↦
        normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) (l.triple v) j from this _ v j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro v j hn
  by_cases hj : l.rep v (C.pointToward v j) = j
  · exact isChartFun_normalizedCoords_triple_of_rep hC hj
  -- The labels on the far side of a node have fewer labels at their projection.
  have hlt {u : C.V} (huv : u ≠ v) (hjv : C.pointToward v j = C.flagPointToward v u)
      (hju : C.pointToward u j ≠ C.flagPointToward u v) {c d : L}
      (hcv : C.pointToward v c = C.flagPointToward v u)
      (hdv : C.pointToward v d = C.flagPointToward v u)
      (hcdu : C.pointToward u c ≠ C.pointToward u d) :
      (Finset.univ.filter fun k ↦ C.pointToward u k = C.pointToward u j).card < n := by
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rw [hjv]
      exact pointToward_eq_flagPointToward_of_pointToward_ne huv (hk ▸ hju)
    · by_cases hc : C.pointToward u c = C.pointToward u j
      · exact ⟨d, by simp [hdv, hjv], by simpa [← hc] using hcdu.symm⟩
      · exact ⟨c, by simp [hcv, hjv], by simpa using hc⟩
  -- The point that the mark of `j` projects to on `v` is named by a branch.
  have h := C.pointToward_mem_specialPoints v j
  rw [Marking.specialPoints_eq_image] at h
  obtain ⟨p, hpv, hpx⟩ := h
  beta_reduce at hpx
  rw [mem_ofPred_eq] at hpv
  rcases p with ⟨f, _ | _⟩ | i
  · -- The first end of the node `f`.
    simp only [Marking.specialPoint_inl, flagPoint_false, fstPoint_def] at hpv hpx
    subst hpv
    have hjv : C.pointToward (C.data.fst f) j =
        C.flagPointToward (C.data.fst f) (C.data.snd f) := by
      rw [flagPointToward_data_fst_data_snd, fstPoint_def]
      exact hpx.symm
    have hju : C.pointToward (C.data.snd f) j ≠
        C.flagPointToward (C.data.snd f) (C.data.fst f) :=
      fun h ↦ not_pointToward_fst_eq_and_pointToward_snd_eq f j ⟨hjv, h⟩
    have hjc : j ≠ l.quad f 2 := by
      rintro rfl
      exact hj (by rw [hjv, ← l.quad_two_eq_rep])
    exact isChartFun_normalizedCoords_triple_of_flag hC (data_fst_ne_data_snd f).symm
      (l.coe_coordQuad_node f) (isChartFun_apply_coordQuad hC (.node l f))
      (l.pointToward_fst_quad_zero_ne_flagPointToward f)
      (l.pointToward_fst_quad_one_ne_flagPointToward f) (l.pointToward_fst_quad_zero_ne_one f)
      (l.pointToward_fst_quad_two f) (l.pointToward_fst_quad_three f)
      (l.pointToward_snd_quad_two_ne_flagPointToward f)
      (l.pointToward_snd_quad_three_ne_flagPointToward f) (l.pointToward_snd_quad_two_ne_three f)
      (l.rep_pointToward_fst_quad_zero f) (l.rep_pointToward_fst_quad_one f)
      (l.rep_pointToward_fst_quad_two f) (l.rep_pointToward_snd_quad_zero f)
      (l.rep_pointToward_snd_quad_two f) (l.rep_pointToward_snd_quad_three f) hjv hju hjc
      (ih _ (hlt (data_fst_ne_data_snd f).symm hjv hju (l.pointToward_fst_quad_two f)
        (l.pointToward_fst_quad_three f) (l.pointToward_snd_quad_two_ne_three f)) _ _ rfl)
  · -- The second end of the node `f`: the quadruple of `f` with its pairs exchanged.
    simp only [Marking.specialPoint_inl, flagPoint_true, sndPoint_def] at hpv hpx
    subst hpv
    have hjv : C.pointToward (C.data.snd f) j =
        C.flagPointToward (C.data.snd f) (C.data.fst f) := by
      rw [flagPointToward_data_snd_data_fst, sndPoint_def]
      exact hpx.symm
    have hju : C.pointToward (C.data.fst f) j ≠
        C.flagPointToward (C.data.fst f) (C.data.snd f) :=
      fun h ↦ not_pointToward_fst_eq_and_pointToward_snd_eq f j ⟨h, hjv⟩
    have hjc : j ≠ l.quad f 0 := by
      rintro rfl
      exact hj (by rw [hjv, ← l.quad_zero_eq_rep])
    let q₁ : Fin 4 ↪ L := ⟨![l.quad f 0, l.quad f 3, l.quad f 2, l.quad f 1],
      Fin.injective_four_iff.2 (by simp)⟩
    have hq₁ : IsChartFun hC fun w ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q₁ :=
      (isChartFun_apply_coordQuad hC (.node l f)).congr hC (.of_forall fun w ↦
        (apply_eq_apply_of_coe_eq_swap_pairs w.property (by
          rw [Function.Embedding.coeFn_mk, l.coe_coordQuad_node f]; rfl)).symm)
    exact isChartFun_normalizedCoords_triple_of_flag hC (data_fst_ne_data_snd f) rfl hq₁
      (l.pointToward_snd_quad_two_ne_flagPointToward f)
      (l.pointToward_snd_quad_three_ne_flagPointToward f) (l.pointToward_snd_quad_two_ne_three f)
      (l.pointToward_snd_quad_zero f) (l.pointToward_snd_quad_one f)
      (l.pointToward_fst_quad_zero_ne_flagPointToward f)
      (l.pointToward_fst_quad_one_ne_flagPointToward f) (l.pointToward_fst_quad_zero_ne_one f)
      (l.rep_pointToward_snd_quad_two f) (l.rep_pointToward_snd_quad_three f)
      (l.rep_pointToward_snd_quad_zero f) (l.rep_pointToward_fst_quad_two f)
      (l.rep_pointToward_fst_quad_zero f) (l.rep_pointToward_fst_quad_one f) hjv hju hjc
      (ih _ (hlt (data_fst_ne_data_snd f) hjv hju (l.pointToward_snd_quad_zero f)
        (l.pointToward_snd_quad_one f) (l.pointToward_fst_quad_zero_ne_one f)) _ _ rfl)
  · -- A mark on `v`: only its own label projects to it, and that label is its representative.
    simp only [Marking.specialPoint_inr] at hpv hpx
    have hi : C.pointToward v i = C.pointToward v j := (pointToward_of_fst_eq hpv).trans hpx
    have huniq : ∀ k, C.pointToward v k = C.pointToward v i → k = i := fun k hk ↦
      by_contra fun hki ↦ (fst_marking_point_eq_iff hC).1 hpv k hki hk
    have hx : C.pointToward v j ∈ C.marking.specialPoints v :=
      C.pointToward_mem_specialPoints v j
    exact (hj ((huniq _ ((l.pointToward_rep v hx).trans hi.symm)).trans
      (huniq j hi.symm).symm)).elim

/-- **Near a stable tree, the cross-ratio chart determines the normalized coordinates on the
components.** On some neighbourhood of the class of a stable tree `C`, two points of `Moduli L`
with the same value of the cross-ratio chart `C.crossRatioChart hC` have the same normalized
coordinates with respect to the triple `(C.chartLabels hC).triple v` of every component `v`. -/
theorem exists_mem_nhds_normalizedCoords_eq_of_crossRatioChart_eq :
    ∃ U ∈ 𝓝 (C.toModuli hC), ∀ w ∈ U, ∀ w' ∈ U,
      C.crossRatioChart hC w = C.crossRatioChart hC w' →
        ∀ v, normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).triple v) =
          normalizedCoords w' ((C.chartLabels hC).triple v) := by
  choose F hF using fun x : C.V × L ↦ isChartFun_normalizedCoords_triple hC x.1 x.2
  refine ⟨_, eventually_all.2 hF, fun w hw w' hw' h v ↦ funext fun j ↦ ?_⟩
  exact ((hw (v, j)).trans (by rw [h])).trans (hw' (v, j)).symm

/-- **The cross-ratio chart is injective near a stable tree.** The cross-ratio chart
`C.crossRatioChart hC` at a stable tree `C` is injective on some neighbourhood of the class
`C.toModuli hC` in `Moduli L`. -/
theorem exists_mem_nhds_injOn_crossRatioChart :
    ∃ U ∈ 𝓝 (C.toModuli hC), InjOn (C.crossRatioChart hC) U := by
  obtain ⟨U, hU, hUeq⟩ := exists_mem_nhds_normalizedCoords_eq_of_crossRatioChart_eq hC
  obtain ⟨V, hV, hVeq⟩ := exists_mem_nhds_eq_of_forall_normalizedCoords_eq hC
    (C.chartLabels hC).injective_pointToward_triple
  exact ⟨U ∩ V, inter_mem hU hV, fun w hw w' hw' h ↦
    hVeq w hw.2 w' hw'.2 (hUeq w hw.1 w' hw'.1 h)⟩

end TreeCurve

end StableCurve

end SymplecticGeometry

end
