/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.UniversalCurve
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import SymplecticGeometry.Data.Fin.Tuple.Injective

/-!
# The node coordinates of the universal curve

Let `C` be a stable tree of spheres with chart labels `l` (`Smooth/Chart/Basic.lean`), and `f`
a node of `C`, with labels `l.quad f = a, b, c, d`: the marks of `a`, `b` project onto the first
end of `f` at distinct points other than the point of `f`, and those of `c`, `d` onto the second
end. The gluing parameter `t_f` of the cross-ratio chart at `C` is the cross ratio at
`l.coordQuad (.node l f) = c, b, a, d`: the image of the mark of `d` under the Möbius map that
sends the marks of `a`, `b`, `c` to `∞`, `1`, `0`.

On the universal curve `Moduli (Option L)`, whose moving point is the mark `none`, this file
defines two functions with values in the Riemann sphere:

* `l.nodeCoordFst f`, the cross ratio at `some c, some b, some a, none`, that is the image of the
  moving point under the Möbius map sending the marks of `a`, `b`, `c` to `∞`, `1`, `0`;
* `l.nodeCoordSnd f`, the cross ratio at `some a, some d, some c, none`, the image of the moving
  point under the Möbius map sending the marks of `c`, `d`, `a` to `∞`, `1`, `0`.

In the plumbing of a node these are the coordinates `z` of the disc on the first end and `w` of
the disc on the second end, glued along `z w = t_f`. Both vanish at the point of the universal
curve over the class of `C` that the node of `f` gives
(`TreeCurve.ChartLabels.nodeCoordFst_fiberHomeomorph_nodeOfFlag`,
`TreeCurve.ChartLabels.nodeCoordSnd_fiberHomeomorph_nodeOfFlag`). This point lies in the node
locus `nodeLocus L` (`TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`), and every point of
`nodeLocus L` over the class of `C` is of this form for some node
(`TreeCurve.fiberHomeomorph_symm_mem_nodeSet_iff`). In the tree `C.addMark` of that point, the
mark `none` projects onto each end of `f` at the point of `f`, as do the marks of `c` and `d` on
the first end and those of `a` and `b` on the second; so each cross ratio is read on one end
(`TreeCurve.crossRatios_addMark_snocNone`), where its fourth point is its first.

Wherever both are finite, their product is the cross ratio of the base point at
`c, b, a, d`, by the identity of cross ratios of five marks `apply_eq_coe_mul` of
`NormalizedCoords.lean` and the symmetry `apply_eq_apply_of_coe_eq_swap_pairs`
(`TreeCurve.ChartLabels.proj_coordQuad_node_eq_coe_mul`). As both functions are continuous and
vanish at the node, they are finite near it, and there `z w = t_f ∘ proj`, read in `ℂ` through
the affine chart of the Riemann sphere
(`TreeCurve.eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd`). This is the
local model of a node used by Robbin–Salamon [RobbinSalamon2006] in the proof of their
Theorem 5.6, for the cross-ratio coordinates of McDuff–Salamon [McDuffSalamon2012],
Appendix D.

Near the node, a point at which `l.nodeCoordFst f` is not `0` lies in the source of the product
chart `fibreCoordChart h (l.nodeTripleFst f)` of `Smooth/UniversalCurve.lean`, and the same holds
for the second end
(`TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleFst`,
`TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleSnd`). Only cross ratios
enter: a label whose mark projects onto the first end of `f` away from the point of `f` keeps,
near the node, a coordinate other than that of the moving point by continuity; for any other
label, its coordinate in the frame `c, b, a` is `z w s`, where `s` is its coordinate in the
frame `c, d, a` of the second end, which stays finite, so it equals `z ≠ 0` only where
`w s = 1`, which fails near the node since `w` vanishes there
(`StableCurve.eventually_mem_uniqueCoordLocus`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordFst`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordSnd`: the two coordinates of
  the universal curve at a node.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordFst_fiberHomeomorph_nodeOfFlag`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.nodeCoordSnd_fiberHomeomorph_nodeOfFlag`:
  both vanish at the node.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.proj_coordQuad_node_eq_coe_mul`: where
  both are finite, their product is the cross ratio of the base point that gives the gluing
  parameter.
* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.eventually_nodeCoordFst_ne_infty`,
  `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels.eventually_nodeCoordSnd_ne_infty`:
  near the node both are finite.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd`:
  near the node, the product of their values in `ℂ` is the gluing parameter of the base point.
* `SymplecticGeometry.StableCurve.eventually_mem_uniqueCoordLocus`: a criterion, in cross ratios,
  for the points near a given one to lie in `uniqueCoordLocus t`.
* `TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleFst`,
  `TreeCurve.ChartLabels.eventually_mem_fibreCoordChart_source_nodeTripleSnd`:
  near the node, a point at which one node coordinate is not `0` lies in the source of the
  product chart of that end.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], proof of Theorem 5.6.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

section UniqueCoordLocus

open Filter Function OnePoint Topology

variable {L : Type*} [Fintype L]

/-- **Near a common zero of two partner coordinates, off the zero of the first, the locus
`uniqueCoordLocus`.** Let `t = c, b, a` and `t' = c, d, a` be triples of labels with
`d ≠ b`, let `q` be the quadruple `some a, some d, some c, none`, and let `x` be a point of
`Moduli (Option L)` whose values at `t.snocNone = some c, some b, some a, none` and at `q`
both vanish. Suppose that every label `i` has, at `x`, a normalized coordinate other than `0`
with respect to `some c, some b, some a`, or one other than `∞` with respect to
`some c, some d, some a`. Then near `x`, every point at which the value at `t.snocNone` is not
`0` lies in `uniqueCoordLocus t`.

For a label of the second kind, the coordinate with respect to `some c, some b, some a` is
`z w s` wherever `z`, `w` and `s` are finite, where `z` and `w` are the values at `t.snocNone`
and at `q`, and `s` is the coordinate with respect to `some c, some d, some a`
(`apply_eq_coe_mul`); near `x`, `w s` is near `0`. -/
theorem eventually_mem_uniqueCoordLocus {x : Moduli (Option L)} {t t' : Fin 3 ↪ L} {d : L}
    {q : Fin 4 ↪ Option L} (hd : d ≠ t 1) (ht' : ⇑t' = ![t 0, d, t 2])
    (hq : ⇑q = ![Option.some (t 2), Option.some d, Option.some (t 0), none])
    (hz : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone = (0 : ℂ))
    (hw : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) q = (0 : ℂ))
    (hx : ∀ i : L, normalizedCoords (x : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (t.trans Embedding.some) (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some)
        (Option.some i) ≠ ∞) :
    ∀ᶠ y : Moduli (Option L) in 𝓝 x, (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ (0 : ℂ) →
      y ∈ uniqueCoordLocus t := by
  set N : (Fin 3 ↪ L) → Moduli (Option L) → Option L → OnePoint ℂ := fun s y ↦
    normalizedCoords (y : (Fin 4 ↪ Option L) → OnePoint ℂ) (s.trans Embedding.some) with hN
  have hc (s : Fin 3 ↪ L) (k : Option L) : Continuous fun y ↦ N s y k :=
    (continuous_apply k).comp ((continuous_normalizedCoords _).comp continuous_subtypeVal)
  have hnone (y : Moduli (Option L)) :
      N t y none = (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone := by
    simp only [hN]
    rw [normalizedCoords_of_notMem _ t.none_notMem_range_trans_some,
      ← Embedding.snocNone_def]
  have hsome {s : Fin 3 ↪ L} {i : L} (hi : i ∉ Set.range s) :
      Option.some i ∉ Set.range (s.trans Embedding.some) := by
    rintro ⟨k, hk⟩
    exact hi ⟨k, Option.some_injective _ hk⟩
  have hself (s : Fin 3 ↪ L) (y : Moduli (Option L)) (k : Fin 3) :
      N s y (Option.some (s k)) = ![((0 : ℂ) : OnePoint ℂ), (1 : ℂ), ∞] k :=
    normalizedCoords_apply_self _ (s.trans Embedding.some) k
  replace hx (i : L) : N t x (Option.some i) ≠ (0 : ℂ) ∨ N t' x (Option.some i) ≠ ∞ := hx i
  have hd' : d ∉ Set.range t := by
    have h0 : t' 0 ≠ t' 1 := t'.injective.ne (by decide)
    have h2 : t' 2 ≠ t' 1 := t'.injective.ne (by decide)
    simp only [ht', Matrix.cons_val] at h0 h2
    rintro ⟨k, rfl⟩
    fin_cases k
    exacts [h0 rfl, hd rfl, h2 rfl]
  have hzc := (Moduli.continuous_coe_apply t.snocNone).continuousAt (x := x)
  have hqc := (Moduli.continuous_coe_apply q).continuousAt (x := x)
  -- The quadruple `some c, none, some a, some d`, whose two pairs give the value at `q`.
  set q₂ : Fin 4 ↪ Option L := (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans q
  have hq₂ : ⇑q₂ = ![q 2, q 3, q 0, q 1] := by
    ext k
    fin_cases k <;> simp [q₂, Equiv.swap_apply_of_ne_of_ne]
  have key (i : L) : ∀ᶠ y : Moduli (Option L) in 𝓝 x,
      (y : (Fin 4 ↪ Option L) → OnePoint ℂ) t.snocNone ≠ (0 : ℂ) →
      N t y (Option.some i) ≠ N t y none := by
    by_cases hA : N t x (Option.some i) = (0 : ℂ)
    swap
    · filter_upwards [((hc t (Option.some i)).continuousAt.ne_iff_eventually_ne
        (hc t none).continuousAt).1 (by rwa [hnone, hz])] with y hy _ using hy
    by_cases hi : i ∈ Set.range t
    · obtain ⟨k, rfl⟩ := hi
      fin_cases k
      · filter_upwards with y hy0
        rw [hnone]
        simpa [hself] using hy0.symm
      · simp [hself] at hA
      · simp [hself] at hA
    obtain ⟨s₀, hs₀⟩ := ne_infty_iff_exists.1 ((hx i).resolve_left (not_not.2 hA))
    -- Near `x`, the value at `q` is near `0` and the coordinate of `i` with respect to
    -- `some c, some d, some a` is near `s₀`, so their product is not `1`.
    have hU : ∀ᶠ y : Moduli (Option L) in 𝓝 x, ∀ v s : ℂ,
        (y : (Fin 4 ↪ Option L) → OnePoint ℂ) q = v →
        N t' y (Option.some i) = s → v * s ≠ 1 := by
      have hopen : IsOpen {p : ℂ × ℂ | p.1 * p.2 ≠ 1} :=
        isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
      have hmem : Prod.map ((↑) : ℂ → OnePoint ℂ) (↑) '' {p : ℂ × ℂ | p.1 * p.2 ≠ 1} ∈
          𝓝 ((x : (Fin 4 ↪ Option L) → OnePoint ℂ) q, N t' x (Option.some i)) := by
        rw [hw, ← hs₀]
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).isOpenMap _ hopen).mem_nhds
          ⟨(0, s₀), by simp, rfl⟩
      filter_upwards [(hqc.prodMk (hc t' (Option.some i)).continuousAt).preimage_mem_nhds hmem]
        with y hy v s hv hs
      obtain ⟨⟨v', s'⟩, hp, he⟩ := hy
      simp only [Prod.map, Prod.mk.injEq, hv, hs, coe_eq_coe] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
    filter_upwards [hU, hzc.eventually_ne (by rw [hz]; exact coe_ne_infty _),
      hqc.eventually_ne (by rw [hw]; exact coe_ne_infty _),
      (hc t' (Option.some i)).continuousAt.eventually_ne (by rw [← hs₀]; exact coe_ne_infty _)]
      with y hU hz' hq' hs' hy0
    obtain ⟨u, hu⟩ := ne_infty_iff_exists.1 hz'
    obtain ⟨v, hv⟩ := ne_infty_iff_exists.1 hq'
    obtain ⟨s, hs⟩ := ne_infty_iff_exists.1 hs'
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hy0 hu.symm
    -- The value at `some c, some b, some a, Option.some d` is `u * v`.
    have hT : (y : (Fin 4 ↪ Option L) → OnePoint ℂ)
        (Fin.Embedding.snoc (t.trans Embedding.some) (hsome hd')) = (u * v : ℂ) := by
      refine apply_eq_coe_mul y.property (c := Option.some (t 0)) (b := Option.some (t 1))
        (a := Option.some (t 2))
        (d := none) (e := Option.some d) (q₂ := q₂) ?_ ?_ ?_ hu.symm
        (hv ▸ apply_eq_apply_of_coe_eq_swap_pairs y.property hq₂)
      · ext k
        fin_cases k <;> simp
      · rw [hq₂, hq]
        simp
      · rw [Fin.Embedding.coe_snoc_three]
        simp
    have hNi : N t y (Option.some i) = (u * v * s : ℂ) := by
      by_cases hid : i = d
      · subst hid
        have h1 : N t' y (Option.some (t' 1)) = (1 : ℂ) := hself t' y 1
        rw [show t' 1 = i by simp [ht']] at h1
        rw [h1, coe_eq_coe] at hs
        simp only [hs, mul_one, hN]
        rw [normalizedCoords_of_notMem _ (hsome hd'), hT]
      have hi' : i ∉ Set.range t' := by
        rintro ⟨k, rfl⟩
        fin_cases k
        exacts [hi ⟨0, by simp [ht']⟩, hid (by simp [ht']), hi ⟨2, by simp [ht']⟩]
      simp only [hN]
      rw [normalizedCoords_of_notMem _ (hsome hi)]
      refine apply_eq_coe_mul y.property (c := Option.some (t 0)) (b := Option.some (t 1))
        (a := Option.some (t 2))
        (d := Option.some d) (e := Option.some i)
        (q₂ := Fin.Embedding.snoc (t'.trans Embedding.some)
          (hsome hi')) ?_ ?_ ?_ hT ?_
      · rw [Fin.Embedding.coe_snoc_three]
        simp
      · rw [Fin.Embedding.coe_snoc_three]
        simp [ht']
      · rw [Fin.Embedding.coe_snoc_three]
        simp
      · rw [hs]
        exact (normalizedCoords_of_notMem _ (hsome hi')).symm
    rw [hNi, hnone, ← hu, Ne, coe_eq_coe, mul_assoc, mul_eq_left₀ hu0]
    exact hU v s hv.symm hs.symm
  filter_upwards [eventually_all.2 key] with y hy hy0
  rw [mem_uniqueCoordLocus_iff]
  intro i hi _ _
  exact (hy i hy0 hi).elim

end UniqueCoordLocus

namespace TreeCurve

namespace ChartLabels

open Filter Function OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} (l : C.ChartLabels) (f : C.Flag)

/-! ### The two triples of labels -/

/-- The labels `c, b, a` of a node `f` with `l.quad f = a, b, c, d`, which normalize the first
end of `f`. -/
def nodeTripleFst : Fin 3 ↪ L :=
  (⟨![2, 1, 0], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)

/-- The labels `a, d, c` of a node `f` with `l.quad f = a, b, c, d`, which normalize the second
end of `f`. -/
def nodeTripleSnd : Fin 3 ↪ L :=
  (⟨![0, 3, 2], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)

/-- The triple of the first end of `f` is `l.quad f 2, l.quad f 1, l.quad f 0`. -/
@[simp]
theorem coe_nodeTripleFst : ⇑(l.nodeTripleFst f) = ![l.quad f 2, l.quad f 1, l.quad f 0] := by
  ext i
  fin_cases i <;> rfl

/-- The triple of the second end of `f` is `l.quad f 0, l.quad f 3, l.quad f 2`. -/
@[simp]
theorem coe_nodeTripleSnd : ⇑(l.nodeTripleSnd f) = ![l.quad f 0, l.quad f 3, l.quad f 2] := by
  ext i
  fin_cases i <;> rfl

/-! ### The node coordinates -/

variable [Fintype L]

/-- **The coordinate of the universal curve on the first end of a node.** For a node `f` with
`l.quad f = a, b, c, d`, the cross ratio of a point of `Moduli (Option L)` at the quadruple
`some c, some b, some a, none`: the image of the moving point `none` under the Möbius map that
sends the marks of `a`, `b`, `c` to `∞`, `1`, `0`. -/
noncomputable def nodeCoordFst (x : Moduli (Option L)) : OnePoint ℂ :=
  (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleFst f).snocNone

theorem nodeCoordFst_def (x : Moduli (Option L)) :
    l.nodeCoordFst f x = (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleFst f).snocNone :=
  (rfl)

/-- **The coordinate of the universal curve on the second end of a node.** For a node `f` with
`l.quad f = a, b, c, d`, the cross ratio of a point of `Moduli (Option L)` at the quadruple
`some a, some d, some c, none`: the image of the moving point `none` under the Möbius map that
sends the marks of `c`, `d`, `a` to `∞`, `1`, `0`. -/
noncomputable def nodeCoordSnd (x : Moduli (Option L)) : OnePoint ℂ :=
  (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleSnd f).snocNone

theorem nodeCoordSnd_def (x : Moduli (Option L)) :
    l.nodeCoordSnd f x = (x : (Fin 4 ↪ Option L) → OnePoint ℂ) (l.nodeTripleSnd f).snocNone :=
  (rfl)

/-- The first node coordinate is continuous on the universal curve. -/
theorem continuous_nodeCoordFst : Continuous (l.nodeCoordFst f) :=
  Moduli.continuous_coe_apply _

/-- The second node coordinate is continuous on the universal curve. -/
theorem continuous_nodeCoordSnd : Continuous (l.nodeCoordSnd f) :=
  Moduli.continuous_coe_apply _

/-! ### The product of the node coordinates -/

/-- **The product of the node coordinates is the gluing parameter.** If the two node coordinates
of a point `x` of the universal curve at a node `f` are finite, `u` and `v`, then the cross
ratio of the base point `proj h x` at the quadruple `l.coordQuad (.node l f)` of the gluing
parameter of `f` is `u * v`. -/
theorem proj_coordQuad_node_eq_coe_mul (h : 3 ≤ Fintype.card L) {x : Moduli (Option L)}
    {u v : ℂ} (hu : l.nodeCoordFst f x = u) (hv : l.nodeCoordSnd f x = v) :
    (proj h x : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node l f)) = (u * v : ℂ) := by
  -- The quadruple `some c, none, some a, some d`, whose two pairs give `nodeCoordSnd`.
  set q : Fin 4 ↪ Option L :=
    (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding.trans (l.nodeTripleSnd f).snocNone
  have hq : ⇑q =
      ![Option.some (l.quad f 2), none, Option.some (l.quad f 0), Option.some (l.quad f 3)] := by
    ext i
    fin_cases i <;> simp [q, Equiv.swap_apply_of_ne_of_ne]
  have hv' : (x : (Fin 4 ↪ Option L) → OnePoint ℂ) q = v := by
    rw [← hv, nodeCoordSnd_def]
    refine apply_eq_apply_of_coe_eq_swap_pairs x.property ?_
    ext i
    fin_cases i <;> simp [hq]
  rw [proj_apply]
  refine apply_eq_coe_mul x.property (c := Option.some (l.quad f 2)) (b := Option.some (l.quad f 1))
    (a := Option.some (l.quad f 0)) (d := none) (e := Option.some (l.quad f 3)) ?_ hq ?_ hu hv'
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-! ### At the node -/

variable [DecidableEq L] (hC : C.IsStable)

/-- **The first node coordinate vanishes at the node.** At the point of the universal curve over
the class of `C` given by the node of `f`, `l.nodeCoordFst f` is `0`: on the first end of `f`,
the moving point and the mark of `c` both project to the point of `f`. -/
theorem nodeCoordFst_fiberHomeomorph_nodeOfFlag :
    l.nodeCoordFst f (fiberHomeomorph hC (nodeOfFlag C.data f)) = (0 : ℂ) := by
  have h01 := (l.pointToward_fst_quad_one_ne_fstPoint f).symm
  have h02 := (l.pointToward_fst_quad_zero_ne_fstPoint f).symm
  have h12 := l.pointToward_fst_quad_zero_ne_one f
  rw [nodeCoordFst_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (v := C.data.fst f)]
  · simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two,
      pointTowardPoint_nodeOfFlag_fst]
    exact OnePoint.crossRatio_fourth_eq_first h01 h02 h12.symm
  · refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two]
    exact ⟨h01, h02, h12.symm⟩

/-- **The second node coordinate vanishes at the node.** At the point of the universal curve over
the class of `C` given by the node of `f`, `l.nodeCoordSnd f` is `0`: on the second end of `f`,
the moving point and the mark of `a` both project to the point of `f`. -/
theorem nodeCoordSnd_fiberHomeomorph_nodeOfFlag :
    l.nodeCoordSnd f (fiberHomeomorph hC (nodeOfFlag C.data f)) = (0 : ℂ) := by
  have h01 := (l.pointToward_snd_quad_three_ne_sndPoint f).symm
  have h02 := (l.pointToward_snd_quad_two_ne_sndPoint f).symm
  have h12 := l.pointToward_snd_quad_two_ne_three f
  rw [nodeCoordSnd_def, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ (v := C.data.snd f)]
  · simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero,
      pointTowardPoint_nodeOfFlag_snd]
    exact OnePoint.crossRatio_fourth_eq_first h01 h02 h12.symm
  · refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero]
    exact ⟨h01, h02, h12.symm⟩

/-- **The node coordinates are finite near the node** (first coordinate). -/
theorem eventually_nodeCoordFst_ne_infty :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordFst f y ≠ ∞ :=
  (l.continuous_nodeCoordFst f).continuousAt.eventually_ne <| by
    rw [l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC]
    exact coe_ne_infty _

/-- **The node coordinates are finite near the node** (second coordinate). -/
theorem eventually_nodeCoordSnd_ne_infty :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordSnd f y ≠ ∞ :=
  (l.continuous_nodeCoordSnd f).continuousAt.eventually_ne <| by
    rw [l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC]
    exact coe_ne_infty _

/-- **Near the node, off the zero of the first node coordinate, the product chart of the first
end applies.** Near the point of the universal curve over the class of `C` given by the node of
`f`, every point at which `l.nodeCoordFst f` is not `0` lies in the source of the product chart
`fibreCoordChart h (l.nodeTripleFst f)`. -/
theorem eventually_mem_fibreCoordChart_source_nodeTripleFst (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordFst f y ≠ (0 : ℂ) → y ∈ (fibreCoordChart h (l.nodeTripleFst f)).source := by
  -- The labels `c, d, a`, which normalize the second end of `f`.
  set t' : Fin 3 ↪ L := (⟨![2, 3, 0], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)
  have ht' : ⇑t' = ![l.quad f 2, l.quad f 3, l.quad f 0] := by
    ext k
    fin_cases k <;> rfl
  have hv : Injective fun k ↦ C.pointToward (C.data.fst f) (l.nodeTripleFst f k) := by
    refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleFst, Matrix.cons_val, l.pointToward_fst_quad_two]
    exact ⟨(l.pointToward_fst_quad_one_ne_fstPoint f).symm,
      (l.pointToward_fst_quad_zero_ne_fstPoint f).symm, (l.pointToward_fst_quad_zero_ne_one f).symm⟩
  have hv' : Injective fun k ↦ C.pointToward (C.data.snd f) (t' k) := by
    refine Fin.injective_three_iff.2 ?_
    simp only [ht', Matrix.cons_val, l.pointToward_snd_quad_zero]
    exact ⟨l.pointToward_snd_quad_two_ne_three f, l.pointToward_snd_quad_two_ne_sndPoint f,
      l.pointToward_snd_quad_three_ne_sndPoint f⟩
  have hx (i : L) : normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) ((l.nodeTripleFst f).trans Embedding.some)
        (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some) (Option.some i) ≠ ∞ := by
    rw [← normalizedCoords_proj h, ← normalizedCoords_proj h, proj_fiberHomeomorph,
      coe_toModuli]
    refine (not_and_or.1 (C.not_pointToward_fst_eq_and_pointToward_snd_eq f i)).imp
      (fun h₁ h₀ ↦ h₁ ?_) (fun h₂ h₀ ↦ h₂ ?_)
    · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq hv i (l.nodeTripleFst f 0)).2
        (by rw [h₀, normalizedCoords_apply_self]; rfl)]
      simp [l.pointToward_fst_quad_two]
    · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq hv' i (t' 2)).2
        (by rw [h₀, normalizedCoords_apply_self]; rfl)]
      simp [ht', l.pointToward_snd_quad_zero]
  filter_upwards [eventually_mem_uniqueCoordLocus (t' := t') (d := l.quad f 3)
      (q := (l.nodeTripleSnd f).snocNone) (by simp [(l.quad f).injective.ne_iff]) (by simp [ht'])
      (by ext k; fin_cases k <;> simp)
      ((l.nodeCoordFst_def f _).symm.trans (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC))
      ((l.nodeCoordSnd_def f _).symm.trans (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC))
      hx, l.eventually_nodeCoordFst_ne_infty f hC] with y hy hinf hy0
  exact (mem_fibreCoordChart_source_iff h _).2 ⟨hy hy0, hinf⟩

/-- **Near the node, off the zero of the second node coordinate, the product chart of the second
end applies.** Near the point of the universal curve over the class of `C` given by the node of
`f`, every point at which `l.nodeCoordSnd f` is not `0` lies in the source of the product chart
`fibreCoordChart h (l.nodeTripleSnd f)`. -/
theorem eventually_mem_fibreCoordChart_source_nodeTripleSnd (h : 3 ≤ Fintype.card L) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      l.nodeCoordSnd f y ≠ (0 : ℂ) → y ∈ (fibreCoordChart h (l.nodeTripleSnd f)).source := by
  -- The labels `a, b, c`, which normalize the first end of `f`.
  set t' : Fin 3 ↪ L := (⟨![0, 1, 2], by decide⟩ : Fin 3 ↪ Fin 4).trans (l.quad f)
  have ht' : ⇑t' = ![l.quad f 0, l.quad f 1, l.quad f 2] := by
    ext k
    fin_cases k <;> rfl
  have hv : Injective fun k ↦ C.pointToward (C.data.snd f) (l.nodeTripleSnd f k) := by
    refine Fin.injective_three_iff.2 ?_
    simp only [coe_nodeTripleSnd, Matrix.cons_val, l.pointToward_snd_quad_zero]
    exact ⟨(l.pointToward_snd_quad_three_ne_sndPoint f).symm,
      (l.pointToward_snd_quad_two_ne_sndPoint f).symm, (l.pointToward_snd_quad_two_ne_three f).symm⟩
  have hv' : Injective fun k ↦ C.pointToward (C.data.fst f) (t' k) := by
    refine Fin.injective_three_iff.2 ?_
    simp only [ht', Matrix.cons_val, l.pointToward_fst_quad_two]
    exact ⟨l.pointToward_fst_quad_zero_ne_one f, l.pointToward_fst_quad_zero_ne_fstPoint f,
      l.pointToward_fst_quad_one_ne_fstPoint f⟩
  have hx (i : L) : normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) ((l.nodeTripleSnd f).trans Embedding.some)
        (Option.some i) ≠ (0 : ℂ) ∨
      normalizedCoords (fiberHomeomorph hC (nodeOfFlag C.data f) :
        (Fin 4 ↪ Option L) → OnePoint ℂ) (t'.trans Embedding.some) (Option.some i) ≠ ∞ := by
    rw [← normalizedCoords_proj h, ← normalizedCoords_proj h, proj_fiberHomeomorph,
      coe_toModuli]
    refine (not_and_or.1 (C.not_pointToward_fst_eq_and_pointToward_snd_eq f i)).symm.imp
      (fun h₂ h₀ ↦ h₂ ?_) (fun h₁ h₀ ↦ h₁ ?_)
    · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq hv i (l.nodeTripleSnd f 0)).2
        (by rw [h₀, normalizedCoords_apply_self]; rfl)]
      simp [l.pointToward_snd_quad_zero]
    · rw [(pointToward_eq_pointToward_iff_normalizedCoords_eq hv' i (t' 2)).2
        (by rw [h₀, normalizedCoords_apply_self]; rfl)]
      simp [ht', l.pointToward_fst_quad_two]
  filter_upwards [eventually_mem_uniqueCoordLocus (t' := t') (d := l.quad f 1)
      (q := (l.nodeTripleFst f).snocNone) (by simp [(l.quad f).injective.ne_iff]) (by simp [ht'])
      (by ext k; fin_cases k <;> simp)
      ((l.nodeCoordSnd_def f _).symm.trans (l.nodeCoordSnd_fiberHomeomorph_nodeOfFlag f hC))
      ((l.nodeCoordFst_def f _).symm.trans (l.nodeCoordFst_fiberHomeomorph_nodeOfFlag f hC))
      hx, l.eventually_nodeCoordSnd_ne_infty f hC] with y hy hinf hy0
  exact (mem_fibreCoordChart_source_iff h _).2 ⟨hy hy0, hinf⟩

end ChartLabels

open Filter OnePoint Topology TauCeti NodalGluing

variable {L : Type*} {C : TreeCurve L} [Fintype L] [DecidableEq L]

/-- **The local model of the universal curve at a node.** Near the point of the universal curve
over the class of a stable tree `C` given by the node of `f`, the product of the values in `ℂ` of
the two node coordinates, read through the affine chart of the Riemann sphere, is the coordinate
of the base point in the cross-ratio chart at `C` that is the gluing parameter of `f`. That the
two coordinates are finite there is `ChartLabels.eventually_nodeCoordFst_ne_infty` and
`ChartLabels.eventually_nodeCoordSnd_ne_infty`. -/
theorem eventually_affineChart_nodeCoordFst_mul_nodeCoordSnd (hC : C.IsStable) (f : C.Flag) :
    ∀ᶠ y in 𝓝 (fiberHomeomorph hC (nodeOfFlag C.data f) : Moduli (Option L)),
      affineChart ((C.chartLabels hC).nodeCoordFst f y) *
          affineChart ((C.chartLabels hC).nodeCoordSnd f y) =
        C.crossRatioChart hC (proj (C.three_le_card_of_isStable hC) y)
          ((C.chartLabels hC).coordIndexEquiv (.node _ f)) := by
  filter_upwards [(C.chartLabels hC).eventually_nodeCoordFst_ne_infty f hC,
    (C.chartLabels hC).eventually_nodeCoordSnd_ne_infty f hC] with y h₁ h₂
  rw [crossRatioChart_coordIndexEquiv, (C.chartLabels hC).proj_coordQuad_node_eq_coe_mul f _
    (coe_affineChart_of_ne_infty h₁).symm (coe_affineChart_of_ne_infty h₂).symm,
    affineChart_coe]

end TreeCurve

end StableCurve

end SymplecticGeometry

end
