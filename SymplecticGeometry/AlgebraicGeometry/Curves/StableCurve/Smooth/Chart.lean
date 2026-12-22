/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction

/-!
# The labels of the cross-ratio chart at a stable tree

Near the class of a stable tree of spheres `C`, the moduli space of stable curves is charted by
cross ratios of the marks, as in McDuff–Salamon [McDuffSalamon2012], Appendix D. This file
chooses the labels that these cross ratios are read from.

* For each component `v`, three labels whose marks project onto `v` at pairwise distinct points.
  They normalize the sphere of `v`, and the positions of the other special points of `v` in this
  normalization are the coordinates along the stratum of `C`.
* For each node `f`, four labels `a, b, c, d`: the marks of `a` and `b` project onto the first
  end `C.data.fst f` of `f` at two distinct points other than the point of `f`, and those of `c`
  and `d` project onto the second end `C.data.snd f` at two distinct points other than the point
  of `f`. So `f` is the only node that separates `{a, b}` from `{c, d}`, and the cross ratio of
  the four marks is the gluing parameter of `f`. On the first end, the marks of `c` and `d` both
  project to the point of `f` (`TreeCurve.ChartLabels.pointToward_fst_quad_two`,
  `TreeCurve.ChartLabels.pointToward_fst_quad_three`), which makes that cross ratio vanish at `C`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.ChartLabels`: a choice of such triples and
  quadruples of labels for a tree of spheres, with the properties above.
* `SymplecticGeometry.StableCurve.TreeCurve.chartLabels`: a fixed choice of chart labels for a
  stable tree.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_pointToward_ne_ne_flagPointToward`: on a
  component of a stable tree, two marks project to distinct points that are not the flag point
  toward a given other component.
* `SymplecticGeometry.StableCurve.TreeCurve.nonempty_chartLabels`: a stable tree has chart labels.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Function

variable {L : Type*} {C : TreeCurve L}

/-- **Two marks beyond the other branches of a component.** On a component `u` of a stable tree
and for a component `w ≠ u`, there are two labels whose marks project onto `u` at distinct points,
neither of which is the flag point on `u` toward `w`. -/
theorem exists_pointToward_ne_ne_flagPointToward [Fintype L] (hC : C.IsStable) {u w : C.V}
    (huw : u ≠ w) : ∃ i j : L, C.pointToward u i ≠ C.pointToward u j ∧
      C.pointToward u i ≠ C.flagPointToward u w ∧ C.pointToward u j ≠ C.flagPointToward u w := by
  set s := C.marking.specialPoints u
  have hmem : C.flagPointToward u w ∈ s := flagPointToward_mem_specialPoints huw.symm
  have h3 : 2 < s.encard := C.isStable_iff_forall_two_lt_encard.1 hC u
  have h2 : 1 < (s \ {C.flagPointToward u w}).encard := by
    rw [← Set.encard_sdiff_singleton_add_one hmem] at h3
    by_contra h
    exact absurd h3 (not_lt.2 ((add_le_add_left (not_lt.1 h) 1).trans_eq one_add_one_eq_two))
  obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.1 h2
  obtain ⟨i, hi⟩ := exists_pointToward_eq hC hx.1
  obtain ⟨j, hj⟩ := exists_pointToward_eq hC hy.1
  exact ⟨i, j, hi ▸ hj ▸ hxy, hi ▸ hx.2, hj ▸ hy.2⟩

variable (C) in
/-- **The labels of the cross-ratio chart at a tree of spheres.** For each component `v`, three
labels `triple v` whose marks project onto `v` at pairwise distinct points; for each node `f`,
four labels `quad f` such that the marks of `quad f 0` and `quad f 1` project onto the first end
`C.data.fst f` at distinct points other than the flag point of `f`, and those of `quad f 2` and
`quad f 3` project onto the second end `C.data.snd f` at distinct points other than the flag
point of `f`. A stable tree has such labels (`nonempty_chartLabels`). -/
structure ChartLabels where
  /-- The three labels that normalize the sphere of a component. -/
  triple : C.V → Fin 3 ↪ L
  /-- The marks of the three labels of `v` project onto `v` at pairwise distinct points. -/
  injective_pointToward_triple (v : C.V) : Injective fun k ↦ C.pointToward v (triple v k)
  /-- The four labels whose cross ratio is the gluing parameter of a node. -/
  quad : C.Flag → Fin 4 ↪ L
  /-- The marks of the first two labels of `f` project to distinct points of the first end. -/
  pointToward_fst_quad_zero_ne_one (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 0) ≠ C.pointToward (C.data.fst f) (quad f 1)
  /-- The mark of the first label of `f` does not project onto the first end at the flag point
  of `f`. -/
  pointToward_fst_quad_zero_ne (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 0) ≠ C.flagPointToward (C.data.fst f) (C.data.snd f)
  /-- The mark of the second label of `f` does not project onto the first end at the flag point
  of `f`. -/
  pointToward_fst_quad_one_ne (f : C.Flag) :
    C.pointToward (C.data.fst f) (quad f 1) ≠ C.flagPointToward (C.data.fst f) (C.data.snd f)
  /-- The marks of the last two labels of `f` project to distinct points of the second end. -/
  pointToward_snd_quad_two_ne_three (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 2) ≠ C.pointToward (C.data.snd f) (quad f 3)
  /-- The mark of the third label of `f` does not project onto the second end at the flag point
  of `f`. -/
  pointToward_snd_quad_two_ne (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 2) ≠ C.flagPointToward (C.data.snd f) (C.data.fst f)
  /-- The mark of the fourth label of `f` does not project onto the second end at the flag point
  of `f`. -/
  pointToward_snd_quad_three_ne (f : C.Flag) :
    C.pointToward (C.data.snd f) (quad f 3) ≠ C.flagPointToward (C.data.snd f) (C.data.fst f)

namespace ChartLabels

variable (l : C.ChartLabels) (f : C.Flag)

/-- The mark of the third label of a node projects onto the first end at the flag point of the
node. -/
theorem pointToward_fst_quad_two :
    C.pointToward (C.data.fst f) (l.quad f 2) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (l.pointToward_snd_quad_two_ne f)

/-- The mark of the fourth label of a node projects onto the first end at the flag point of the
node. -/
theorem pointToward_fst_quad_three :
    C.pointToward (C.data.fst f) (l.quad f 3) =
      C.flagPointToward (C.data.fst f) (C.data.snd f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (l.pointToward_snd_quad_three_ne f)

/-- The mark of the first label of a node projects onto the second end at the flag point of the
node. -/
theorem pointToward_snd_quad_zero :
    C.pointToward (C.data.snd f) (l.quad f 0) =
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f)
    (l.pointToward_fst_quad_zero_ne f)

/-- The mark of the second label of a node projects onto the second end at the flag point of the
node. -/
theorem pointToward_snd_quad_one :
    C.pointToward (C.data.snd f) (l.quad f 1) =
      C.flagPointToward (C.data.snd f) (C.data.fst f) :=
  pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f)
    (l.pointToward_fst_quad_one_ne f)

end ChartLabels

/-- **A stable tree has chart labels.** Each component of a stable tree is seen by three labels
(`exists_embedding_injective_pointToward`), and each end of a node has two special points other
than the point of the node, each the projection of a mark
(`exists_pointToward_ne_ne_flagPointToward`). -/
theorem nonempty_chartLabels [Fintype L] (hC : C.IsStable) : Nonempty C.ChartLabels := by
  choose t ht using exists_embedding_injective_pointToward hC
  choose a b hab ha hb using fun f : C.Flag ↦
    exists_pointToward_ne_ne_flagPointToward hC (data_fst_ne_data_snd f)
  choose c d hcd hc hd using fun f : C.Flag ↦
    exists_pointToward_ne_ne_flagPointToward hC (data_fst_ne_data_snd f).symm
  -- A label whose mark projects onto the second end away from the node projects onto the first
  -- end at the flag point of the node, so it differs from `a f` and `b f`.
  have hc' f := pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (hc f)
  have hd' f := pointToward_eq_flagPointToward_of_pointToward_ne (data_fst_ne_data_snd f).symm
    (hd f)
  have hq f : Injective ![a f, b f, c f, d f] := by
    have hab' : a f ≠ b f := fun h ↦ hab f (h ▸ rfl)
    have hcd' : c f ≠ d f := fun h ↦ hcd f (h ▸ rfl)
    have hac : a f ≠ c f := fun h ↦ ha f (h ▸ hc' f)
    have had : a f ≠ d f := fun h ↦ ha f (h ▸ hd' f)
    have hbc : b f ≠ c f := fun h ↦ hb f (h ▸ hc' f)
    have hbd : b f ≠ d f := fun h ↦ hb f (h ▸ hd' f)
    intro m n hmn
    fin_cases m <;> fin_cases n <;> simp_all
  exact ⟨⟨t, ht, fun f ↦ ⟨_, hq f⟩, hab, ha, hb, hcd, hc, hd⟩⟩

variable (C) in
/-- **The chart labels of a stable tree.** A fixed choice of the triples and quadruples of labels
that the cross-ratio chart at the stable tree `C` reads its coordinates from. -/
noncomputable def chartLabels [Fintype L] (hC : C.IsStable) : C.ChartLabels :=
  Classical.choice (nonempty_chartLabels hC)

end TreeCurve

end StableCurve

end SymplecticGeometry

end
