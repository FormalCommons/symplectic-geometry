/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.TrivializationOfSection
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Gluing
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Gluing
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The sphere bundle of a clutching line bundle, read over the discs and over their complement

Let `φ i` be finitely many coordinate discs of a surface `M` with pairwise disjoint closed discs,
`k i` integers, and `V` the clutching line bundle `clutchingLineBundle φ k hdisj`: the line bundle
glued from the trivial bundles over each open disc (the chart `some i`) and over the complement
of the closed discs of radius `1 / 2` (the chart `none`), by `v ↦ e^{ik_iθ} v` from the second
chart to the first. Suppose that `V` is smooth, as it is when the coordinates of the `φ i` are
smooth on their ranges (`SymplecticGeometry.Bundle.isContMDiff_clutchingLineBundle`). Give `V` a
smooth Hermitian metric, such as `clutchingMetric`, let `P` be its principal `Circle`-bundle of
unitary frames, and let the circle act on `OnePoint ℂ` by the rotations `u • z = u⁻¹ * z`
(`OnePoint.circleAction`).

The vector of `V x` that the chart `a` reads as `1`, normalized for the metric, is a unitary frame
(`SymplecticGeometry.Bundle.clutchingUnitFrame φ k hdisj a`); it is a smooth local section of `P`
over the base set of the chart (`SymplecticGeometry.Bundle.contMDiffOn_clutchingUnitFrame`, from
`SymplecticGeometry.Bundle.contMDiffOn_normalizedFrame`). The trivialization of
`P ×_{S¹} OnePoint ℂ` that it gives (`TauCeti.AssociatedBundle.trivializationOfSection`), read on
the charted total space, is `SymplecticGeometry.Bundle.clutchingSphereTrivialization φ k hdisj a`;
it and its inverse are smooth. On the overlap of the chart `none` with the chart `some i`, the
frame of `some i` is the frame of `none` turned by `e^{-ik_iθ}`
(`SymplecticGeometry.Bundle.clutchingUnitFrame_some_eq_smul`), so the coordinate change from the
trivialization over the complement to the one over the disc `i` is the rotation by `e^{ik_iθ}`
(`SymplecticGeometry.Bundle.coordChange_clutchingSphereTrivialization`), and the one back is the
rotation by `e^{-ik_iθ}`. These are the trivializations and the clutching maps that
`exists_diffeomorph_of_homotopic_clutching` of `SphereBundle/Gluing.lean` takes. One disc is the
case `ι = Unit`.

## Main definitions

* `SymplecticGeometry.Bundle.clutchingUnitFrame φ k hdisj a x`: the unitary frame of `V x` given
  by the chart `a`.
* `SymplecticGeometry.Bundle.clutchingSphereTrivialization φ k hdisj a`: the trivialization, with
  fibre `OnePoint ℂ`, of `P ×_{S¹} OnePoint ℂ` over the base set of the chart `a`, given by that
  frame.

## Main results

* `SymplecticGeometry.Bundle.isContMDiff_clutchingSphereTrivialization`: these trivializations
  are smooth on their sources, with smooth inverses on their targets.
* `SymplecticGeometry.Bundle.coordChange_clutchingSphereTrivialization`: over the overlap of the
  chart `none` with the chart `some i`, the coordinate change from the first to the second is
  `v ↦ ((φ i).phase x ^ k i) • v`; `coordChange_clutchingSphereTrivialization_some_none` gives
  the inverse rotation for the other direction, and the `_eq_circleMobiusHom` forms read both as
  elements of `diffPlus` through `circleMobiusHom`.
* `SymplecticGeometry.Bundle.diffeomorphicOver_clutchingSphere_add_two`: for one disc `φ`, the
  sphere bundles of the clutching line bundles of `φ` and `n` and of `φ` and `n + 2` are
  diffeomorphic over `M`. Their clutching maps are the rotations by `e^{inθ}` and `e^{i(n+2)θ}`,
  which are joined by a smooth homotopy of Möbius maps
  (`SymplecticGeometry.exists_homotopy_circleMobiusHom_zpow_add_two` of `Sphere/Rotation.lean`),
  so `exists_diffeomorph_of_homotopic_clutching` applies, with the disc `‖z‖ < 1` and the collar
  `1 / 2 < ‖z‖ < 1`.
* `SymplecticGeometry.Bundle.diffeomorphicOver_clutchingSphere_of_modEq`: the same when the two
  numbers are only congruent modulo `2`, by steps of two.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (bundles over a surface described by trivializations over a disc and over its complement) and
  §6.2 (the sphere bundles `P ×_{S¹} S²`).
-/

public section

noncomputable section

open Bundle Function Module MulOpposite Set TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff VectorBundle.ComplexToReal

namespace SymplecticGeometry.Bundle

open scoped ContMDiffHermitianMetric

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [T2Space M] {EM : Type} [NormedAddCommGroup EM]
  [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  {o : HomologicalOrientation M EM 2}

section ClutchingSphere

variable {ι : Type*} [Finite ι] (φ : ι → CoordinateDisc o) (k : ι → ℤ)
  (hdisj : Pairwise (Disjoint on fun i ↦ (φ i).disc))
  [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k hdisj).Fiber]

/-- The unitary frame of the fibre of the clutching line bundle of the discs `φ` at `x` given by
the chart `a`: the normalization, for the Hermitian metric, of the vector that the chart reads
as `1`. -/
def clutchingUnitFrame (a : Option ι) (x : M) :
    Fiber ℂ ℂ (clutchingLineBundle φ k hdisj).Fiber ℂ x :=
  normalizedFrame (F := ℂ) (((clutchingLineBundle φ k hdisj).localTriv a).symm x 1)

theorem clutchingUnitFrame_def (a : Option ι) (x : M) :
    clutchingUnitFrame φ k hdisj a x =
      normalizedFrame (F := ℂ) (((clutchingLineBundle φ k hdisj).localTriv a).symm x 1) :=
  (rfl)

/-- On the overlap of the outer chart of the clutching line bundle with the chart of the disc
`i`, the unitary frame of the chart `some i` is that of the chart `none` turned by
`e^{-ik_iθ}`. -/
theorem clutchingUnitFrame_some_eq_smul {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) :
    clutchingUnitFrame φ k hdisj (some i) x =
      op ((φ i).phase x ^ k i)⁻¹ • clutchingUnitFrame φ k hdisj none x := by
  rw [clutchingUnitFrame_def, clutchingUnitFrame_def,
    clutchingLineBundle_localTriv_some_symm _ _ hdisj hi hn 1]
  exact normalizedFrame_circle_smul _
    ((((clutchingLineBundle φ k hdisj).localTriv none).symm_apply_ne_zero_iff ℝ hn).2
      one_ne_zero)

/-- On the overlap of the outer chart of the clutching line bundle with the chart of the disc
`i`, the unitary frame of the chart `none` is that of the chart `some i` turned by
`e^{ik_iθ}`. -/
theorem clutchingUnitFrame_none_eq_smul {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) :
    clutchingUnitFrame φ k hdisj none x =
      op ((φ i).phase x ^ k i) • clutchingUnitFrame φ k hdisj (some i) x := by
  rw [clutchingUnitFrame_some_eq_smul φ k hdisj hi hn, smul_smul, ← op_mul, inv_mul_cancel,
    op_one, one_smul]

variable [IsManifold 𝓘(ℝ, EM) ∞ M] [(clutchingLineBundle φ k hdisj).IsContMDiff 𝓘(ℝ, EM) ∞]

/-- The unitary frames of a chart of the clutching line bundle of the discs `φ` form a smooth
local section of its principal `Circle`-bundle of unitary frames, over the base set of the
chart. -/
theorem contMDiffOn_clutchingUnitFrame (a : Option ι) :
    ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod (𝓡 1)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph Circle
        (Fiber ℂ ℂ (clutchingLineBundle φ k hdisj).Fiber ℂ) ⟨x, clutchingUnitFrame φ k hdisj a x⟩)
      ((clutchingLineBundle φ k hdisj).baseSet a) := by
  set V := clutchingLineBundle φ k hdisj
  have : MemTrivializationAtlas (V.localTriv a) := ⟨⟨a, rfl⟩⟩
  have hs : ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ (⟨x, (V.localTriv a).symm x 1⟩ : TotalSpace ℂ V.Fiber)) (V.baseSet a) := by
    refine ((V.localTriv a).contMDiffOn_symm.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : ℂ)))) fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · exact (V.localTriv a).mem_target.2 hx
    · exact (V.localTriv a).mk_symm hx 1
  exact contMDiffOn_normalizedFrame (b := id) (V.isOpen_baseSet a) hs
    fun x hx ↦ ((V.localTriv a).symm_apply_ne_zero_iff ℝ hx).2 one_ne_zero

/-- The unitary frames of a chart of the clutching line bundle of the discs `φ` form a continuous
local section of its principal `Circle`-bundle of unitary frames, over the base set of the
chart. -/
theorem continuousOn_clutchingUnitFrame (a : Option ι) :
    ContinuousOn (fun x ↦ TotalSpace.mk' Circle x (clutchingUnitFrame φ k hdisj a x))
      ((clutchingLineBundle φ k hdisj).baseSet a) :=
  ((ManifoldTotalSpace.homeomorph Circle _).symm.continuous.comp_continuousOn
    (contMDiffOn_clutchingUnitFrame φ k hdisj a).continuousOn).congr fun _ _ ↦
      ((ManifoldTotalSpace.homeomorph Circle _).symm_apply_apply _).symm

/-- **The trivialization of the sphere bundle of a clutching line bundle over a chart.** For the
principal `Circle`-bundle `P` of unitary frames of the clutching line bundle of the discs `φ` and
the numbers `k`, with its Hermitian metric, the trivialization, with fibre `OnePoint ℂ`, of the
projection of the charted total space of `P ×_{S¹} OnePoint ℂ` over the base set of the chart
`a`, that sends `[clutchingUnitFrame φ k hdisj a x, v]` to `(x, v)`. -/
def clutchingSphereTrivialization (a : Option ι) :
    Trivialization (OnePoint ℂ) (fun y : ManifoldTotalSpace (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k hdisj).Fiber ℂ)
        (OnePoint ℂ)) ↦
        ((ManifoldTotalSpace.homeomorph _ _).symm y).proj) :=
  (AssociatedBundle.trivializationOfSection (clutchingUnitFrame φ k hdisj a)
    ((clutchingLineBundle φ k hdisj).isOpen_baseSet a)
    (continuousOn_clutchingUnitFrame φ k hdisj a)).compHomeomorph
    (ManifoldTotalSpace.homeomorph _ _).symm

theorem clutchingSphereTrivialization_def (a : Option ι) :
    clutchingSphereTrivialization φ k hdisj a =
      (AssociatedBundle.trivializationOfSection (clutchingUnitFrame φ k hdisj a)
        ((clutchingLineBundle φ k hdisj).isOpen_baseSet a)
        (continuousOn_clutchingUnitFrame φ k hdisj a)).compHomeomorph
        (ManifoldTotalSpace.homeomorph _ _).symm :=
  (rfl)

@[simp]
theorem baseSet_clutchingSphereTrivialization (a : Option ι) :
    (clutchingSphereTrivialization φ k hdisj a).baseSet =
      (clutchingLineBundle φ k hdisj).baseSet a := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_baseSet,
    AssociatedBundle.baseSet_trivializationOfSection]

/-- The trivialization of the chart `a` sends the class `[clutchingUnitFrame φ k hdisj a x, v]`
to `(x, v)`. -/
@[simp]
theorem clutchingSphereTrivialization_apply_mk (a : Option ι) (x : M) (v : OnePoint ℂ) :
    clutchingSphereTrivialization φ k hdisj a (ManifoldTotalSpace.homeomorph _ _
      ⟨x, AssociatedBundle.mk Circle (clutchingUnitFrame φ k hdisj a x) v⟩) = (x, v) := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_apply,
    Homeomorph.symm_apply_apply, AssociatedBundle.trivializationOfSection_mk]

/-- The inverse of the trivialization of the chart `a` sends `(x, v)` to the class
`[clutchingUnitFrame φ k hdisj a x, v]`. -/
@[simp]
theorem clutchingSphereTrivialization_symm_apply (a : Option ι) (p : M × OnePoint ℂ) :
    (clutchingSphereTrivialization φ k hdisj a).toOpenPartialHomeomorph.symm p =
      ManifoldTotalSpace.homeomorph _ _
        ⟨p.1, AssociatedBundle.mk Circle (clutchingUnitFrame φ k hdisj a p.1) p.2⟩ := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_symm_apply,
    Homeomorph.symm_symm, AssociatedBundle.trivializationOfSection_symm_apply]

/-- The trivialization of the sphere bundle of a clutching line bundle over a chart is smooth on
its source, with smooth inverse on its target. -/
theorem isContMDiff_clutchingSphereTrivialization (a : Option ι) :
    (clutchingSphereTrivialization φ k hdisj a).IsContMDiff ∞ 𝓘(ℝ, EM) 𝓘(ℝ, ℂ)
      (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) := by
  rw [clutchingSphereTrivialization_def]
  exact AssociatedBundle.isContMDiff_trivializationOfSection
    (contMDiffOn_clutchingUnitFrame φ k hdisj a)

/-- **The clutching map of the sphere bundle of a clutching line bundle.** Over the overlap of the
outer chart (the complement of the closed discs, the chart `none`) with the chart of the disc `i`
(the chart `some i`), the coordinate change from the trivialization of the first to that of the
second is the rotation by `e^{ik_iθ}`, `v ↦ ((φ i).phase x ^ k i) • v`. -/
theorem coordChange_clutchingSphereTrivialization {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) (v : OnePoint ℂ) :
    (clutchingSphereTrivialization φ k hdisj none).coordChange
      (clutchingSphereTrivialization φ k hdisj (some i)) x v = ((φ i).phase x ^ k i) • v := by
  rw [clutchingSphereTrivialization_def, clutchingSphereTrivialization_def,
    Trivialization.coordChange_compHomeomorph,
    AssociatedBundle.coordChange_trivializationOfSection_of_eq_smul (hg :=
      clutchingUnitFrame_some_eq_smul φ k hdisj hi hn), inv_inv]

/-- Over the overlap of the outer chart with the chart of the disc `i`, the coordinate change
from the trivialization of the chart `some i` to that of the chart `none` is the rotation by
`e^{-ik_iθ}`, `v ↦ ((φ i).phase x ^ k i)⁻¹ • v`. -/
theorem coordChange_clutchingSphereTrivialization_some_none {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) (v : OnePoint ℂ) :
    (clutchingSphereTrivialization φ k hdisj (some i)).coordChange
      (clutchingSphereTrivialization φ k hdisj none) x v = ((φ i).phase x ^ k i)⁻¹ • v := by
  rw [clutchingSphereTrivialization_def, clutchingSphereTrivialization_def,
    Trivialization.coordChange_compHomeomorph,
    AssociatedBundle.coordChange_trivializationOfSection_of_eq_smul (hg :=
      clutchingUnitFrame_none_eq_smul φ k hdisj hi hn)]

/-- The coordinate change of `coordChange_clutchingSphereTrivialization`, as the orientation
preserving diffeomorphism of `OnePoint ℂ` that `circleMobiusHom` gives the rotation by
`e^{ik_iθ}`. -/
theorem coordChange_clutchingSphereTrivialization_eq_circleMobiusHom {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) (v : OnePoint ℂ) :
    (clutchingSphereTrivialization φ k hdisj none).coordChange
        (clutchingSphereTrivialization φ k hdisj (some i)) x v =
      (Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom ((φ i).phase x ^ k i)) :
        TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) v := by
  rw [coordChange_clutchingSphereTrivialization φ k hdisj hi hn, Subgroup.coe_inclusion,
    coe_circleMobiusHom_apply]

/-- The coordinate change of `coordChange_clutchingSphereTrivialization_some_none`, as the
orientation preserving diffeomorphism of `OnePoint ℂ` that `circleMobiusHom` gives the rotation
by `e^{-ik_iθ}`. -/
theorem coordChange_clutchingSphereTrivialization_some_none_eq_circleMobiusHom {i : ι} {x : M}
    (hi : x ∈ (clutchingLineBundle φ k hdisj).baseSet (some i))
    (hn : x ∈ (clutchingLineBundle φ k hdisj).baseSet none) (v : OnePoint ℂ) :
    (clutchingSphereTrivialization φ k hdisj (some i)).coordChange
        (clutchingSphereTrivialization φ k hdisj none) x v =
      (Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom ((φ i).phase x ^ k i)⁻¹) :
        TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) v := by
  rw [coordChange_clutchingSphereTrivialization_some_none φ k hdisj hi hn,
    Subgroup.coe_inclusion, coe_circleMobiusHom_apply]

end ClutchingSphere

/-! ### Clutching numbers that differ by two -/

section AddTwo

variable (φ : CoordinateDisc o) [IsManifold 𝓘(ℝ, EM) ∞ M]

/-- **The sphere bundles of clutching line bundles whose numbers differ by two are isomorphic.**
Let the coordinate of the coordinate disc `φ` be smooth on its range, and give the clutching line
bundles of the one disc `φ` and `n` and of `φ` and `n + 2` smooth Hermitian metrics. Then there
is a diffeomorphism over `M` between the charted total spaces of their sphere bundles
`P ×_{S¹} OnePoint ℂ`. -/
theorem diffeomorphicOver_clutchingSphere_add_two (n : ℤ)
    (hφ : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ φ.coord (range φ))
    [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ
      (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ n) Subsingleton.pairwise).Fiber]
    [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ
      (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ n + 2) Subsingleton.pairwise).Fiber] :
    ManifoldTotalSpace.DiffeomorphicOver (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ n) Subsingleton.pairwise).Fiber ℂ)
        (OnePoint ℂ))
      (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ n + 2) Subsingleton.pairwise).Fiber ℂ)
        (OnePoint ℂ)) := by
  simp only [ManifoldTotalSpace.diffeomorphicOver_iff, ManifoldTotalSpace.isOverBase_iff]
  have := isContMDiff_clutchingLineBundle (n := ∞) (fun _ : Unit ↦ n) Subsingleton.pairwise
    fun _ ↦ hφ
  have := isContMDiff_clutchingLineBundle (n := ∞) (fun _ : Unit ↦ n + 2) Subsingleton.pairwise
    fun _ ↦ hφ
  obtain ⟨H, hH₀, hH₁, -, hH, hH'⟩ := exists_homotopy_circleMobiusHom_zpow_add_two n
  -- The collar `1 / 2 < ‖z‖ < 1` lies in both charts, and the phase of `φ` is smooth there.
  set A := φ '' {z | 1 / 2 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1}
  have hAt (k : ℤ) : A ⊆
      (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).baseSet
        (some ()) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [baseSet_clutchingLineBundle_some]
    exact φ.apply_mem_openDisc_iff.2 hz.2
  have hAf (k : ℤ) : A ⊆
      (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).baseSet none := by
    rintro _ ⟨z, hz, rfl⟩
    rw [baseSet_clutchingLineBundle_none, iUnion_const]
    rintro ⟨w, hw, hwz⟩
    rw [φ.injective hwz] at hw
    exact absurd hz.1 (not_lt.2 hw)
  have hA : A ⊆ {x ∈ range φ | φ.coord x ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_range_self z, ?_⟩
    rw [CoordinateDisc.coord_apply]
    exact norm_pos_iff.1 (by linarith [hz.1])
  have hphase : ContMDiffOn 𝓘(ℝ, EM) (𝓡 1) ∞ φ.phase A := (φ.contMDiffOn_phase hφ).mono hA
  have hg : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)).prod 𝓘(ℝ, ℂ))
      ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : (ℝ × M) × OnePoint ℂ ↦ ((p.1.1, φ.phase p.1.2), p.2))
      ((Icc 0 1 ×ˢ A) ×ˢ univ) :=
    ((contMDiff_fst.comp contMDiff_fst).contMDiffOn.prodMk
      (hphase.comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn
        fun p (hp : p ∈ (Icc 0 1 ×ˢ A) ×ˢ univ) ↦ hp.1.2)).prodMk contMDiffOn_snd
  have hD (k : ℤ) [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).Fiber]
      [(clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).IsContMDiff
        𝓘(ℝ, EM) ∞] :
      φ '' {z | ‖(z : ℂ)‖ < 1} ⊆ (clutchingSphereTrivialization (fun _ : Unit ↦ φ) (fun _ ↦ k)
        Subsingleton.pairwise (some ())).baseSet := by
    rw [baseSet_clutchingSphereTrivialization, baseSet_clutchingLineBundle_some, φ.openDisc_def]
  have hU (k : ℤ) [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).Fiber]
      [(clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).IsContMDiff
        𝓘(ℝ, EM) ∞] :
      (φ '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ ⊆ (clutchingSphereTrivialization (fun _ : Unit ↦ φ)
        (fun _ ↦ k) Subsingleton.pairwise none).baseSet := by
    rw [baseSet_clutchingSphereTrivialization, baseSet_clutchingLineBundle_none, iUnion_const]
  refine exists_diffeomorph_of_homotopic_clutching (ι := Unit) (I := 𝓘(ℝ, EM))
    (U := (φ '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ)
    (φ.isCompact_image_closedBall (by norm_num)).isClosed.isOpen_compl (fun _ ↦ φ) (fun _ ↦ hφ)
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (fun x ↦ ?_)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (e₀ := clutchingSphereTrivialization _ (fun _ ↦ n) Subsingleton.pairwise none)
    (e := fun _ ↦ clutchingSphereTrivialization _ (fun _ ↦ n) Subsingleton.pairwise (some ()))
    (e₀' := clutchingSphereTrivialization _ (fun _ ↦ n + 2) Subsingleton.pairwise none)
    (e' := fun _ ↦
      clutchingSphereTrivialization _ (fun _ ↦ n + 2) Subsingleton.pairwise (some ()))
    (hU n) (fun _ ↦ hD n) (hU (n + 2)) (fun _ ↦ hD (n + 2))
    (isContMDiff_clutchingSphereTrivialization _ _ _ none)
    (fun _ ↦ isContMDiff_clutchingSphereTrivialization _ _ _ (some ()))
    (isContMDiff_clutchingSphereTrivialization _ _ _ none)
    (fun _ ↦ isContMDiff_clutchingSphereTrivialization _ _ _ (some ()))
    (h := fun _ t x ↦ H t (φ.phase x)) (fun _ ↦ hH.comp_contMDiffOn hg)
    (fun _ ↦ hH'.comp_contMDiffOn hg) (fun _ x hx v ↦ ?_) (fun _ x hx v ↦ ?_)
  · by_cases hx : x ∈ φ.openDisc
    · exact Or.inr ⟨(), φ.openDisc_def ▸ hx⟩
    · refine Or.inl fun ⟨z, hz, hzx⟩ ↦ hx (hzx ▸ φ.apply_mem_openDisc_iff.2 ?_)
      linarith [show ‖(z : ℂ)‖ ≤ 1 / 2 from hz]
  -- On the collar, the coordinate changes are the rotations by `e^{inθ}` and `e^{i(n+2)θ}`.
  · rw [coordChange_clutchingSphereTrivialization_eq_circleMobiusHom _ _ _ (hAt n hx.2)
      (hAf n hx.2), hH₀]
  · rw [coordChange_clutchingSphereTrivialization_eq_circleMobiusHom _ _ _ (hAt (n + 2) hx.2)
      (hAf (n + 2) hx.2), hH₁]

/-- **The sphere bundles of clutching line bundles whose numbers have the same parity are
isomorphic.** Let the coordinate of the coordinate disc `φ` be smooth on its range, and give every
clutching line bundle of the one disc `φ` a smooth Hermitian metric. If `k ≡ k' [ZMOD 2]`, there
is a diffeomorphism over `M` between the charted total spaces of the sphere bundles
`P ×_{S¹} OnePoint ℂ` of the clutching line bundles of `φ` and `k` and of `φ` and `k'`. -/
theorem diffeomorphicOver_clutchingSphere_of_modEq
    (hφ : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ φ.coord (range φ))
    [∀ k : ℤ, ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ
      (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).Fiber]
    {k k' : ℤ} (h : k ≡ k' [ZMOD 2]) :
    ManifoldTotalSpace.DiffeomorphicOver (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).Fiber ℂ)
        (OnePoint ℂ))
      (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k') Subsingleton.pairwise).Fiber ℂ)
        (OnePoint ℂ)) := by
  -- Upwards, by steps of two.
  have hup (m : ℕ) : ∀ k k' : ℤ, k' = k + 2 * m →
      ManifoldTotalSpace.DiffeomorphicOver (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
        (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ
          (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k) Subsingleton.pairwise).Fiber ℂ)
          (OnePoint ℂ))
        (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ
          (clutchingLineBundle (fun _ : Unit ↦ φ) (fun _ ↦ k') Subsingleton.pairwise).Fiber ℂ)
          (OnePoint ℂ)) := by
    induction m with
    | zero =>
      intro k k' hk
      obtain rfl : k' = k := by simpa using hk
      exact .refl _ _ _ _
    | succ m ih =>
      intro k k' hk
      obtain rfl : k' = k + 2 * m + 2 := by rw [hk]; push_cast; ring
      exact (ih k _ rfl).trans (diffeomorphicOver_clutchingSphere_add_two φ (k + 2 * m) hφ)
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 h
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · exact hup j k k' (by linarith)
  · exact (hup j k' k (by linarith)).symm

end AddTwo

end SymplecticGeometry.Bundle

end
