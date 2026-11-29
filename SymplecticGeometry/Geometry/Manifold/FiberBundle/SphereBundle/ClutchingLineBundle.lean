/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.TrivializationOfSection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Gluing
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Gluing
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The sphere bundle of a clutching line bundle, read over the disc and over its complement

Let `φ` be a coordinate disc of a surface `M`, `k` an integer, and `V = clutchingLineBundle φ k`
the line bundle glued from the trivial bundles over the open disc (the chart `true`) and over the
complement of the closed disc of radius `1 / 2` (the chart `false`), by `v ↦ e^{ikθ} v` from the
second chart to the first. Suppose that `V` is smooth, as it is when the coordinate of `φ` is
smooth on its range (`SymplecticGeometry.Bundle.isContMDiff_clutchingLineBundle`). Give `V` a
smooth Hermitian metric, such as `clutchingMetric φ k ∞`, let `P` be its principal
`Circle`-bundle of unitary frames, and let the circle act on `OnePoint ℂ` by the rotations
`u • z = u⁻¹ * z` (`OnePoint.circleAction`).

The vector of `V x` that the chart `i` reads as `1`, normalized for the metric, is a unitary frame
(`SymplecticGeometry.Bundle.clutchingUnitFrame φ k i`); it is a smooth local section of `P` over
the base set of the chart (`SymplecticGeometry.Bundle.contMDiffOn_clutchingUnitFrame`, from
`SymplecticGeometry.Bundle.contMDiffOn_normalizedFrame`). The trivialization of
`P ×_{S¹} OnePoint ℂ` that it gives (`TauCeti.AssociatedBundle.trivializationOfSection`), read on
the charted total space, is `SymplecticGeometry.Bundle.clutchingSphereTrivialization φ k i`; it
and its inverse are smooth. On the overlap of the charts the frame of the chart `true` is the
frame of the chart `false` turned by `e^{-ikθ}`
(`SymplecticGeometry.Bundle.clutchingUnitFrame_true_eq_smul`), so the coordinate change from the
trivialization over the complement to the one over the disc is the rotation by `e^{ikθ}`
(`SymplecticGeometry.Bundle.coordChange_clutchingSphereTrivialization`). These are the
trivializations and the clutching map that `exists_diffeomorph_of_homotopic_clutching` of
`SphereBundle/Gluing.lean` takes.

## Main definitions

* `SymplecticGeometry.Bundle.clutchingUnitFrame φ k i x`: the unitary frame of `V x` given by the
  chart `i`.
* `SymplecticGeometry.Bundle.clutchingSphereTrivialization φ k i`: the trivialization, with fibre
  `OnePoint ℂ`, of `P ×_{S¹} OnePoint ℂ` over the base set of the chart `i`, given by that frame.

## Main results

* `SymplecticGeometry.Bundle.contMDiffOn_clutchingSphereTrivialization`,
  `SymplecticGeometry.Bundle.contMDiffOn_clutchingSphereTrivialization_symm`: these
  trivializations are smooth on their sources, with smooth inverses on their targets.
* `SymplecticGeometry.Bundle.coordChange_clutchingSphereTrivialization`: over the overlap of the
  charts, the coordinate change from the chart `false` to the chart `true` is
  `v ↦ (φ.phase x ^ k) • v`.
* `SymplecticGeometry.Bundle.exists_diffeomorph_clutchingSphere_add_two`: the sphere bundles of
  the clutching line bundles of `φ` and `n` and of `φ` and `n + 2` are diffeomorphic over `M`.
  Their clutching maps are the rotations by `e^{inθ}` and `e^{i(n+2)θ}`, which are joined by a
  smooth homotopy of Möbius maps (`SymplecticGeometry.exists_homotopy_circleMobiusHom_zpow_add_two`
  of `Sphere/Rotation.lean`), so `exists_diffeomorph_of_homotopic_clutching` applies, with the
  disc `‖z‖ < 1` and the collar `1 / 2 < ‖z‖ < 1`.
* `SymplecticGeometry.Bundle.exists_diffeomorph_clutchingSphere_of_modEq`: the same when the two
  numbers are only congruent modulo `2`, by steps of two.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7
  (bundles over a surface described by trivializations over a disc and over its complement) and
  §6.2 (the sphere bundles `P ×_{S¹} S²`).
-/

public section

noncomputable section

open Bundle Module MulOpposite Set TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff VectorBundle.ComplexToReal

namespace SymplecticGeometry.Bundle

open scoped ContMDiffHermitianMetric

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [T2Space M] {EM : Type} [NormedAddCommGroup EM]
  [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  {o : HomologicalOrientation M EM 2} (φ : CoordinateDisc o) (k : ℤ)

section ClutchingSphere

variable [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k).Fiber]

/-- The unitary frame of the fibre of the clutching line bundle at `x` given by the chart `i`: the
normalization, for the Hermitian metric, of the vector that the chart reads as `1`. -/
def clutchingUnitFrame (i : Bool) (x : M) : Fiber ℂ ℂ (clutchingLineBundle φ k).Fiber ℂ x :=
  normalizedFrame (F := ℂ) (((clutchingLineBundle φ k).localTriv i).symm x 1)

theorem clutchingUnitFrame_def (i : Bool) (x : M) :
    clutchingUnitFrame φ k i x =
      normalizedFrame (F := ℂ) (((clutchingLineBundle φ k).localTriv i).symm x 1) :=
  (rfl)

/-- On the overlap of the charts of the clutching line bundle, the unitary frame of the chart
`true` is that of the chart `false` turned by `e^{-ikθ}`. -/
theorem clutchingUnitFrame_true_eq_smul {x : M}
    (ht : x ∈ (clutchingLineBundle φ k).baseSet true)
    (hf : x ∈ (clutchingLineBundle φ k).baseSet false) :
    clutchingUnitFrame φ k true x = op (φ.phase x ^ k)⁻¹ • clutchingUnitFrame φ k false x := by
  rw [clutchingUnitFrame_def, clutchingUnitFrame_def,
    clutchingLineBundle_localTriv_true_symm φ k ht hf 1]
  exact normalizedFrame_circle_smul _
    ((((clutchingLineBundle φ k).localTriv false).symm_apply_ne_zero_iff ℝ hf).2 one_ne_zero)

variable [IsManifold 𝓘(ℝ, EM) ∞ M] [(clutchingLineBundle φ k).IsContMDiff 𝓘(ℝ, EM) ∞]

/-- The unitary frames of a chart of the clutching line bundle form a smooth local section of its
principal `Circle`-bundle of unitary frames, over the base set of the chart. -/
theorem contMDiffOn_clutchingUnitFrame (i : Bool) :
    ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod (𝓡 1)) ∞
      (fun x ↦ ManifoldTotalSpace.homeomorph Circle
        (Fiber ℂ ℂ (clutchingLineBundle φ k).Fiber ℂ) ⟨x, clutchingUnitFrame φ k i x⟩)
      ((clutchingLineBundle φ k).baseSet i) := by
  have : MemTrivializationAtlas ((clutchingLineBundle φ k).localTriv i) := ⟨⟨i, rfl⟩⟩
  have hs : ContMDiffOn 𝓘(ℝ, EM) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ (⟨x, ((clutchingLineBundle φ k).localTriv i).symm x 1⟩ :
        TotalSpace ℂ (clutchingLineBundle φ k).Fiber))
      ((clutchingLineBundle φ k).baseSet i) := by
    refine (((clutchingLineBundle φ k).localTriv i).contMDiffOn_symm.comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : ℂ)))) fun x hx ↦ ?_).congr fun x hx ↦ ?_
    · exact ((clutchingLineBundle φ k).localTriv i).mem_target.2 hx
    · exact ((clutchingLineBundle φ k).localTriv i).mk_symm hx 1
  exact contMDiffOn_normalizedFrame (b := id) ((clutchingLineBundle φ k).isOpen_baseSet i) hs
    fun x hx ↦ (((clutchingLineBundle φ k).localTriv i).symm_apply_ne_zero_iff ℝ hx).2 one_ne_zero

/-- The unitary frames of a chart of the clutching line bundle form a continuous local section of
its principal `Circle`-bundle of unitary frames, over the base set of the chart. -/
theorem continuousOn_clutchingUnitFrame (i : Bool) :
    ContinuousOn (fun x ↦ TotalSpace.mk' Circle x (clutchingUnitFrame φ k i x))
      ((clutchingLineBundle φ k).baseSet i) :=
  ((ManifoldTotalSpace.homeomorph Circle _).symm.continuous.comp_continuousOn
    (contMDiffOn_clutchingUnitFrame φ k i).continuousOn).congr fun _ _ ↦
      ((ManifoldTotalSpace.homeomorph Circle _).symm_apply_apply _).symm

/-- **The trivialization of the sphere bundle of a clutching line bundle over a chart.** For the
principal `Circle`-bundle `P` of unitary frames of `clutchingLineBundle φ k` with its Hermitian
metric, the trivialization, with fibre `OnePoint ℂ`, of the projection of the charted total space
of `P ×_{S¹} OnePoint ℂ` over the base set of the chart `i`, that sends
`[clutchingUnitFrame φ k i x, v]` to `(x, v)`. -/
def clutchingSphereTrivialization (i : Bool) :
    Trivialization (OnePoint ℂ) (fun y : ManifoldTotalSpace (OnePoint ℂ)
      (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k).Fiber ℂ) (OnePoint ℂ)) ↦
        ((ManifoldTotalSpace.homeomorph _ _).symm y).proj) :=
  (AssociatedBundle.trivializationOfSection (clutchingUnitFrame φ k i)
    ((clutchingLineBundle φ k).isOpen_baseSet i)
    (continuousOn_clutchingUnitFrame φ k i)).compHomeomorph (ManifoldTotalSpace.homeomorph _ _).symm

theorem clutchingSphereTrivialization_def (i : Bool) :
    clutchingSphereTrivialization φ k i =
      (AssociatedBundle.trivializationOfSection (clutchingUnitFrame φ k i)
        ((clutchingLineBundle φ k).isOpen_baseSet i)
        (continuousOn_clutchingUnitFrame φ k i)).compHomeomorph
        (ManifoldTotalSpace.homeomorph _ _).symm :=
  (rfl)

@[simp]
theorem baseSet_clutchingSphereTrivialization (i : Bool) :
    (clutchingSphereTrivialization φ k i).baseSet = (clutchingLineBundle φ k).baseSet i := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_baseSet,
    AssociatedBundle.baseSet_trivializationOfSection]

/-- The trivialization of the chart `i` sends the class `[clutchingUnitFrame φ k i x, v]` to
`(x, v)`. -/
@[simp]
theorem clutchingSphereTrivialization_apply_mk (i : Bool) (x : M) (v : OnePoint ℂ) :
    clutchingSphereTrivialization φ k i (ManifoldTotalSpace.homeomorph _ _
      ⟨x, AssociatedBundle.mk Circle (clutchingUnitFrame φ k i x) v⟩) = (x, v) := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_apply,
    Homeomorph.symm_apply_apply, AssociatedBundle.trivializationOfSection_mk]

/-- The inverse of the trivialization of the chart `i` sends `(x, v)` to the class
`[clutchingUnitFrame φ k i x, v]`. -/
@[simp]
theorem clutchingSphereTrivialization_symm_apply (i : Bool) (p : M × OnePoint ℂ) :
    (clutchingSphereTrivialization φ k i).toOpenPartialHomeomorph.symm p =
      ManifoldTotalSpace.homeomorph _ _
        ⟨p.1, AssociatedBundle.mk Circle (clutchingUnitFrame φ k i p.1) p.2⟩ := by
  rw [clutchingSphereTrivialization_def, Trivialization.compHomeomorph_symm_apply,
    Homeomorph.symm_symm, AssociatedBundle.trivializationOfSection_symm_apply]

/-- The trivialization of the sphere bundle of a clutching line bundle over a chart is smooth on
its source. -/
theorem contMDiffOn_clutchingSphereTrivialization (i : Bool) :
    ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (clutchingSphereTrivialization φ k i) (clutchingSphereTrivialization φ k i).source := by
  rw [clutchingSphereTrivialization_def]
  exact AssociatedBundle.contMDiffOn_trivializationOfSection (contMDiffOn_clutchingUnitFrame φ k i)

/-- The inverse of the trivialization of the sphere bundle of a clutching line bundle over a chart
is smooth on its target. -/
theorem contMDiffOn_clutchingSphereTrivialization_symm (i : Bool) :
    ContMDiffOn (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)) ∞
      (clutchingSphereTrivialization φ k i).toOpenPartialHomeomorph.symm
      (clutchingSphereTrivialization φ k i).target := by
  rw [clutchingSphereTrivialization_def]
  exact AssociatedBundle.contMDiffOn_trivializationOfSection_symm
    (contMDiffOn_clutchingUnitFrame φ k i)

/-- **The clutching map of the sphere bundle of a clutching line bundle.** Over the overlap of the
charts, the coordinate change from the trivialization over the complement of the disc (the chart
`false`) to the one over the disc (the chart `true`) is the rotation by `e^{ikθ}`,
`v ↦ (φ.phase x ^ k) • v`. -/
theorem coordChange_clutchingSphereTrivialization {x : M}
    (ht : x ∈ (clutchingLineBundle φ k).baseSet true)
    (hf : x ∈ (clutchingLineBundle φ k).baseSet false) (v : OnePoint ℂ) :
    (clutchingSphereTrivialization φ k false).coordChange (clutchingSphereTrivialization φ k true)
      x v = (φ.phase x ^ k) • v := by
  rw [clutchingSphereTrivialization_def, clutchingSphereTrivialization_def,
    Trivialization.coordChange_compHomeomorph,
    AssociatedBundle.coordChange_trivializationOfSection_of_eq_smul (hg :=
      clutchingUnitFrame_true_eq_smul φ k ht hf), inv_inv]

end ClutchingSphere

/-! ### Clutching numbers that differ by two -/

section AddTwo

variable [IsManifold 𝓘(ℝ, EM) ∞ M]

/-- **The sphere bundles of clutching line bundles whose numbers differ by two are isomorphic.**
Let the coordinate of the coordinate disc `φ` be smooth on its range, and give the clutching line
bundles of `φ` and `n` and of `φ` and `n + 2` smooth Hermitian metrics. Then there is a
diffeomorphism over `M` between the charted total spaces of their sphere bundles
`P ×_{S¹} OnePoint ℂ`. -/
theorem exists_diffeomorph_clutchingSphere_add_two (n : ℤ)
    (hφ : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ φ.coord (range φ))
    [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ n).Fiber]
    [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ (n + 2)).Fiber] :
    ∃ Φ : ManifoldTotalSpace (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ n).Fiber ℂ) (OnePoint ℂ))
        ≃ₘ⟮𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)⟯
      ManifoldTotalSpace (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ (n + 2)).Fiber ℂ)
          (OnePoint ℂ)),
      ∀ y, ((ManifoldTotalSpace.homeomorph _ _).symm (Φ y)).proj =
        ((ManifoldTotalSpace.homeomorph _ _).symm y).proj := by
  have := isContMDiff_clutchingLineBundle (n := ∞) n hφ
  have := isContMDiff_clutchingLineBundle (n := ∞) (n + 2) hφ
  obtain ⟨H, hH₀, hH₁, -, hH, hH'⟩ := exists_homotopy_circleMobiusHom_zpow_add_two n
  -- The collar `1 / 2 < ‖z‖ < 1` lies in both charts, and the phase of `φ` is smooth there.
  set A := φ '' {z | 1 / 2 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1}
  have hAt (k : ℤ) : A ⊆ (clutchingLineBundle φ k).baseSet true := by
    rintro _ ⟨z, hz, rfl⟩
    rw [baseSet_twoChartCore_true]
    exact φ.apply_mem_openDisc_iff.2 hz.2
  have hAf (k : ℤ) : A ⊆ (clutchingLineBundle φ k).baseSet false := by
    rintro _ ⟨z, hz, rfl⟩
    rw [baseSet_twoChartCore_false]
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
  have hD (k : ℤ) [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k).Fiber]
      [(clutchingLineBundle φ k).IsContMDiff 𝓘(ℝ, EM) ∞] :
      φ '' {z | ‖(z : ℂ)‖ < 1} ⊆ (clutchingSphereTrivialization φ k true).baseSet := by
    rw [baseSet_clutchingSphereTrivialization, baseSet_twoChartCore_true, φ.openDisc_def]
  have hU (k : ℤ) [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k).Fiber]
      [(clutchingLineBundle φ k).IsContMDiff 𝓘(ℝ, EM) ∞] :
      (φ '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ ⊆ (clutchingSphereTrivialization φ k false).baseSet := by
    rw [baseSet_clutchingSphereTrivialization, baseSet_twoChartCore_false]
  -- On the collar, the coordinate changes are the rotations by `e^{ikθ}`.
  have hcoord (k : ℤ) [ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k).Fiber]
      [(clutchingLineBundle φ k).IsContMDiff 𝓘(ℝ, EM) ∞] {x : M} (hx : x ∈ A)
      (v : OnePoint ℂ) :
      (clutchingSphereTrivialization φ k false).coordChange
        (clutchingSphereTrivialization φ k true) x v =
        (Subgroup.inclusion mobiusSubgroup_le_diffPlus (circleMobiusHom (φ.phase x ^ k)) :
          TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) v := by
    rw [coordChange_clutchingSphereTrivialization φ k (hAt k hx) (hAf k hx),
      Subgroup.coe_inclusion, coe_circleMobiusHom_apply]
  refine exists_diffeomorph_of_homotopic_clutching (ι := Unit) (I := 𝓘(ℝ, EM))
    (U := (φ '' {z | ‖(z : ℂ)‖ ≤ 1 / 2})ᶜ)
    (φ.isCompact_image_closedBall (by norm_num)).isClosed.isOpen_compl (fun _ ↦ φ) (fun _ ↦ hφ)
    (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (fun x ↦ ?_)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (e₀ := clutchingSphereTrivialization φ n false)
    (e := fun _ ↦ clutchingSphereTrivialization φ n true)
    (e₀' := clutchingSphereTrivialization φ (n + 2) false)
    (e' := fun _ ↦ clutchingSphereTrivialization φ (n + 2) true)
    (hU n) (fun _ ↦ hD n) (hU (n + 2)) (fun _ ↦ hD (n + 2))
    (contMDiffOn_clutchingSphereTrivialization φ n false)
    (contMDiffOn_clutchingSphereTrivialization_symm φ n false)
    (fun _ ↦ contMDiffOn_clutchingSphereTrivialization φ n true)
    (fun _ ↦ contMDiffOn_clutchingSphereTrivialization_symm φ n true)
    (contMDiffOn_clutchingSphereTrivialization φ (n + 2) false)
    (contMDiffOn_clutchingSphereTrivialization_symm φ (n + 2) false)
    (fun _ ↦ contMDiffOn_clutchingSphereTrivialization φ (n + 2) true)
    (fun _ ↦ contMDiffOn_clutchingSphereTrivialization_symm φ (n + 2) true)
    (h := fun _ t x ↦ H t (φ.phase x)) (fun _ ↦ hH.comp_contMDiffOn hg)
    (fun _ ↦ hH'.comp_contMDiffOn hg) (fun _ x hx v ↦ ?_) (fun _ x hx v ↦ ?_)
  · by_cases hx : x ∈ φ.openDisc
    · exact Or.inr ⟨(), φ.openDisc_def ▸ hx⟩
    · refine Or.inl fun ⟨z, hz, hzx⟩ ↦ hx (hzx ▸ φ.apply_mem_openDisc_iff.2 ?_)
      linarith [show ‖(z : ℂ)‖ ≤ 1 / 2 from hz]
  · rw [hcoord n hx.2, hH₀]
  · rw [hcoord (n + 2) hx.2, hH₁]

/-- **The sphere bundles of clutching line bundles whose numbers have the same parity are
isomorphic.** Let the coordinate of the coordinate disc `φ` be smooth on its range, and give every
clutching line bundle of `φ` a smooth Hermitian metric. If `k ≡ k' [ZMOD 2]`, there is a
diffeomorphism over `M` between the charted total spaces of the sphere bundles
`P ×_{S¹} OnePoint ℂ` of the clutching line bundles of `φ` and `k` and of `φ` and `k'`. -/
theorem exists_diffeomorph_clutchingSphere_of_modEq
    (hφ : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ φ.coord (range φ))
    [∀ k, ContMDiffHermitianMetric 𝓘(ℝ, EM) ∞ ℂ (clutchingLineBundle φ k).Fiber]
    {k k' : ℤ} (h : k ≡ k' [ZMOD 2]) :
    ∃ Φ : ManifoldTotalSpace (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k).Fiber ℂ) (OnePoint ℂ))
        ≃ₘ⟮𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)⟯
      ManifoldTotalSpace (OnePoint ℂ)
        (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k').Fiber ℂ) (OnePoint ℂ)),
      ∀ y, ((ManifoldTotalSpace.homeomorph _ _).symm (Φ y)).proj =
        ((ManifoldTotalSpace.homeomorph _ _).symm y).proj := by
  -- Upwards, by steps of two.
  have hup (m : ℕ) : ∀ k k' : ℤ, k' = k + 2 * m →
      ∃ Φ : ManifoldTotalSpace (OnePoint ℂ)
          (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k).Fiber ℂ) (OnePoint ℂ))
          ≃ₘ⟮𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, EM).prod 𝓘(ℝ, ℂ)⟯
        ManifoldTotalSpace (OnePoint ℂ)
          (AssociatedBundle Circle (Fiber ℂ ℂ (clutchingLineBundle φ k').Fiber ℂ) (OnePoint ℂ)),
        ∀ y, ((ManifoldTotalSpace.homeomorph _ _).symm (Φ y)).proj =
          ((ManifoldTotalSpace.homeomorph _ _).symm y).proj := by
    induction m with
    | zero =>
      intro k k' hk
      obtain rfl : k' = k := by simpa using hk
      exact ⟨Diffeomorph.refl _ _ _, fun _ ↦ rfl⟩
    | succ m ih =>
      intro k k' hk
      obtain ⟨Φ₁, hΦ₁⟩ := ih k (k + 2 * m) rfl
      obtain ⟨Φ₂, hΦ₂⟩ := exists_diffeomorph_clutchingSphere_add_two φ (k + 2 * m) hφ
      obtain rfl : k' = k + 2 * m + 2 := by rw [hk]; push_cast; ring
      exact ⟨Φ₁.trans Φ₂, fun y ↦ by rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ₂, hΦ₁]⟩
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 h
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · exact hup j k k' (by linarith)
  · obtain ⟨Φ, hΦ⟩ := hup j k' k (by linarith)
    exact ⟨Φ.symm, fun y ↦ by rw [← hΦ, Diffeomorph.apply_symm_apply]⟩

end AddTwo

end SymplecticGeometry.Bundle

end
