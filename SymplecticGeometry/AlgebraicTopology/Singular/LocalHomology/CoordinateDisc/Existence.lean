/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Chart
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChangeOfModel
import SymplecticGeometry.Geometry.Manifold.Orientation.CoordinateBall
import TauCeti.Geometry.Manifold.CoordinateBall
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Existence of coordinate discs

Coordinate discs (`SymplecticGeometry.CoordinateDisc`) exist on every homologically oriented
surface. Chart `M` on `ℂ` through a linear equivalence (`ChartedSpace.ofFinrankEq`) and read `o`
with the model `ℂ` (`TauCeti.HomologicalOrientation.changeModel`). An open embedding `f` of the
ball into `M` (from a coordinate ball of `M`, `IsOpen.exists_isOpenEmbedding_apply_zero_eq`)
carries the canonical orientation of the ball to `o` at every point or to `-o` at every point,
since the ball is connected (`TauCeti.HomologicalOrientation.eq_or_eq_neg`). So `f` is a
coordinate disc for `o` or for `-o`, and in the second case its reverse is one for `o`. Finitely
many distinct points have pairwise disjoint neighbourhoods
(`Pairwise.exists_mem_filter_of_disjoint`, applied to `pairwise_disjoint_nhds`), and coordinate
discs inside them have disjoint images.

An open partial homeomorphism `e` from `M` to a real inner product plane `F`, not necessarily
oriented or smooth, also gives coordinate discs: if the ball of radius `2 * r` about `c` lies in
its target, then `z ↦ e.symm (c + r • L z)` is a coordinate disc for a linear isometry
`L : ℂ ≃ₗᵢ[ℝ] F`, by the dichotomy above, where `L` is composed with complex conjugation if
needed.

On a smooth surface with a smooth orientation `o`, the coordinate discs can be taken of the form
`ofChart`, for charts of the maximal smooth atlas that preserve orientation on all of their
source: the inverse of Tau Ceti's oriented coordinate ball, restricted to a small ball
(`TauCeti.Manifold.Orientation.exists_mem_maximalAtlas_isOrientationPreservingAt`).

## Main results

* `TauCeti.HomologicalOrientation.forall_localOrientationEquiv_eq_or_forall_eq_neg`: an open
  embedding of a connected open set of `ℂ` carries its canonical orientation to `o` at every point
  or to `-o` at every point.
* `SymplecticGeometry.CoordinateDisc.exists_coe_eq_or_exists_coe_eq`: an open embedding of the
  ball is a coordinate disc for `o` or for `-o`.
* `SymplecticGeometry.CoordinateDisc.exists_coe_eq_or_coe_eq_comp_conjBall`: an open embedding
  `f` of the ball gives a coordinate disc for `o` equal to `f` or to `f ∘ conj`.
* `SymplecticGeometry.exists_coordinateDisc`: a coordinate disc centred at any point, inside any
  neighbourhood of it.
* `SymplecticGeometry.exists_coordinateDisc_pairwise_disjoint`: coordinate discs centred at
  finitely many distinct points, with pairwise disjoint images.
* `SymplecticGeometry.CoordinateDisc.exists_apply_eq_symm_add_smul`: an open partial
  homeomorphism `e` to a real inner product plane `F` whose target contains the ball of radius
  `2 * r` about `c` gives a coordinate disc `z ↦ e.symm (c + r • L z)`, for a linear isometry
  `L : ℂ ≃ₗᵢ[ℝ] F`.
* `SymplecticGeometry.CoordinateDisc.exists_ofChart_pairwise_disjoint`: on a smoothly oriented
  surface, oriented charts of the maximal smooth atlas with pairwise disjoint sources about finitely
  many distinct points, whose coordinate discs `ofChart` are centred at these points.
* `SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_coord`: on a smoothly oriented surface,
  a coordinate disc centred at any point whose coordinate is smooth on its range.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7,
  where the first Chern number of a bundle over a surface is computed from trivializations over a
  disc and over its complement.
-/

public section

noncomputable section

open Module Topology TauCeti ComplexConjugate
open scoped Manifold

namespace SymplecticGeometry

/-! ### Existence of coordinate discs -/

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {o : HomologicalOrientation M E 2}

/-- **Open embeddings of connected open sets of `ℂ` preserve or reverse orientation.** On a
surface `M` with a homological orientation `o`, an open embedding `f` of a connected open set `U`
of `ℂ` carries the canonical local orientation of `U` at `z`
(`TauCeti.complexHomologicalOrientation`) either to `o (f z)` at every `z`, or to `-o (f z)` at
every `z`: `o` read on `U` agrees with the canonical orientation of `U` or with the opposite
one. -/
theorem _root_.TauCeti.HomologicalOrientation.forall_localOrientationEquiv_eq_or_forall_eq_neg
    (hE : finrank ℝ E = 2) (o : HomologicalOrientation M E 2) {U : TopologicalSpace.Opens ℂ}
    [ConnectedSpace U] {f : U → M} (hf : IsOpenEmbedding f) :
    (∀ z, hf.localOrientationEquiv z 2 (complexHomologicalOrientation U z) = o (f z)) ∨
      ∀ z, hf.localOrientationEquiv z 2 (complexHomologicalOrientation U z) = -o (f z) := by
  have h : finrank ℝ E = finrank ℝ ℂ := hE.trans Complex.finrank_real_complex.symm
  -- Chart `M` on `ℂ` through a linear equivalence, to read `o` with the model `ℂ`.
  let : ChartedSpace ℂ M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) M h
  -- If `o'`, read with the model `ℂ`, pulls back to the canonical orientation of `U`, then `f`
  -- carries the canonical orientation to `o'`: the two readings have the same local orientations.
  have key (o' : HomologicalOrientation M E 2)
      (ho : (o'.changeModel ℂ h).comap hf = complexHomologicalOrientation U) (z : U) :
      hf.localOrientationEquiv z 2 (complexHomologicalOrientation U z) = o' (f z) := by
    rw [← ho, HomologicalOrientation.localOrientationEquiv_comap_apply,
      HomologicalOrientation.changeModel_apply]
  rcases HomologicalOrientation.eq_or_eq_neg Complex.finrank_real_complex
    (complexHomologicalOrientation U) ((o.changeModel ℂ h).comap hf) with ho | ho
  · exact Or.inl (key o ho)
  · refine Or.inr (key (-o) ?_)
    rw [HomologicalOrientation.changeModel_neg, HomologicalOrientation.comap_neg, ho, neg_neg]

/-- **Open embeddings of the ball are coordinate discs up to orientation.** On a surface `M`
with a homological orientation `o`, an open embedding `f` of the ball of radius `2` of `ℂ` is a
coordinate disc either for `o` or for `-o`: the ball is connected, so `o` read on it agrees with
its canonical orientation or with the opposite one. -/
theorem exists_coe_eq_or_exists_coe_eq (hE : finrank ℝ E = 2) {f : ball → M}
    (hf : IsOpenEmbedding f) :
    (∃ φ : CoordinateDisc o, ⇑φ = f) ∨ ∃ φ : CoordinateDisc (-o), ⇑φ = f :=
  (o.forall_localOrientationEquiv_eq_or_forall_eq_neg hE hf).imp (fun h ↦ ⟨⟨f, hf, h⟩, rfl⟩)
    fun h ↦ ⟨⟨f, hf, h⟩, rfl⟩

/-- **Open embeddings of the ball give coordinate discs.** On a surface `M` with a homological
orientation `o`, an open embedding `f` of the ball of radius `2` of `ℂ` gives a coordinate disc
`φ` for `o` that is either `f` itself or `f ∘ conj`: when `f` is a coordinate disc for `-o`, its
reverse is one for `-(-o) = o`. -/
theorem exists_coe_eq_or_coe_eq_comp_conjBall (hE : finrank ℝ E = 2)
    (o : HomologicalOrientation M E 2) {f : ball → M} (hf : IsOpenEmbedding f) :
    ∃ φ : CoordinateDisc o, ⇑φ = f ∨ ⇑φ = f ∘ conjBall := by
  rcases exists_coe_eq_or_exists_coe_eq (o := o) hE hf with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact ⟨φ, Or.inl hφ⟩
  · rw [← neg_neg o]
    exact ⟨φ.reverse, Or.inr (by rw [coe_reverse, hφ])⟩

omit [T2Space M] in
/-- An open embedding of the ball sending `0` to `x`, inside a neighbourhood `U` of `x`: Tau
Ceti's coordinate ball `E → interior U` about `x`, after a linear equivalence `ℂ ≃L[ℝ] E`. -/
private theorem exists_isOpenEmbedding_ball (hE : finrank ℝ E = 2) {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ f : ball → M, IsOpenEmbedding f ∧ f 0 = x ∧ Set.range f ⊆ U := by
  obtain ⟨κ, hκ, hκx⟩ :=
    isOpen_interior.exists_isOpenEmbedding_apply_zero_eq (E := E) (mem_interior_iff_mem_nhds.2 hU)
  let L : ℂ ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (Complex.finrank_real_complex.trans hE.symm)
  refine ⟨fun z ↦ κ (L z), isOpen_interior.isOpenEmbedding_subtypeVal.comp
    (hκ.comp (L.toHomeomorph.isOpenEmbedding.comp ball.isOpen.isOpenEmbedding_subtypeVal)),
    by simpa using hκx, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact interior_subset (κ (L z)).property

end CoordinateDisc

open CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Existence of coordinate discs.** On a surface `M` with a homological orientation `o`, every
point `x` is the centre of a coordinate disc for `o` whose image lies in any given neighbourhood
`U` of `x`. -/
theorem exists_coordinateDisc (hE : finrank ℝ E = 2) (o : HomologicalOrientation M E 2) {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ φ : CoordinateDisc o, φ 0 = x ∧ Set.range φ ⊆ U := by
  obtain ⟨f, hf, hfx, hfU⟩ := exists_isOpenEmbedding_ball hE hU
  obtain ⟨φ, rfl | hφ⟩ := exists_coe_eq_or_coe_eq_comp_conjBall hE o hf
  · exact ⟨φ, hfx, hfU⟩
  · -- `f ∘ conj` has the same centre and the same image as `f`.
    refine ⟨φ, by simpa [hφ] using hfx, ?_⟩
    rw [hφ, Set.range_comp, conjBall.surjective.range_eq, Set.image_univ]
    exact hfU

/-- **Existence of disjoint coordinate discs.** On a surface `M` with a homological orientation
`o`, finitely many distinct points `x i` are the centres of coordinate discs `φ i` for `o`, each
inside a given neighbourhood `U i` of `x i`, whose images are pairwise disjoint. In particular
their closed discs are pairwise disjoint (`CoordinateDisc.disc_subset_range`). -/
theorem exists_coordinateDisc_pairwise_disjoint (hE : finrank ℝ E = 2)
    (o : HomologicalOrientation M E 2) {ι : Type*} [Finite ι] {x : ι → M}
    (hx : Function.Injective x) {U : ι → Set M} (hU : ∀ i, U i ∈ 𝓝 (x i)) :
    ∃ φ : ι → CoordinateDisc o, (∀ i, φ i 0 = x i) ∧
      (∀ i, Set.range (φ i) ⊆ U i) ∧
        Pairwise fun i j ↦ Disjoint (Set.range (φ i)) (Set.range (φ j)) := by
  obtain ⟨V, hV, hVd⟩ :=
    (pairwise_disjoint_nhds.comp_of_injective hx).exists_mem_filter_of_disjoint
  have hmem (i : ι) : U i ∩ V i ∈ 𝓝 (x i) := Filter.inter_mem (hU i) (hV i)
  choose φ hφx hφU using fun i ↦ exists_coordinateDisc hE o (hmem i)
  refine ⟨φ, hφx, fun i ↦ (hφU i).trans Set.inter_subset_left, fun i j hij ↦ ?_⟩
  exact (hVd hij).mono
    ((hφU i).trans Set.inter_subset_right) ((hφU j).trans Set.inter_subset_right)

/-! ### Coordinate discs from rescaled charts -/

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {o : HomologicalOrientation M E 2}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Coordinate discs from rescaled charts.** Let `e` be an open partial homeomorphism from a
surface `M` with a homological orientation `o` to a real inner product space `F` of dimension
`2`, and let the ball of radius `2 * r` about `c` lie in its target. Then there are a linear
isometry `L : ℂ ≃ₗᵢ[ℝ] F` and a coordinate disc `φ` for `o` with `φ z = e.symm (c + r • L z)`.
The ball of radius `2` of `ℂ` is connected, so this map preserves or reverses orientation; in
the second case `L` is composed with complex conjugation. -/
theorem exists_apply_eq_symm_add_smul (hE : finrank ℝ E = 2) (o : HomologicalOrientation M E 2)
    (hF : finrank ℝ F = 2) (e : OpenPartialHomeomorph M F) {c : F} {r : ℝ} (hr : 0 < r)
    (hc : Metric.ball c (2 * r) ⊆ e.target) :
    ∃ (φ : CoordinateDisc o) (L : ℂ ≃ₗᵢ[ℝ] F), ∀ z, φ z = e.symm (c + r • L z) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  let L : ℂ ≃ₗᵢ[ℝ] F :=
    Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ F).reindex (finCongr hF))
  -- The affine map `w ↦ c + r • L w`, as a homeomorphism.
  let g : ℂ ≃ₜ F := (L.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr.ne')).trans
    (Homeomorph.addLeft c)
  have hg (w : ℂ) : g w = c + r • L w := rfl
  have hf : IsOpenEmbedding fun z : ball ↦ e.symm (g z) := by
    refine e.symm.isOpenEmbedding_comp (g.isOpenEmbedding.comp
      ball.isOpen.isOpenEmbedding_subtypeVal) ?_
    rintro _ ⟨z, rfl⟩
    exact hc (add_smul_mem_ball_two_mul L c hr z)
  obtain ⟨φ, hφ | hφ⟩ := exists_coe_eq_or_coe_eq_comp_conjBall hE o hf
  · exact ⟨φ, L, fun z ↦ congrFun hφ z⟩
  · -- `f ∘ conj` is `z ↦ e.symm (c + r • L (conj z))`.
    refine ⟨φ, Complex.conjLIE.trans L, fun z ↦ ?_⟩
    simp [hφ, hg]

end CoordinateDisc

/-! ### Disjoint coordinate discs from oriented smooth charts -/

namespace CoordinateDisc

open scoped ContDiff

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- **Disjoint coordinate discs from oriented smooth charts.** On a smooth surface `M` modelled on
`ℝ²` with a smooth orientation `o`, finitely many distinct points `x i`, each with a neighbourhood
`U i`, have charts `e i` of the maximal smooth atlas, whose source contains `x i` and lies inside
`U i`, with pairwise disjoint sources, whose target is a ball `Metric.ball 0 (r i)`, which send
`x i` to `0`, and which preserve orientation, from `o` to the standard orientation of `ℝ²`, at
every point of their source. Their coordinate discs `ofChart (e i)`, on the whole target, are
coordinate discs for `o.toHomologicalOrientation` centred at `x i`,
`z ↦ (e i).symm ((r i / 2) (re z, im z))`, whose images lie in `U i` and are pairwise disjoint.
So their closed discs are pairwise disjoint too (`disc_subset_range`).

The charts are those of the maximal atlas, not the charts `chartAt` of the atlas of `M`. -/
theorem exists_ofChart_pairwise_disjoint (o : Manifold.Orientation (𝓡 2) M (Fin 2)) {ι : Type*}
    [Finite ι] {x : ι → M} (hx : Function.Injective x) {U : ι → Set M}
    (hU : ∀ i, U i ∈ 𝓝 (x i)) :
    ∃ (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) (r : ι → ℝ)
      (hr : ∀ i, 0 < r i) (hc : ∀ i, Metric.ball 0 (r i) ⊆ (e i).target)
      (he : ∀ i, ∀ y ∈ (e i).source,
        o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) (e i) y),
      (∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) ∧ (∀ i, x i ∈ (e i).source) ∧
      (∀ i, (e i).target = Metric.ball 0 (r i)) ∧ (∀ i, e i (x i) = 0) ∧
      (∀ i, ofChart (e i) (hr i) (hc i) (he i) 0 = x i) ∧ (∀ i, (e i).source ⊆ U i) ∧
      (Pairwise fun i j ↦ Disjoint (e i).source (e j).source) ∧
      (∀ i, Set.range (ofChart (e i) (hr i) (hc i) (he i)) ⊆ U i) ∧
      Pairwise fun i j ↦ Disjoint (Set.range (ofChart (e i) (hr i) (hc i) (he i)))
        (Set.range (ofChart (e j) (hr j) (hc j) (he j))) := by
  obtain ⟨V, hV, hVd⟩ :=
    (pairwise_disjoint_nhds.comp_of_injective hx).exists_mem_filter_of_disjoint
  have hmem (i : ι) : U i ∩ V i ∈ 𝓝 (x i) := Filter.inter_mem (hU i) (hV i)
  choose e r hr hatlas hxe hex hsU htgt hpres using fun i ↦
    Manifold.Orientation.exists_mem_maximalAtlas_isOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o (hmem i)
  have hsU' (i : ι) : (e i).source ⊆ U i := (hsU i).trans Set.inter_subset_left
  have hdisj : Pairwise fun i j ↦ Disjoint (e i).source (e j).source := fun i j hij ↦
    (hVd hij).mono
      ((hsU i).trans Set.inter_subset_right) ((hsU j).trans Set.inter_subset_right)
  have hc (i : ι) : Metric.ball 0 (r i) ⊆ (e i).target := (htgt i).ge
  refine ⟨e, r, hr, hc, hpres, hatlas, hxe, htgt, hex, fun i ↦ ?_, hsU', hdisj,
    fun i ↦ (range_ofChart_subset_source _ _ _ _).trans (hsU' i), fun i j hij ↦
      (hdisj hij).mono (range_ofChart_subset_source _ _ _ _)
        (range_ofChart_subset_source _ _ _ _)⟩
  rw [ofChart_apply_zero, ← hex i, (e i).left_inv (hxe i)]

/-- **Coordinate discs with a smooth coordinate.** On a smooth surface `M` modelled on `ℝ²` with a
smooth orientation `o`, every point `x` is the centre of a coordinate disc for
`o.toHomologicalOrientation` whose coordinate is smooth on its range: the coordinate disc
`ofChart` of an oriented chart of the maximal smooth atlas. -/
theorem exists_contMDiffOn_coord (o : Manifold.Orientation (𝓡 2) M (Fin 2)) (x : M) :
    ∃ φ : CoordinateDisc (o.toHomologicalOrientation finrank_euclideanSpace_fin), φ 0 = x ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ φ.coord (Set.range φ) := by
  obtain ⟨e, r, hr, hc, he, hea, -, -, -, hx, -⟩ := exists_ofChart_pairwise_disjoint o
    (x := fun _ : Unit ↦ x) (Function.injective_of_subsingleton _) (U := fun _ ↦ Set.univ)
    fun _ ↦ Filter.univ_mem
  exact ⟨_, hx (), contMDiffOn_coord_ofChart (e ()) (hr ()) (hc ()) (he ()) (hea ())⟩

end CoordinateDisc
end SymplecticGeometry

end
