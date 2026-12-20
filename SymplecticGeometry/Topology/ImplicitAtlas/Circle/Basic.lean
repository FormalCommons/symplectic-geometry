/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic
public import TauCeti.Topology.ImplicitAtlas.Subatlas
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction

/-!
# Circle-equivariant implicit atlases

Let the circle `S¹` (Mathlib's `Circle`) act on `X`, and let `𝒜` be an implicit atlas with
boundary on `X` (`TauCeti.ImplicitAtlasWithBoundary`). An **`S¹`-equivariant structure** on `𝒜`
(`SymplecticGeometry.CircleEquivariantAtlas`, Pardon's Definition 8.2.1) is a jointly continuous
action of `S¹` on every thickening `X_I` that commutes with the action of `Γ_I`, is identified
with the given action on `X` by the base homeomorphism `X_∅ ≃ₜ X`, makes the footprint maps
`ψ_IJ` equivariant and the Kuranishi maps `s_α` invariant, and preserves the regular loci
`X_I^reg` and the boundaries `∂X_I`. The circle thus acts trivially on the obstruction spaces.
The invariance of the images `U_IJ` of the footprint maps is not asked for: it follows from the
equivariance of the footprint maps
(`SymplecticGeometry.CircleEquivariantAtlas.circleAct_mem_range_footprintMap`).

## Main definitions and results

* `SymplecticGeometry.CircleEquivariantAtlas`: the structure.
* `SymplecticGeometry.CircleEquivariantAtlas.mulAction` and
  `SymplecticGeometry.CircleEquivariantAtlas.continuousSMul`: the action on a thickening as a
  continuous `MulAction`, to be used as a local instance.
* `SymplecticGeometry.CircleEquivariantAtlas.deformationCircleAction`: the induced jointly
  continuous action on Tau Ceti's deformation spaces `D_(I,J,B)`
  (`TauCeti.ImplicitAtlas.Core.deformationSpace`), trivial on the obstruction and parameter
  coordinates. It commutes with the action of `Γ_B`
  (`SymplecticGeometry.CircleEquivariantAtlas.deformationCircleAction_deformationAction`) and
  carries the support of `K` to the support of `z • K`
  (`SymplecticGeometry.CircleEquivariantAtlas.deformationCircleAction_mem_deformationSupport_iff`),
  so it preserves the supports of invariant sets. The comparison maps of deformation spaces
  commute with it (`deformationMap_deformationCircleAction`).
* `SymplecticGeometry.CircleEquivariantAtlas.deformationMulAction` and
  `SymplecticGeometry.CircleEquivariantAtlas.deformationContinuousSMul`: that action as a
  continuous `MulAction` on `TopCat.of (D_(I,J,B))`, to be used as a local instance, which commutes
  with the action of `Γ_B` (`SymplecticGeometry.CircleEquivariantAtlas.deformationSMulCommClass`).
* `SymplecticGeometry.CircleEquivariantAtlas.deformationBoundaryCircleAction`: the restriction
  (`MonoidHom.restrictHomeomorph`) of that action to Tau Ceti's physical boundary
  `∂ₓD = 𝒜.deformationBoundary I hJB ⊆ D_(I,J,B)`, which is invariant since the boundaries of the
  thickenings are; it is jointly continuous and commutes with Tau Ceti's `deformationBoundaryMap`.
  As a continuous `MulAction` it is
  `SymplecticGeometry.CircleEquivariantAtlas.deformationBoundaryMulAction`, with
  `SymplecticGeometry.CircleEquivariantAtlas.deformationBoundaryContinuousSMul`, and it commutes
  with the action of `Γ_B`
  (`SymplecticGeometry.CircleEquivariantAtlas.deformationBoundarySMulCommClass`).
* `SymplecticGeometry.CircleEquivariantAtlas.relabel` and
  `SymplecticGeometry.CircleEquivariantAtlas.subatlas`: the restriction of an equivariant
  structure on an implicit atlas without boundary to its relabellings
  (`TauCeti.ImplicitAtlas.relabel`) and to its subatlases (`TauCeti.ImplicitAtlas.restrict`).

The invariance of the deformation spaces under the circle is proved as Tau Ceti proves their
invariance under `Γ_B` for `TauCeti.ImplicitAtlas.Core.deformationAction`.

Tau Ceti relabels and restricts only atlases without boundary, so `relabel` and `subatlas` are
stated for those, seen as atlases with empty boundary
(`TauCeti.ImplicitAtlas.toImplicitAtlasWithBoundary`). As in Tau Ceti's
`TauCeti.ImplicitAtlas.IsLocallyOrientable.restrict`, the subatlas is reduced to the relabelling
along the inclusion of the indices (`TauCeti.ImplicitAtlas.restrict_eq_relabel`): `subatlas` has
the actions of that relabelling, so that `circleAct_subatlas` holds by definition, and each of
its conditions is carried over along that equality.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.2.1
-/

public section

open Set TauCeti TauCeti.ImplicitAtlas Pointwise

namespace SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}

/-- An **`S¹`-equivariant structure** on an implicit atlas with boundary `𝒜` on a space `X`
with an action of the circle: an action `circleAct I` of `Circle` on every thickening `X_I` by
homeomorphisms, jointly continuous, commuting with the action of `Γ_I`, extending the action on
`X` through the base homeomorphism `X_∅ ≃ₜ X`, such that the footprint maps are equivariant, the
Kuranishi maps are invariant, and the regular loci and the boundaries are invariant. The
invariance of the images of the footprint maps follows
(`CircleEquivariantAtlas.circleAct_mem_range_footprintMap`).

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the equivariant atlases. -/
@[ext]
structure CircleEquivariantAtlas (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
    [MulAction Circle X] [ContinuousSMul Circle X] where
  /-- The action of the circle on the thickening `X_I`. -/
  circleAct : ∀ I : Finset A, Circle →* (T I ≃ₜ T I)
  continuous_circleAct : ∀ I : Finset A,
    Continuous fun p : Circle × T I ↦ circleAct I p.1 p.2
  /-- The actions of the circle and of `Γ_I` on `X_I` commute. -/
  circleAct_act : ∀ (I : Finset A) (z : Circle) (g : (α : I) → Γ α) (x : T I),
    circleAct I z (act I g x) = act I g (circleAct I z x)
  /-- The action on `X_∅` is the action on `X`. -/
  baseHomeomorph_circleAct : ∀ (z : Circle) (x : T ∅),
    𝒜.baseHomeomorph (circleAct ∅ z x) = z • 𝒜.baseHomeomorph x
  /-- The Kuranishi maps are invariant. -/
  kuranishi_circleAct : ∀ (I : Finset A) (α : I) (z : Circle) (x : T I),
    𝒜.kuranishi I α (circleAct I z x) = 𝒜.kuranishi I α x
  /-- The footprint maps are equivariant. -/
  footprintMap_circleAct : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (z : Circle)
    (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : circleAct J z x ∈ kuranishiZeroSet 𝒜.kuranishi I J),
    𝒜.footprintMap h ⟨circleAct J z x, hx⟩ = circleAct I z (𝒜.footprintMap h x)
  circleAct_mem_regLocus : ∀ (I : Finset A) (z : Circle) (x : T I),
    x ∈ 𝒜.regLocus I → circleAct I z x ∈ 𝒜.regLocus I
  circleAct_mem_boundary : ∀ (I : Finset A) (z : Circle) (x : T I),
    x ∈ 𝒜.boundary I → circleAct I z x ∈ 𝒜.boundary I

attribute [simp] CircleEquivariantAtlas.kuranishi_circleAct

namespace CircleEquivariantAtlas

variable {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-- Since the Kuranishi maps are invariant, the zero sets `Z_IJ` are invariant under the
circle. -/
theorem circleAct_mem_kuranishiZeroSet_iff {I J : Finset A} (z : Circle) {x : T J} :
    𝒮.circleAct J z x ∈ kuranishiZeroSet 𝒜.kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜.kuranishi I J := by
  simp

@[simp]
theorem circleAct_mem_regLocus_iff (I : Finset A) (z : Circle) (x : T I) :
    𝒮.circleAct I z x ∈ 𝒜.regLocus I ↔ x ∈ 𝒜.regLocus I :=
  ⟨fun h ↦ by simpa using 𝒮.circleAct_mem_regLocus I z⁻¹ _ h, 𝒮.circleAct_mem_regLocus I z x⟩

@[simp]
theorem circleAct_mem_boundary_iff (I : Finset A) (z : Circle) (x : T I) :
    𝒮.circleAct I z x ∈ 𝒜.boundary I ↔ x ∈ 𝒜.boundary I :=
  ⟨fun h ↦ by simpa using 𝒮.circleAct_mem_boundary I z⁻¹ _ h, 𝒮.circleAct_mem_boundary I z x⟩

/-- The images `U_IJ` of the footprint maps are invariant under the circle. -/
theorem circleAct_mem_range_footprintMap {I J : Finset A} (h : I ⊆ J) (z : Circle) {y : T I}
    (hy : y ∈ range (𝒜.footprintMap h)) : 𝒮.circleAct I z y ∈ range (𝒜.footprintMap h) := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨⟨_, (𝒮.circleAct_mem_kuranishiZeroSet_iff z).2 x.property⟩,
    𝒮.footprintMap_circleAct h z x _⟩

/-! ### The action on a thickening as an instance -/

/-- The action of the circle on the thickening `X_I`, as a `MulAction`; it is meant to be used
as a local instance. -/
noncomputable abbrev mulAction (I : Finset A) : MulAction Circle (T I) :=
  MulAction.compHom _ (𝒮.circleAct I)

/-- Under `CircleEquivariantAtlas.mulAction`, `z • x` is `circleAct I z x`. -/
theorem smul_def (I : Finset A) (z : Circle) (x : T I) :
    (letI := 𝒮.mulAction I; z • x) = 𝒮.circleAct I z x :=
  (rfl)

/-- The action `CircleEquivariantAtlas.mulAction` of the circle on a thickening is jointly
continuous. -/
theorem continuousSMul (I : Finset A) :
    letI := 𝒮.mulAction I; ContinuousSMul Circle (T I) :=
  letI := 𝒮.mulAction I
  ⟨by simpa only [smul_def] using 𝒮.continuous_circleAct I⟩

/-! ### Deformation spaces -/

/-- The deformation space `D_(I,J,B)` is invariant under the circle acting on the
coordinate `x ∈ X_J` alone. -/
private theorem mem_deformationSpace_circleAct {I J B : Finset A} {hJB : J ⊆ B} (z : Circle)
    {p : ((α : B) → E α) × (B → ℝ) × T J} (hp : p ∈ 𝒜.deformationSpace I hJB) :
    (p.1, p.2.1, 𝒮.circleAct J z p.2.2) ∈ 𝒜.deformationSpace I hJB := by
  obtain ⟨ht, htI, hs, h, hx, hreg⟩ := Core.mem_deformationSpace.1 hp
  refine Core.mem_deformationSpace.2
    ⟨ht, htI, fun α ↦ ?_, h, (𝒮.circleAct_mem_kuranishiZeroSet_iff z).2 hx, ?_⟩
  · rw [𝒮.kuranishi_circleAct]
    exact hs α
  · rw [𝒮.footprintMap_circleAct h z ⟨p.2.2, hx⟩]
    exact 𝒮.circleAct_mem_regLocus _ _ _ hreg

private theorem mem_deformationSpace_circleAct_iff {I J B : Finset A} {hJB : J ⊆ B}
    (z : Circle) (p : ((α : B) → E α) × (B → ℝ) × T J) :
    p ∈ 𝒜.deformationSpace I hJB ↔
      (p.1, p.2.1, 𝒮.circleAct J z p.2.2) ∈ 𝒜.deformationSpace I hJB :=
  ⟨𝒮.mem_deformationSpace_circleAct z, fun h ↦ by
    simpa using 𝒮.mem_deformationSpace_circleAct z⁻¹ h⟩

/-- The homeomorphism of `E_B × ℝ^B × X_J` by which `z` acts on the coordinate in `X_J`. -/
private def deformationCircleHomeomorph (J B : Finset A) (z : Circle) :
    ((α : B) → E α) × (B → ℝ) × T J ≃ₜ ((α : B) → E α) × (B → ℝ) × T J :=
  (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr (𝒮.circleAct J z))

/-- **The action of the circle on the deformation space** `D_(I,J,B)`: trivial on the
obstruction coordinates `e ∈ E_B` and the parameters `t ∈ ℝ^B`, and by `circleAct J` on the
coordinate `x ∈ X_J`. -/
def deformationCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Circle →* (𝒜.deformationSpace I hJB ≃ₜ 𝒜.deformationSpace I hJB) where
  toFun z := (𝒮.deformationCircleHomeomorph J B z).subtype
    (𝒮.mem_deformationSpace_circleAct_iff z)
  map_one' := by
    ext p : 2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [deformationCircleHomeomorph]
  map_mul' z w := by
    ext p : 2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [deformationCircleHomeomorph]

@[simp]
theorem val_deformationCircleAction_apply {I J B : Finset A} {hJB : J ⊆ B} (z : Circle)
    (p : 𝒜.deformationSpace I hJB) :
    (𝒮.deformationCircleAction I hJB z p).val =
      (p.val.1, p.val.2.1, 𝒮.circleAct J z p.val.2.2) :=
  (rfl)

/-- The action of the circle on `D_(I,J,B)` is jointly continuous. -/
theorem continuous_deformationCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Continuous fun q : Circle × 𝒜.deformationSpace I hJB ↦
      𝒮.deformationCircleAction I hJB q.1 q.2 := by
  have hfun : (fun q : Circle × 𝒜.deformationSpace I hJB ↦
      (𝒮.deformationCircleAction I hJB q.1 q.2).val) =
      fun q ↦ (q.2.val.1, q.2.val.2.1, 𝒮.circleAct J q.1 q.2.val.2.2) :=
    funext fun q ↦ 𝒮.val_deformationCircleAction_apply q.1 q.2
  refine continuous_induced_rng.2 ?_
  rw [Function.comp_def, hfun]
  have hval : Continuous fun q : Circle × 𝒜.deformationSpace I hJB ↦ q.2.val :=
    continuous_subtypeVal.comp continuous_snd
  exact hval.fst.prodMk (hval.snd.fst.prodMk
    ((𝒮.continuous_circleAct J).comp (continuous_fst.prodMk hval.snd.snd)))

/-- The actions of the circle and of `Γ_B` on `D_(I,J,B)` commute. -/
theorem deformationCircleAction_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (z : Circle) (g : (α : B) → Γ α) (p : 𝒜.deformationSpace I hJB) :
    𝒮.deformationCircleAction I hJB z (𝒜.deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (𝒮.deformationCircleAction I hJB z p) := by
  apply Subtype.ext
  rw [val_deformationCircleAction_apply, Core.val_deformationAction_apply,
    Core.val_deformationAction_apply, val_deformationCircleAction_apply, 𝒮.circleAct_act]

/-- The circle carries the support `Z_K ⊆ D_(I,J,B)` of `K ⊆ X` to the support of `z • K`. -/
theorem deformationCircleAction_mem_deformationSupport_iff {I J B : Finset A} {hJB : J ⊆ B}
    (z : Circle) (p : 𝒜.deformationSpace I hJB) (K : Set X) :
    𝒮.deformationCircleAction I hJB z p ∈ 𝒜.deformationSupport I hJB (z • K) ↔
      p ∈ 𝒜.deformationSupport I hJB K := by
  simp only [Core.mem_deformationSupport, val_deformationCircleAction_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hx, hK⟩ ↦ ?_, fun ⟨hx, hK⟩ ↦ ?_⟩
  · refine ⟨(𝒮.circleAct_mem_kuranishiZeroSet_iff z).1 hx, ?_⟩
    rwa [𝒮.footprintMap_circleAct (Finset.empty_subset J) z ⟨_, _⟩,
      𝒮.baseHomeomorph_circleAct, Set.smul_mem_smul_set_iff] at hK
  · refine ⟨(𝒮.circleAct_mem_kuranishiZeroSet_iff z).2 hx, ?_⟩
    rwa [𝒮.footprintMap_circleAct (Finset.empty_subset J) z ⟨_, hx⟩,
      𝒮.baseHomeomorph_circleAct, Set.smul_mem_smul_set_iff]

/-- The supports of an invariant set `K ⊆ X` are invariant under the circle. -/
theorem deformationCircleAction_mem_deformationSupport_iff_of_smul_eq {I J B : Finset A}
    {hJB : J ⊆ B} {K : Set X} (hK : ∀ z : Circle, z • K = K) (z : Circle)
    (p : 𝒜.deformationSpace I hJB) :
    𝒮.deformationCircleAction I hJB z p ∈ 𝒜.deformationSupport I hJB K ↔
      p ∈ 𝒜.deformationSupport I hJB K := by
  conv_lhs => rw [← hK z]
  exact 𝒮.deformationCircleAction_mem_deformationSupport_iff z p K

/-- The comparison map `D_(I,J,B) ⟶ D_(I',J',B)` of deformation spaces, with no new obstruction
coordinates, commutes with the action of the circle. -/
theorem deformationMap_deformationCircleAction {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (z : Circle) (p : 𝒜.deformationSpace I hJB) :
    𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
        (𝒮.deformationCircleAction I hJB z p) 0 =
      𝒮.deformationCircleAction I' (hJ'J.trans hJB) z
        (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · simp
  · simp
  · simp only [val_deformationCircleAction_apply, Core.val_deformationMap_snd_snd]
    exact 𝒮.footprintMap_circleAct hJ'J z ⟨_, _⟩ _

/-! ### The action on a deformation space as an instance -/

/-- The action `deformationCircleAction` of the circle on the deformation space `D_(I,J,B)`, as a
`MulAction`; it is meant to be used as a local instance. -/
noncomputable abbrev deformationMulAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    MulAction Circle (TopCat.of (𝒜.deformationSpace I hJB)) :=
  MulAction.compHom _ (𝒮.deformationCircleAction I hJB)

/-- Under `deformationMulAction`, `z • p` is `deformationCircleAction I hJB z p`. -/
theorem deformation_smul_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle)
    (p : TopCat.of (𝒜.deformationSpace I hJB)) :
    (letI := 𝒮.deformationMulAction I hJB; z • p) = 𝒮.deformationCircleAction I hJB z p :=
  (rfl)

/-- The action `deformationMulAction` of the circle on a deformation space is jointly
continuous. -/
theorem deformationContinuousSMul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationMulAction I hJB
    ContinuousSMul Circle (TopCat.of (𝒜.deformationSpace I hJB)) :=
  letI := 𝒮.deformationMulAction I hJB
  ⟨𝒮.continuous_deformationCircleAction I hJB⟩

/-- The action `deformationMulAction` of the circle on a deformation space commutes with the
action of `Γ_B` (`deformationCircleAction_deformationAction`). -/
theorem deformationSMulCommClass (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationMulAction I hJB
    SMulCommClass ((α : B) → Γ α) Circle (TopCat.of (𝒜.deformationSpace I hJB)) :=
  letI := 𝒮.deformationMulAction I hJB
  ⟨fun g z p ↦ (𝒮.deformationCircleAction_deformationAction z g p).symm⟩

/-- For a set `K` invariant under the circle, the circle preserves the complement of the support
of `K` in `D_(I,J,B)`. -/
theorem mapsTo_smul_compl_deformationSupport {K : Set X} (hK : ∀ z : Circle, z • K = K)
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle) :
    letI := 𝒮.deformationMulAction I hJB
    Set.MapsTo (z • · : TopCat.of (𝒜.deformationSpace I hJB) → _) (𝒜.deformationSupport I hJB K)ᶜ
      (𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp h ↦ hp ((𝒮.deformationCircleAction_mem_deformationSupport_iff_of_smul_eq hK z p).1 h)

/-! ### The action of the circle on the physical boundary -/

/-- The physical boundary `∂ₓD ⊆ D_(I,J,B)` is invariant under the circle. -/
theorem deformationCircleAction_mem_deformationBoundary_iff {I J B : Finset A} {hJB : J ⊆ B}
    (z : Circle) (p : 𝒜.deformationSpace I hJB) :
    𝒮.deformationCircleAction I hJB z p ∈ 𝒜.deformationBoundary I hJB ↔
      p ∈ 𝒜.deformationBoundary I hJB := by
  simp only [ImplicitAtlasWithBoundary.mem_deformationBoundary, val_deformationCircleAction_apply,
    circleAct_mem_boundary_iff]

/-- **The action of the circle on the physical boundary** `∂ₓD ⊆ D_(I,J,B)`: the restriction
`MonoidHom.restrictHomeomorph` of `deformationCircleAction` to this invariant subset. -/
noncomputable def deformationBoundaryCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Circle →* (𝒜.deformationBoundary I hJB ≃ₜ 𝒜.deformationBoundary I hJB) :=
  (𝒮.deformationCircleAction I hJB).restrictHomeomorph _ fun z p hp ↦
    (𝒮.deformationCircleAction_mem_deformationBoundary_iff z p).2 hp

theorem deformationBoundaryCircleAction_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCircleAction I hJB =
      (𝒮.deformationCircleAction I hJB).restrictHomeomorph _ fun z p hp ↦
        (𝒮.deformationCircleAction_mem_deformationBoundary_iff z p).2 hp :=
  (rfl)

@[simp]
theorem coe_deformationBoundaryCircleAction_apply {I J B : Finset A} {hJB : J ⊆ B} (z : Circle)
    (p : 𝒜.deformationBoundary I hJB) :
    (𝒮.deformationBoundaryCircleAction I hJB z p : 𝒜.deformationSpace I hJB) =
      𝒮.deformationCircleAction I hJB z p := by
  rw [deformationBoundaryCircleAction_def]
  -- `p` is a point of the boundary as a `SubMulAction`, and the lemma takes a point of the
  -- underlying set as a type: the two types agree only up to unfolding the coercion.
  exact MonoidHom.restrictHomeomorph_apply_coe _ _ _ z p

/-- The action of the circle on the physical boundary is jointly continuous. -/
theorem continuous_deformationBoundaryCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Continuous fun q : Circle × 𝒜.deformationBoundary I hJB ↦
      𝒮.deformationBoundaryCircleAction I hJB q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_deformationBoundaryCircleAction_apply]
  exact (𝒮.continuous_deformationCircleAction I hJB).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- The comparison map of physical boundary pieces commutes with the action of the circle
(`deformationMap_deformationCircleAction`). -/
theorem deformationBoundaryMap_deformationBoundaryCircleAction {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (z : Circle)
    (p : 𝒜.deformationBoundary I hJB) :
    𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB (𝒮.deformationBoundaryCircleAction I hJB z p) =
      𝒮.deformationBoundaryCircleAction I' (hJ'J.trans hJB) z
        (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p) := by
  apply Subtype.ext
  rw [ImplicitAtlasWithBoundary.coe_deformationBoundaryMap_apply,
    coe_deformationBoundaryCircleAction_apply, coe_deformationBoundaryCircleAction_apply,
    ImplicitAtlasWithBoundary.coe_deformationBoundaryMap_apply]
  exact 𝒮.deformationMap_deformationCircleAction hII' hI'J' hJ'J hJB z p.val

/-- The action `deformationBoundaryCircleAction` of the circle on the physical boundary, as a
`MulAction`; it is meant to be used as a local instance. -/
noncomputable abbrev deformationBoundaryMulAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    MulAction Circle (TopCat.of (𝒜.deformationBoundary I hJB)) :=
  MulAction.compHom _ (𝒮.deformationBoundaryCircleAction I hJB)

/-- Under `deformationBoundaryMulAction`, `z • p` is `deformationBoundaryCircleAction I hJB z p`. -/
theorem deformationBoundary_smul_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle)
    (p : TopCat.of (𝒜.deformationBoundary I hJB)) :
    (letI := 𝒮.deformationBoundaryMulAction I hJB; z • p) =
      𝒮.deformationBoundaryCircleAction I hJB z p :=
  (rfl)

/-- The action `deformationBoundaryMulAction` of the circle on the physical boundary is jointly
continuous. -/
theorem deformationBoundaryContinuousSMul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationBoundaryMulAction I hJB
    ContinuousSMul Circle (TopCat.of (𝒜.deformationBoundary I hJB)) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  ⟨𝒮.continuous_deformationBoundaryCircleAction I hJB⟩

/-- The action `deformationBoundaryMulAction` of the circle on the physical boundary commutes with
the action of `Γ_B` (`deformationCircleAction_deformationAction`). -/
theorem deformationBoundarySMulCommClass (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationBoundaryMulAction I hJB
    SMulCommClass ((α : B) → Γ α) Circle (TopCat.of (𝒜.deformationBoundary I hJB)) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  ⟨fun g z p ↦ Subtype.ext <| by
    rw [SubMulAction.val_smul, 𝒮.deformationBoundary_smul_def, 𝒮.deformationBoundary_smul_def,
      coe_deformationBoundaryCircleAction_apply, coe_deformationBoundaryCircleAction_apply,
      SubMulAction.val_smul]
    exact (𝒮.deformationCircleAction_deformationAction z g p.val).symm⟩

/-- For a set `K` invariant under the circle, the circle preserves the complement of the support
`Z_K ∩ ∂ₓD` of `K` on the physical boundary. -/
theorem mapsTo_smul_compl_preimage_deformationSupport {K : Set X}
    (hK : ∀ z : Circle, z • K = K) (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle) :
    letI := 𝒮.deformationBoundaryMulAction I hJB
    Set.MapsTo (z • · : TopCat.of (𝒜.deformationBoundary I hJB) → _)
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp h ↦ hp ((𝒮.deformationCircleAction_mem_deformationSupport_iff_of_smul_eq hK z p.val).1
    (by rwa [← coe_deformationBoundaryCircleAction_apply, ← deformationBoundary_smul_def]))

end CircleEquivariantAtlas

/-! ### Subatlases -/

namespace CircleEquivariantAtlas

variable {𝒜 : ImplicitAtlas Γ E ρ T act X d} [MulAction Circle X] [ContinuousSMul Circle X]

variable {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The restriction of a circle-equivariant structure on an implicit atlas `𝒜` to its
relabelling `𝒜.relabel f hf` along an embedding `f` of index types: the thickening of the
relabelled atlas at `I` is the thickening of `𝒜` at `f I`, with the same action. -/
noncomputable def relabel (𝒮 : CircleEquivariantAtlas 𝒜.toImplicitAtlasWithBoundary) :
    CircleEquivariantAtlas (𝒜.relabel f hf).toImplicitAtlasWithBoundary where
  circleAct I := 𝒮.circleAct (I.map f)
  continuous_circleAct I := 𝒮.continuous_circleAct _
  circleAct_act I z g x := by
    rw [relabelAct_apply]
    exact 𝒮.circleAct_act _ z _ x
  baseHomeomorph_circleAct z x := by
    have H := 𝒮.baseHomeomorph_circleAct z x
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at H ⊢
    rw [baseHomeomorph_relabel]
    exact H
  kuranishi_circleAct I α z x := by
    have H := 𝒮.kuranishi_circleAct _ ⟨f α, Finset.mem_map_of_mem _ α.property⟩ z x
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at H ⊢
    rw [kuranishi_relabel, relabelKuranishi_apply, relabelKuranishi_apply]
    exact H
  footprintMap_circleAct I J h z := by
    have H := 𝒮.footprintMap_circleAct (Finset.map_subset_map (f := f).2 h) z
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at H
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary]
    intro x hx
    rw [footprintMap_relabel, footprintMap_relabel]
    exact H ⟨x.val, _⟩ _
  circleAct_mem_regLocus I z x := by
    have H := 𝒮.circleAct_mem_regLocus (I.map f) z x
    rw [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary] at H ⊢
    rw [regLocus_relabel]
    exact H
  circleAct_mem_boundary I z x hx := by
    rw [ImplicitAtlas.boundary_toImplicitAtlasWithBoundary] at hx
    exact hx.elim

@[simp]
theorem circleAct_relabel (𝒮 : CircleEquivariantAtlas 𝒜.toImplicitAtlasWithBoundary)
    (I : Finset A') : (𝒮.relabel f hf).circleAct I = 𝒮.circleAct (I.map f) :=
  (rfl)

/-- The restriction of a circle-equivariant structure on an implicit atlas `𝒜` to the subatlas
`𝒜.restrict S hS` on a set `S` of indices whose footprints cover: the thickening of the subatlas
at `I` is the thickening of `𝒜` at the image of `I`, with the same action. -/
noncomputable def subatlas (𝒮 : CircleEquivariantAtlas 𝒜.toImplicitAtlasWithBoundary)
    (S : Set A) (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    CircleEquivariantAtlas (𝒜.restrict S hS).toImplicitAtlasWithBoundary :=
  have hS' : ⋃ I : Finset S, 𝒜.footprint (I.map (.subtype (· ∈ S))) = univ := by
    simpa only [footprint_restrict] using (𝒜.restrict S hS).iUnion_footprint
  -- `restrict` is not exposed outside Tau Ceti's module, so `restrict_eq_relabel` holds here
  -- only as a propositional equality: the actions are those of the relabelling, and each
  -- condition on them is moved along that equality.
  have h := congrArg ImplicitAtlas.toImplicitAtlasWithBoundary (restrict_eq_relabel 𝒜 S hS hS')
  { circleAct := (𝒮.relabel _ hS').circleAct
    continuous_circleAct := (𝒮.relabel _ hS').continuous_circleAct
    circleAct_act := (𝒮.relabel _ hS').circleAct_act
    baseHomeomorph_circleAct := by rw [h]; exact (𝒮.relabel _ hS').baseHomeomorph_circleAct
    kuranishi_circleAct := by rw [h]; exact (𝒮.relabel _ hS').kuranishi_circleAct
    footprintMap_circleAct := by rw [h]; exact (𝒮.relabel _ hS').footprintMap_circleAct
    circleAct_mem_regLocus := by rw [h]; exact (𝒮.relabel _ hS').circleAct_mem_regLocus
    circleAct_mem_boundary := by rw [h]; exact (𝒮.relabel _ hS').circleAct_mem_boundary }

@[simp]
theorem circleAct_subatlas (𝒮 : CircleEquivariantAtlas 𝒜.toImplicitAtlasWithBoundary)
    (S : Set A) (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ)
    (I : Finset S) : (𝒮.subatlas S hS).circleAct I = 𝒮.circleAct (I.map (.subtype (· ∈ S))) :=
  (rfl)

end CircleEquivariantAtlas

end SymplecticGeometry

end
