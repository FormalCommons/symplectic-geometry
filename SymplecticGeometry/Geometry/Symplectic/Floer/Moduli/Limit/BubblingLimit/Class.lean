/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryChainClass
import SymplecticGeometry.Algebra.BigOperators.Finprod
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import TauCeti.Geometry.Manifold.LocallyEquiconnected

/-!
# The class of a sequence of Floer trajectories through the levels and trees of its limit

Let `x_k` be Floer trajectories of type `(σ, γx, γy, β)` with `L + 1` cylinders, each cylinder
`r` carrying a chain of levels with limit cylinders `v r j` and bubbling points `Z r j`, as in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryChainClass`, and let the
sphere components of `x_k` have a fixed combinatorial type with limits and trees of spheres, as in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentClass`. Let `U j z` be
the spheres of the trees of the limit at the points `z ∈ Z j ∪ P j` of the levels `j`, related to
the trees of the limit cylinders and to the trees of the sphere components by
`SymplecticGeometry.Floer.HasSphereSum`, as
`Trajectory.exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`) relates them.

This file shows that `β` differs from the concatenation
of the classes `CylinderClass.ofAsymptotic` of the limit cylinders `v r j` by minus the sum of the
spherical classes of all the spheres `U j z`, in `H₂(M; ℤ)`: the form of the field
`SymplecticGeometry.Floer.BubblingLimit.vsub_chain_ofAsymptotic`.

## Proof

Both comparisons below hold for all large `k` along the subsequence; neither side of the
identity depends on `k`, so one such `k` is enough. The difference splits, through the
concatenation of the classes of the cylinders of `x_k`, into
the class identity of `x_k` itself (`PreTrajectory.val_vsub_chain_cylinderClass`), which gives
minus the classes of its sphere components, and the comparison of the cylinders of `x_k` with the
limit cylinders,
`exists_pos_forall_eventually_coe_chain_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`,
which gives minus the classes of the trees of the limit cylinders. The classes of the sphere
components are those of the trees `U j z` minus those of the trees of the limit cylinders
(`Trajectory.exists_pos_forall_eventually_sum_sphericalClass_sphereMap_eq_sum_sub`), so the
latter cancel.

## Main results

* `Floer.Trajectory.exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass`: the
  class identity.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1, on how the homology class passes to the limit.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

open Classical in
/-- **The class of a sequence of trajectories through the levels and the trees of its limit.**
Take the trajectories `x_k`, their `L + 1` cylinders, the chains of levels `c r j`, `v r j`,
`Z r j` on them and the loops `γ r j`, `g r` with the hypotheses of
`exists_pos_forall_eventually_coe_chain_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(in particular `hc`, `hneck`, `hend₀`, `hend₁` and the constant number `L + 1` of cylinders `hL`
are hypotheses here). There are `η₁ > 0` and a
positive function `δ₀` on the simplex with the following property.

Let `η r j < η₁`, `χ` a subsequence, and `T r j z` trees of spheres of the limit cylinders at
their bubbling points along `χ`, balanced for `η r j`, attached, and with `v r j` tending at `z`
to the value at `∞` of the root sphere, as there. Let the sphere components of `x_{χ k}` have the
data of `exists_pos_forall_eventually_sum_sphericalClass_sphereMap_eq_sum_sub` for the sequence
`x ∘ χ`: equivalences `f k` between `Fin NS` and the sphere components carrying a forest `p`,
reparametrizations `g' k a`, limits `SL a` with gaps `ηS a < δ₀ (SL a).b₀` and trees of spheres
`u a`. Number the levels by `Fin N` through an equivalence `lev` with the pairs `⟨r, j⟩`, let
the root components lie on the levels `i a` at the points `(s₀ a, t₀ a)`, and let `U j z` be the
spheres of trees `R j z` at the points of `Z (lev j) ∪ P j`, related by `HasSphereSum` to the
spheres of the trees `T (lev j) z` and of the sphere components as there.

Then `β` minus the concatenation over the cylinders `r` of the concatenations of the classes
`CylinderClass.ofAsymptotic` of the limits `v r j`, read from the loop of `γy` to that of `γx`, is
minus the sum of the spherical classes of all the spheres `U j z`, in `H₂(M; ℤ)`. The class of
`x_k` is not a hypothesis: it is the field `PreTrajectory.vsub_chain_ofAsymptotic` of `x_k`. -/
theorem exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
    {x : ℕ → Trajectory σ γx γy β} {L : ℕ} (hL : ∀ k, (x k).domain.length = L)
    {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
    {ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n} {Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)}
    {v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M} {m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ}
    (hZ : ∀ r j, (Z r j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t))
    (hvint : ∀ r j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j))
        (univ ×ˢ Ico 0 1))
    (hm : ∀ r j, ∀ z ∈ Z r j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian
            ((x k).flowLine (Fin.cast (congrArg (· + 1) (hL k).symm) r)) (c r j k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
            (c r j k + w.1, w.2)) y) atTop
      (𝓝 (m r j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j) y)))
    {γ : ∀ r, Fin (K r + 2) → C(AddCircle (1 : ℝ), M)} (hv : ∀ r j, Continuous (v r j))
    (hv₀ : ∀ r j, ∀ t : unitInterval,
      Tendsto (v r j) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ r j.castSucc).toLoop t)))
    (hv₁ : ∀ r j, ∀ t : unitInterval,
      Tendsto (v r j) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ r j.succ).toLoop t)))
    (hconv : ∀ r j, TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
        (c r j k + y.1, y.2))) (fun y ↦ e (v r j y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z r j})
    (hc : ∀ r, ∀ j : Fin (K r), Tendsto (fun k ↦ c r j.succ k - c r j.castSucc k) atTop atTop)
    (hneck : ∀ r, ∀ j : Fin (K r), ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c r j.castSucc k + R ≤ s →
      s ≤ c r j.succ k - R → ∀ t : ℝ,
        dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
          (e (γ r j.succ.castSucc t)) < ε)
    (hend₀ : ∀ r, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c r 0 k - R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
        (e (γ r 0 t)) < ε)
    (hend₁ : ∀ r, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c r (Fin.last (K r)) k + R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r) (s, t)))
        (e (γ r (Fin.last (K r + 1)) t)) < ε)
    {g : Fin (L + 2) → C(AddCircle (1 : ℝ), M)} (hγ₀ : ∀ r, γ r 0 = g r.castSucc)
    (hγ₁ : ∀ r, γ r (Fin.last (K r + 1)) = g r.succ) (hg₀ : g 0 = periodicSolutionLoop γy)
    (hg₁ : g (Fin.last (L + 1)) = periodicSolutionLoop γx) :
    ∃ η₁ > 0, ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃η : ∀ r, Fin (K r + 1) → ℝ⦄, (∀ r j, η r j < η₁) → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ r j, ∀ z : Z r j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian
            ((x (χ k)).flowLine (Fin.cast (congrArg (· + 1) (hL (χ k)).symm) r))
            (c r j (χ k) + w.1, w.2))
          (σ.J ((ℓ r j).curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (Fin.cast (congrArg (· + 1) (hL (χ k)).symm) r)
            (c r j (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m r j z.val),
      (∀ r j z, (T r j z).IsBalanced (η r j)) → (∀ r j z, (T r j z).IsAttached (T r j z).sphere) →
      (∀ r j z, Tendsto (v r j) (𝓝[≠] z.val) (𝓝 ((T r j z).sphere (T r j z).root ∞))) →
      ∀ ⦃NS : ℕ⦄ ⦃p : Fin NS → Option (Fin NS)⦄
        (f : ∀ k, Fin NS ≃ {w // w ∉ range (x (χ k)).domain.cylinders}),
        (∀ k a, (x (χ k)).domain.parent (f k a) = (p a).map (f k)) →
        ∀ (g' : ℕ → Fin NS → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ),
        (∀ k a, IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g' k a)) →
        ∀ ⦃δ : ℝ⦄ (ηS : Fin NS → ℝ)
          (SL : ∀ a, SphereBubbleTreeLimit e δ (ηS a) (fun k ↦ x (χ k)) (fun k ↦ f k a)
            (fun k ↦ g' k a)),
        (∀ a, ηS a < δ₀ (SL a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (SL a).atInfty.Z) →
        ∀ (S : Fin NS → BubbleLevelTree 0) (u : ∀ d, (S d).ι → OnePoint ℂ → M),
        (∀ d, (SL d).IsBubbleLevelTreeOf (S d) (u d)) →
        ∀ ⦃N : ℕ⦄ (lev : Fin N ≃ Σ r, Fin (K r + 1)) (i : Fin NS → Fin N) (s₀ : Fin NS → ℝ)
          (t₀ : Fin NS → AddCircle (1 : ℝ)) (P : Fin N → Finset (ℝ × ℝ))
          (R : Fin N → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ j z, (R j z).ι → OnePoint ℂ → M)
          (hU : ∀ j, ∀ z ∈ Z (lev j).1 (lev j).2 ∪ P j, ∀ X, Continuous (U j z X)),
        (∀ j (z : Z (lev j).1 (lev j).2), HasSphereSum.{0} (U j z) fun φ ↦
          ∑ q, φ ((T (lev j).1 (lev j).2 z).sphere q) +
          ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.val.1 ∧ t₀ a = z.val.2,
            ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        (∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z (lev j).1 (lev j).2 ∧
          HasSphereSum.{0} (U j z) fun φ ↦
            ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        (∀ a, p a = none →
          (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (lev (i a)).1 (lev (i a)).2 →
          (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) →
          HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
            fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        (β -ᵥ (CylinderClass.chain g fun r ↦
            (CylinderClass.chain (γ r) fun j ↦ CylinderClass.ofAsymptotic (hv r j)
              (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j)).cast
              (hγ₀ r) (hγ₁ r)).cast hg₀ hg₁).val =
          -(∑ j, ∑ z : ↥(Z (lev j).1 (lev j).2 ∪ P j), ∑ X,
            sphericalClass ⟨U j z X, hU j z z.property X⟩).val := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have := Manifold.locallyEquiconnectedSpace I M
  obtain ⟨W, l, h⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := M)
  obtain ⟨η₁, hη₁, HA⟩ :=
    exists_pos_forall_eventually_coe_chain_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass he
      he_inj hL hZ hvper hvint hm hv hv₀ hv₁ hconv hc hneck hend₀ hend₁ hγ₀ hγ₁ hg₀ hg₁ h
  obtain ⟨δ₀, hδ₀, HB⟩ := exists_pos_forall_eventually_sum_sphericalClass_sphereMap_eq_sum_sub σ he
    he_inj
  refine ⟨η₁, hη₁, δ₀, hδ₀, fun η hη χ hχ T hTb hTa hTv NS p f hp g' hg' δ ηS SL hηS hSL0 S u hSu
    N lev i s₀ t₀ P R U hU hRZ hP hroot ↦ ?_⟩
  -- The statement does not depend on `k`: it is enough that the two comparisons hold at one `k`.
  obtain ⟨k, hA, hB⟩ := ((HA hη hχ T hTb hTa hTv).and
    (HB (fun k ↦ x (χ k)) f hp g' hg' ηS SL hηS hSL0 S u hSu i s₀ t₀
      (fun j ↦ Z (lev j).1 (lev j).2) P (fun j ↦ hZ _ _) R U hU
      (fun j z q ↦ (T (lev j).1 (lev j).2 z).sphere q)
      (fun j z q ↦ ((T (lev j).1 (lev j).2 z).contMDiff_sphere q).continuous) hRZ hP hroot)).exists
  set V := CylinderClass.chain g fun r ↦
    (CylinderClass.chain (γ r) fun j ↦ CylinderClass.ofAsymptotic (hv r j)
      (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j)).cast (hγ₀ r) (hγ₁ r)
  set y := x (χ k)
  -- The class identity of `x_{χ k}`.
  have hx := y.toPreTrajectory.val_vsub_chain_cylinderClass
  rw [PreTrajectory.sum_attachedSphereClass, finsum_cond_eq_sum_of_equiv _ (f k)] at hx
  -- The comparison of the cylinders of `x_{χ k}` with the limit cylinders, read between the
  -- loops of `γy` and `γx`.
  have hV : V.cast hg₀ hg₁ = (V.cast (hg₀.trans y.loop_zero.symm)
      (hg₁.trans y.loop_last.symm)).cast y.loop_zero y.loop_last := by
    rw [CylinderClass.cast_cast]
  rw [← CylinderClass.vsub_add_vsub_cancel β
      ((CylinderClass.chain y.loop y.cylinderClass).cast y.loop_zero y.loop_last), hV,
    AddSubgroup.coe_add, CylinderClass.coe_cast_vsub_cast]
  -- The sphere components of the trajectories, through the trees of the limit.
  have hT : ∑ j : Fin N, ∑ z : Z (lev j).1 (lev j).2, ∑ q,
      sphericalClass ⟨(T (lev j).1 (lev j).2 z).sphere q,
        ((T (lev j).1 (lev j).2 z).contMDiff_sphere q).continuous⟩ =
      ∑ r, ∑ j, ∑ z : Z r j, ∑ q, sphericalClass
        ⟨(T r j z).sphere q, ((T r j z).contMDiff_sphere q).continuous⟩ := by
    rw [Fintype.sum_equiv lev _ (fun rj ↦ ∑ z : Z rj.1 rj.2, ∑ q, sphericalClass
      ⟨(T rj.1 rj.2 z).sphere q, ((T rj.1 rj.2 z).contMDiff_sphere q).continuous⟩)
      fun _ ↦ rfl, Fintype.sum_sigma]
  rw [hx, hA, ← AddSubgroup.coe_neg, ← AddSubgroup.coe_neg, ← AddSubgroup.coe_add]
  congr 1
  simp only [y] at hB ⊢
  rw [hB, Finset.sum_sub_distrib, hT]
  abel

end SymplecticGeometry.Floer.Trajectory

end
