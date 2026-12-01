# Convexity

This is the detailed design of part 42 of `DESIGN.md`, *Convexity*. It covers
one milestone of `atlas/symplectic-group-actions.md`, *Convexity and
connectedness of moment-map fibers*, connectedness of the fibres over critical
values included. The statement is Atiyah's and Guillemin–Sternberg's
([Atiyah1982], Theorem 1; [McDuffSalamon2017], Theorem 5.5.1;
[CannasdaSilva2001], Theorem 1.5.1). The proof is Tau Ceti's: the
local-to-global argument of Bjorndahl and Karshon ([BjorndahlKarshon2010],
Theorem 10, Proposition 29 and Theorem 30), in
`Geometry/Symplectic/Hamiltonian/MomentMap/Convexity.lean`.

All names below are in the namespace `SymplecticGeometry` unless they are
written with another one. Paths of new files are under `SymplecticGeometry/`;
Tau Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`. Group
actions, moment maps and signs follow *Group actions, moment maps and periods*
of `DESIGN.md`: a torus is a Lie group `G` with
`[IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G]`, as in Tau Ceti's
`MomentMap/ConvexHull.lean`, and the page's moment map $\mu$ enters Tau Ceti's
predicates as `fun x ↦ -μ x`.

## What exists, and what the part adds

Tau Ceti has every statement of the milestone except that the fixed
components are symplectic submanifolds, and it states them for a connected
manifold, in its own sign.

- **Convexity.** In `Geometry/Symplectic/Hamiltonian/MomentMap/Convexity.lean`:
  `TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`, a convexity chart
  (`TauCeti.IsConvexChart` of `Analysis/Convex/LocalToGlobal.lean`) around
  every point, for a moment map of a compact commutative Lie group read in
  the continuous dual of its Lie algebra; and, for a compact connected
  manifold, `convex_range`, `isPreconnected_preimage_singleton` and
  `range_eq_convexHull_image_fixedPoints`, all in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`. They need the model of `G` to be
  boundaryless.
- **The fixed set.** `TauCeti.finite_connectedComponents_fixedPoints_of_compactSpace`
  (`Geometry/Manifold/Riemannian/Isometry/FixedPoints/Components.lean`): a
  compact group acting on a compact manifold has finitely many fixed
  components. `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_fixedPointsOfFinrank`
  (`Geometry/Symplectic/Manifold/Invariants/FixedLocus.lean`): for a group of
  symplectic isometries, the part `TauCeti.fixedPointsOfFinrank 𝓘(ℝ, E) K M d`
  of the fixed set where the fixed tangent subspace has dimension `d` is a
  symplectic submanifold, modelled on any `L : Submodule ℝ E` of dimension
  `d`. `TauCeti.subset_fixedPointsOfFinrank_of_isPreconnected`
  (`.../FixedPoints/Submanifold.lean`): a preconnected subset of the fixed set
  lies in one of these parts. The invariant metric comes from
  `TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`
  (`Geometry/Manifold/Riemannian/Invariant.lean`).
- **The moment map on the fixed set.**
  `TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_isPreconnected` and
  `finite_image_fixedPoints` (`Geometry/Symplectic/Hamiltonian/MomentMap/FixedPoints.lean`).

The part adds the fixed components as symplectic submanifolds, and the
milestone, which follows from them and the results above.

## Decisions

`DESIGN.md` leaves two questions to this file: the route to connectedness of
every fibre, and whether it needs an induction on the torus.

- **The route: local to global, with no induction.** The book's argument
  ([McDuffSalamon2017], pp. 233–240) proves that the levels of a Morse–Bott
  function with no index or coindex one are connected, and then inducts on the
  number of components of $\mu$. It gives connected fibres only over regular
  values. Bjorndahl–Karshon's route gives convexity of the image and
  connectedness of every fibre at once, from local convexity at every point,
  and Tau Ceti proves the theorem that way. So the part uses Tau Ceti's
  results and has no induction on the torus. The Morse–Bott lemma on
  connected levels (`Morse/Bott/Level.lean` in `DESIGN.md`) is then not
  needed. It is not a milestone, so the part drops it, and with it the
  Morse–Bott results of Tau Ceti that `DESIGN.md` listed for it.
- **Hypotheses on the action.** A symplectic action is the hypothesis
  `hG : ∀ g : G, SmoothForm.mpullback (fun x ↦ g • x) _ σ = σ`, and the form
  satisfies `σ.IsSymplectic`, as Tau Ceti's convexity results ask. The fixed
  components need the model `𝓘(ℝ, E')` of Tau Ceti's fixed-locus theorems,
  so the milestone is stated for `[ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]`
  with `E'` finite-dimensional. Effectiveness is not assumed.
- **A boundaryless group.** Tau Ceti's convexity results need
  `[I.Boundaryless]` for the model `I` of `G`, and so does the milestone. A
  torus is modelled on a vector space, so this loses nothing.
- **A preconnected manifold.** Tau Ceti's global results ask for
  `ConnectedSpace M`. The milestone asks only for `PreconnectedSpace M`, and
  treats the empty manifold apart.
- **Signs.** Convexity and connectedness are unchanged by $\mu\mapsto-\mu$.
  Everything except the milestone is stated in Tau Ceti's sign, in Tau Ceti's
  namespaces, so that it can move there. The milestone is stated in the page's
  sign with the hypothesis `σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) (fun x ↦ -μ x)`,
  and reads the results for $-\mu$, negating images.

## Files

### `Geometry/Symplectic/Manifold/FixedComponent.lean`

The fixed components of a compact group of symplectomorphisms as symplectic
submanifolds. For a compact Lie group `G` acting smoothly on a σ-compact
manifold modelled on a finite-dimensional `E'`, preserving a nondegenerate
`σ`, and `x ∈ MulAction.fixedPoints G M`:

- `TauCeti.isOpen_preimage_val_fixedPointsOfFinrank_connectedComponentIn`, for any
  group of isometries and every `d`: the component of the fixed set through `x`
  is open in the part `fixedPointsOfFinrank 𝓘(ℝ, E') G M d`, since the fixed
  set is locally connected (`locallyConnectedSpace_fixedPoints`); it is
  contained in the part with `d` the dimension of the fixed tangent subspace
  at `x` by `subset_fixedPointsOfFinrank_of_isPreconnected`;
- `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints_of_compactSpace`:
  for `L : Submodule ℝ E'` of that dimension, there is a manifold structure on
  `connectedComponentIn (MulAction.fixedPoints G M) x` modelled on `L` whose
  inclusion is a symplectic submanifold embedding with tangent images the
  fixed tangent subspaces. It is Tau Ceti's
  `exists_isSymplecticSubmanifoldEmbedding_connectedComponentIn_fixedPoints`
  for the averaged metric.

It cites [McDuffSalamon2017], Lemma 5.5.7.

### Local convexity

Tau Ceti's `TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`
(`Geometry/Symplectic/Hamiltonian/MomentMap/Convexity.lean`) gives a
convexity chart of a moment map of a compact commutative Lie group around
every point, read in the continuous dual of the Lie algebra. The library has
no file of its own for it.

### `Geometry/Symplectic/Hamiltonian/MomentMap/Convexity.lean`

The global results and the milestone. With `G` a torus acting smoothly on a
compact connected boundaryless manifold, `σ.IsSymplectic` and `hG`:

- the convexity of the image, the connectedness of the fibres and the image
  as the convex hull of the image of the fixed set are Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.convex_range`,
  `isPreconnected_preimage_singleton` and
  `range_eq_convexHull_image_fixedPoints`, for a connected `M`; the
  milestone takes `M` preconnected and treats the empty manifold apart;
- the milestone, in the page's sign, with the model `𝓘(ℝ, E')` and, as Tau
  Ceti's results need, a boundaryless model `[I.Boundaryless]` of `G`:

```lean
theorem atiyah_guillemin_sternberg
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) (fun x ↦ -μ x))
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Finite (ConnectedComponents (MulAction.fixedPoints G M)) ∧
    (∀ x ∈ MulAction.fixedPoints G M, ∃ (L : Submodule ℝ E')
        (_ : ChartedSpace L (connectedComponentIn (MulAction.fixedPoints G M) x)),
        IsManifold 𝓘(ℝ, L) ∞ (connectedComponentIn (MulAction.fixedPoints G M) x) ∧
        hσ.isNondegenerate.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
          (Subtype.val : connectedComponentIn (MulAction.fixedPoints G M) x → M)) ∧
    (∀ x ∈ MulAction.fixedPoints G M,
        ∀ y ∈ connectedComponentIn (MulAction.fixedPoints G M) x, μ y = μ x) ∧
    (μ '' MulAction.fixedPoints G M).Finite ∧
    range μ = convexHull ℝ (μ '' MulAction.fixedPoints G M) ∧
    ∀ η ∈ range μ, IsConnected (μ ⁻¹' {η})
```

  The finiteness of `μ '' MulAction.fixedPoints G M` makes the image a
  polytope. The theorem name follows the theorem's standard name, not the
  milestone's. Its docstring ends with the milestone line. The second and
  third conjuncts come from `FixedComponent.lean` and Tau Ceti's
  `apply_eq_of_isPreconnected` (with `isPreconnected_connectedComponentIn`);
  the others from the results above for $-\mu$, rewritten along negation
  (`convexHull_neg` and images under `Neg.neg`).

The file cites [Atiyah1982], [McDuffSalamon2017], Theorem 5.5.1,
[CannasdaSilva2001], Theorem 1.5.1, and [BjorndahlKarshon2010], Theorem 30.

## What the part uses

- From Mathlib: `convexHull`, `convexHull_neg`, `connectedComponentIn`,
  `ConnectedComponents`.
- From Tau Ceti: the declarations listed under *What exists*.
- From other parts of the library: nothing.

## Issues

In order; each waits only for those it names.

1. **`Geometry/Symplectic/Manifold/FixedComponent.lean`**: the fixed
   components as symplectic submanifolds. Waits for nothing.
2. **`Geometry/Symplectic/Hamiltonian/MomentMap/Convexity.lean`**: the
   milestone. Waits for issue 1.
