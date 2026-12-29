# Sphere bundles over surfaces

This is the detailed design of part 56 of `DESIGN.md`, *Sphere bundles over
surfaces*. It proves two milestones of `atlas/symplectic-fibrations.md`:
*Classification of oriented 2-sphere bundles over surfaces* and *Symplectic
classes on the nontrivial 2-sphere bundle over a surface*. Both follow
McDuff–Salamon [McDuffSalamon2017], §6.2: Lemma 6.2.3 and Exercise 6.2.4
for the first, Theorem 6.2.5 with Exercises 6.2.6, 6.2.8 and 6.2.9 for the
second. The input from differential topology is Smale's theorem
[Smale1959], from part 46. The handle induction follows Milnor's *Morse
theory* (1963), §3. The de Rham Leray–Hirsch theorem is read off the
singular one, Hatcher, *Algebraic Topology*, Theorem 4D.1, through the de
Rham theorem. Bott–Tu [BottTu1982], Theorem 5.11, prove the de Rham form
directly, by a Mayer–Vietoris induction over a good cover; that proof is
not followed here.

All names below are in the namespace `SymplecticGeometry` unless they are
written with another one. Paths of new files are under `SymplecticGeometry/`.
Tau Ceti paths are relative to `.lake/packages/TauCeti/TauCeti/`. Every
merged declaration named below was checked, when it was added here, against
the library and Tau Ceti of that time: at first Tau Ceti `0aaa80fd07b7`; names from parts 46, 48 and 50 are those of their
design files (`design/sphere-diffeomorphisms.md`,
`design/symplectic-fibrations.md`) or of `DESIGN.md`.

## Setting and notation

- **The base.** $B$ is `S : ClosedConnectedOrientedSurface` (the merged
  `Geometry/Manifold/VectorBundle/ChernNumber/Axioms.lean`), a closed
  connected surface over `𝓡 2` with an orientation `S.o`. Its genus is Tau
  Ceti's `TauCeti.surfaceGenus S`.
- **The fibre.** $S^2$ is `OnePoint ℂ` over `𝓘(ℝ, ℂ)`, as *Fibrations,
  connections and diffeomorphism groups* says, and $\mathrm{Diff}^+(S^2)$
  is part 46's `diffPlus`. The round sphere of part 46's `Smale.lean`
  is used through part 46's transport of Smale's theorem to `OnePoint ℂ`,
  and also through `roundSphereDiffeomorph` itself. For instance, it
  gives the charts of `Bundle.unitVectorsAtlas`
  (`Geometry/Manifold/FiberBundle/SphereBundle/UnitVectors.lean`) and
  reads their coordinate changes as rotations
  (`Bundle.coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas`,
  `Bundle.hasStructureGroup_unitVectorsAtlas`); Decision 5 reads the
  product's fibre through it; and `DeRham/RiemannSphere.lean` computes
  the cohomology of `OnePoint ℂ` through it.
- **Bundles.** An *oriented $S^2$-bundle* over `S` is a manifold `M` over a
  model `IM` of dimension four, a map `π : M → S` and a smooth atlas
  `A : TauCeti.MapFiber.Atlas (OnePoint ℂ) π` (`hA : A.IsContMDiff ∞ (𝓡 2)
  𝓘(ℝ, ℂ) IM`) with `A.HasStructureGroup diffPlus` (part 48,
  `StructureGroup.lean`). "Orientable" in the milestone means that such an
  atlas exists. No structure bundles these data: statements take them as
  arguments, as part 48 does.
- **Isomorphism over $B$.** Two bundles `π : M → S` and `π' : M' → S` are
  isomorphic when some `Φ : M ≃ₘ⟮IM, IM'⟯ M'` has `π' ∘ Φ = π`. When
  `M` and `M'` are charted total spaces of fibre bundles over `S`, this is
  `TauCeti.ManifoldTotalSpace.DiffeomorphicOver` (`FiberBundle/Basic.lean`),
  with `refl`, `symm` and `trans`; for other bundles it is written out
  where it is used.
- **The product** is `Prod.fst : S × OnePoint ℂ → S`, with the atlas
  `productAtlas S (OnePoint ℂ)` whose every chart is the identity trivialization
  (`Topology/FiberBundle/Basic.lean`), with `isContMDiff_productAtlas`
  (`FiberBundle/MapFiber.lean`) and `hasStructureGroup_productAtlas`
  (`FiberBundle/StructureGroup.lean`; every coordinate change is `1`).
- **Circle bundles.** A principal circle bundle over `S` is a smooth
  principal `Circle`-bundle `P` (`[PrincipalBundle Circle P]`,
  `[ContMDiffFiberBundle ∞ Circle P (𝓡 2) (𝓡 1)]`). Its Euler number
  $e(P)$ is the first Chern number of the line bundle `PowerBundle P 1`,
  `chernNumber (S.o.toHomologicalOrientation _) _ (𝕃 1) (PowerBundle P 1)`.
  For the unitary frame bundle `Fiber ℂ F V ℂ` of a Hermitian line bundle
  `V`, as in the `example` of
  `Geometry/Manifold/FiberBundle/Principal/Connection/Circle.lean`, this is
  the first Chern number of `V` (`PowerBundle.chernNumber_power`), as
  `chernNumber_eq_integral_curvature` uses it. Only the parity of $e(P)$
  enters the classification, so its sign convention does not matter there.
- **Circle action on the fibre.** `Circle` acts on `OnePoint ℂ` by
  $u\cdot z=uz$ on `ℂ` and fixes `∞`. This is the action that every file
  importing Tau Ceti's
  `TauCeti/Topology/Compactification/OnePoint/Action.lean` already has:
  `OnePoint.instMulAction` extends the action of `ℂ` on itself to
  `OnePoint ℂ`, and Mathlib's `Circle.instMulAction` restricts it to the
  circle. The library defines no circle action of its own, so `u • z`
  means the same in every file, whatever else that file imports. With the
  left action of `Circleᵐᵒᵖ` on frames, this action gives Tau Ceti's
  associated bundle `TauCeti.AssociatedBundle Circle P (OnePoint ℂ)`. Each
  rotation is the Möbius action of `diag(u, 1)` (`OnePoint.circleToGL u`),
  smooth by `OnePoint.instContMDiffConstSMulGLReal`; joint smoothness in
  `(u, z)` is a lemma of `Geometry/Diffeomorphism/Sphere/Rotation.lean`.

  *Why this action (#30096).* The library first used $u\cdot z=u^{-1}z$,
  as a definition `OnePoint.circleAction` that files made a local
  instance. In a file that also imports Tau Ceti's action this fails
  silently: `u • z` is elaborated through `SMul Circle (OnePoint ℂ)`,
  which then resolves to Tau Ceti's action and not to the local one, so
  `u • z` means $uz$ there and the library's lemmas no longer rewrite it.
  Two other fixes were weighed and rejected. A type synonym of
  `OnePoint ℂ` carrying the inverse action as a global instance would be
  the fibre of every associated bundle of the part, and the atlases with
  fibre `OnePoint ℂ`, `diffPlus`, the orientation
  `complexCurveOrientation ℂ (OnePoint ℂ)` and part 46's results would all
  have to be carried across an equivalence with `OnePoint ℂ`. An action of
  a group other than `Circle`, used explicitly, does not fit
  `TauCeti.AssociatedBundle Circle P F`, which takes the action of
  `Circle` on `F` as an instance. Tau Ceti's action costs only signs, set
  as follows.

  *Signs.* The vertical bundle of $P\times_{S^1}S^2$ along the section
  through `0` is `PowerBundle P 1`, and along the section through `∞` it
  is `PowerBundle P (-1)`; so `verticalChernNumber_poleSection` gives
  $e(P)$ at `0` and $-e(P)$ at `∞`, and `verticalEquivZero` starts from
  `PowerBundle P 1`. The fundamental vector field of the period-one
  generator is $2\pi$ times Tau Ceti's `rotationVectorField`, so the circle
  moment map of `Hamiltonian/MomentMap/RiemannSphere.lean` changes sign.
  `rotationLoop n θ` stays the action of `θ.toCircle ^ n`, and the
  coordinate changes of an associated bundle stay the transition functions
  of `P` acting on the fibre, so `exists_rotationClutching` and
  `rotationClutching_iso_associated` keep their statements. `ruledSurface S`
  is built from the clutching line bundle of exponent `-1` (Decision 1), so
  its pole sections keep their vertical Chern numbers, `-1` through `0`
  and `1` through `∞`, and `ruledCoefficients S` and both milestones keep
  their statements.

## Decisions

These settle the points of *The design file decides* of part 56, and the
notes of the reviews of #2280 and #2445.

1. **The model of $X_B$.** The nontrivial bundle is
   `ruledSurface S := TauCeti.AssociatedBundle Circle P₁ (OnePoint ℂ)`,
   charted by `TauCeti.ManifoldTotalSpace`, for `P₁` the unitary frame
   bundle of the merged `Bundle.clutchingLineBundle` (one disc, `k = -1`) of
   `ChernNumber/Gluing.lean` with its metric `clutchingMetric`, for a
   coordinate disc `φ` of `S` fixed once (`CoordinateDisc.ofChart`). Its
   first Chern number is `-1` (`Gluing.lean`), so that, for the circle
   action of *Setting and notation*, the section through `0` has vertical
   Chern number `-1`. This is the model of
   Exercise 6.2.4, with the merged circle bundles and Euler numbers. It is
   smooth by `TauCeti.AssociatedBundle.contMDiffFiberBundle`, and an
   oriented $S^2$-bundle by part 48's bridge
   `TauCeti.ManifoldTotalSpace.mapFiberAtlas` and
   `TauCeti.AssociatedBundle.hasStructureGroup_mapFiberAtlas`, since the
   circle acts by Möbius maps, which lie in `diffPlus`
   (`mobiusSubgroup_le_diffPlus` of part 46).
   The second model, used only for part 3 of the second milestone, is the
   flat bundle of Exercises 6.2.8 and 6.2.9 (Decision 9). The blow-up of
   $\mathbb CP^2$ is not used. The two models are compared by the
   classification itself: the flat bundle is shown to be nontrivial, so it
   is isomorphic to `ruledSurface S`.
2. **No vector-bundle model.** Tau Ceti's `TauCeti.sphereBundle` and
   `TauCeti.AssociatedBundle.sphereBundleHomeomorph` give $P\times_{S^1}S^2$
   as the unit sphere bundle of $\underline{\mathbb R}\oplus V$, but only
   as a homeomorphism, and every step below reads $P\times_{S^1}S^2$
   through unit sections of $P$ instead. So they are not used.
3. **Classification by clutching, with Smale's theorem only for loops and
   paths.** The route is the clutching proof of `DESIGN.md`, in three
   steps.
   - *Triviality away from the maxima.* Take a Morse function `f` on `S`
     (`TauCeti.exists_isMorse`). Its local maxima need not lie above its
     other critical values, and Tau Ceti's `Morse/` does not rearrange
     critical values, so the discs are cut out first: take small open
     discs `D i` around the local maxima $p_i$, with disjoint closures,
     each the disc $\{f>f(p_i)-r_i^2\}$ of a Morse chart at $p_i$, so that
     its boundary circle is a regular level circle, and each inside the
     base set of a chart of the atlas; put `S' = S \ ⋃ i, D i`. Then every
     oriented $S^2$-bundle is trivial over `S'`. The proof is Milnor's
     handle induction on the
     sets `{f ≤ c} ∩ S'`: across a band `f⁻¹[c, c']` without critical
     values, the flow of a gradient-like field (as in
     `TauCeti.exists_sublevelHomotopyEquiv`), lifted to `M`
     by the horizontal lift of an Ehresmann connection (Tau Ceti's
     `IsSubmersion.exists_isEhresmannConnection`,
     `Submersion/EhresmannConnection/Basic.lean`), carries the bundle over
     `{f ≤ c'} ∩ S'` to the bundle over `{f ≤ c} ∩ S'`; with the discs
     removed, the level of a maximum adds only a collar on the boundary
     circle of `D i`, which this band step covers, and no handle; an
     index-0 critical point adds a small disc, over which a chart of the
     atlas trivializes; an index-1
     point adds a band $[-1,1]\times[-1,1]$ along $\{\pm1\}\times[-1,1]$,
     and the trivialization extends across it exactly when a smooth map
     from $\{\pm1\}\times[-1,1]$ to `diffPlus` extends smoothly over the
     band. It does, since `diffPlus` is path connected (part 46,
     `pathConnectedSpace_roundDiffPlus` carried to `OnePoint ℂ`) and by the
     smoothing of Decision 4. No classification of surfaces is used, and
     the surface is never cut along curves: this answers the first point
     of the comment on #2393.
   - *Clutching loops.* On the boundary circle of each `D i`, the
     trivialization over `S'` and a chart over `D i` differ by a
     smooth loop in `diffPlus`. By Smale's theorem (π₁ of `diffPlus` is
     `Multiplicative (ZMod 2)`, and the inclusion of the rotations is a
     homotopy equivalence) the loop is homotopic to a rotation loop
     $\theta\mapsto(z\mapsto e^{i\varepsilon_i\theta}z)$ with
     $\varepsilon_i\in\{0,1\}$, after a constant factor that the chart over
     `D i` absorbs; Decision 4 makes the homotopy smooth, and a smooth
     homotopy of clutching loops on a collar gives an isomorphism of the
     glued bundles.
   - *Rotation clutching is a circle bundle.* The bundle glued by the
     rotation loops is $P\times_{S^1}S^2$ for the circle bundle glued by
     $e^{i\varepsilon_i\theta}$ at the same discs; its Euler number is
     $\sum_i\varepsilon_i$ by the merged disc clutching formula
     `Bundle.chernNumber_eq_sum_degree_clutching`, which allows finitely
     many discs. By `symplecticChernNumber_nonempty_iso_iff` the circle
     bundle is that of `clutchingLineBundle` of one disc and $n=\sum_i\varepsilon_i$.
   So neither one maximum nor maxima above the other critical values
   is needed of the Morse function.
4. **Continuous homotopies made smooth.** A new file
   `Geometry/Diffeomorphism/Smoothing.lean` proves that a continuous map
   from a Hausdorff σ-compact finite-dimensional manifold with corners
   `K` to `TauCeti.Diff IF F ∞` (weak Whitney topology), for compact
   Hausdorff boundaryless `F`, whose uncurried map `K × F → F` is smooth
   near a closed set `C`, is homotopic relative to `C` to one whose
   uncurried map is smooth. The
   proof embeds `F` in a Euclidean space (Tau Ceti's
   `SmoothEmbedding/Euclidean.lean`), smooths in the parameter by
   convolution in charts of `K` glued by a partition of unity, projects
   back by a tubular retraction, and uses that a map $C^1$-close to a
   diffeomorphism of a compact manifold is one. Tau Ceti's
   `TauCeti.SmoothEmbedding.exists_contMDiff_homotopyRel` is the model: it
   does the same for maps into a finite-dimensional manifold, with $C^0$
   control only, which does not keep the slices diffeomorphisms. Only
   `K = [0,1] × [0,1]` and `K = [0,1] × AddCircle 1` are needed, as the
   atlas's formalization note says, but the statement is general.
5. **The invariant that tells the two bundles apart** is the parity of the
   first Chern number of the vertical tangent bundle along a section. For
   a section `s` of an oriented $S^2$-bundle, $s^*\ker d\pi$ is an oriented
   plane bundle over `S`; with a fibre metric it is a
   `SymplecticSurfaceBundle S` of rank one, whose `symplecticChernNumber`
   mod 2 does not change under isomorphism over `S` (the derivative of
   $\Phi$ maps one vertical bundle to the other, preserving or reversing
   the orientation, and reversal negates the number). On the product a
   section is `(id, g)` and the number is
   $\deg g\cdot\chi(S^2)=2\deg g$, by `symplecticChernNumber_pullback` and
   `symplecticChernNumber_tangent`, with the fibre read as the round
   sphere over `𝓡 2` through part 46's `roundSphereDiffeomorph`, since
   `ClosedConnectedOrientedSurface` is modelled on `𝓡 2`; on $P\times_{S^1}S^2$ the section
   through the fixed point `0` has vertical bundle $V$ or its conjugate, of
   number $\pm e(P)$. This is the atlas's remark that the two bundles are
   told apart by the parity of the intersection form, read along one
   section, with no intersection form needed.
6. **$H^2(X_B;\mathbb R)$ and the coefficients $\mu_\pm$.** The sections
   $B_{\pm1}$ are the sections of `ruledSurface S` through the fixed points
   `0` and `∞` of the circle action, `poleSection S 0 circle_smul_zero` and
   `poleSection S ∞ circle_smul_infty`, chosen so that their self-intersections are $\pm1$
   (which of the two is $B_{+1}$ is fixed by the sign of $e(P_1)$ and is
   checked in issue 9). The coefficients of a class are read as the
   integrals over them, as `DESIGN.md` proposes:
   $\mu_\pm(\alpha)=\int_S s_\pm^*\alpha$ (`TauCeti.integralTopForm S.o`), a
   linear map `ruledCoefficients S : TauCeti.deRhamCohomology _ (ruledSurface S) 2 →ₗ[ℝ] ℝ × ℝ`,
   well defined by Stokes. This avoids Poincaré duality in the statement.
   "The class $a$ is represented by $\omega$" is `[ω] = a` in Tau Ceti's
   `deRhamCohomology`, and the milestone is stated for every class $a$, so
   it needs `ruledCoefficients S` to be injective, with
   $\langle a^2,[X_B]\rangle=\mu_+^2-\mu_-^2$ and
   $\langle a,[F]\rangle=\mu_+-\mu_-$.
7. **Leray–Hirsch in de Rham form, through the singular theorem.** For an
   oriented $S^2$-bundle over `S` and a closed 2-form $\Theta$ with
   $\int_F\Theta=1$ on every fibre, every closed 2-form $\alpha$ is
   cohomologous to $c\,\Theta+\pi^*\beta$, with $c=\int_F\alpha$, and
   $\pi^*\beta$ is exact exactly when $\int_S\beta=0$. Both are read off
   the singular Leray–Hirsch theorem with real coefficients, Tau Ceti's
   `TopCat.lerayHirsch_bijective_of_trivializations` for the finitely many
   trivializations of the atlas that cover the compact `S`, in degree two,
   with the classes $1$ in degree zero and `TauCeti.deRhamHom` of
   $[\Theta]$ in degree two, and are carried to de Rham classes by the
   de Rham theorem on the total space and on `S`
   (`TauCeti.bijective_deRhamHom`), and by its naturality
   (`TauCeti.deRhamHom_map`). The hypotheses on the fibre come from the
   fibre being $\mathbb CP^1$ (`OnePoint.diffeomorphProjectivization`):
   its real homology is finite by Tau Ceti's
   `TauCeti.finite_singularHomology_of_finiteCWType` and
   `TauCeti.finiteCWType_projectivization_complex`, and its real
   cohomology is that of the de Rham theorem on it, with
   `TauCeti.finrank_deRhamCohomology_sphere_self` (through
   `OnePoint.diffeomorphSphere`), so that the restriction of
   $[\Theta]$, whose integral is $1$, spans degree two. The pull-back
   $\pi^*$ is injective by
   `TopCat.injective_singularCohomologyMap_of_injective_lerayHirsch`, and
   on `S` a top form with integral zero is exact by Tau Ceti's
   `mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero`. This is
   shorter than a Mayer–Vietoris induction over a finite good cover of
   `S`, which would repeat the induction behind
   `TauCeti.bijective_deRhamHom`.
8. **The form of Exercise 6.2.6 is Weinstein's form.** On
   $P\times_{S^1}S^2$ with a circle connection $A$ whose curvature is a
   constant multiple of an area form $\omega_S$ of `S` (the existence half
   of `chernNumber_eq_integral_curvature_and_exists`), part 50's
   `Fibration/Associated.lean` gives the closed form $\tau_A$ that
   restricts to $\lambda\,\omega_{FS}$ on each fibre, for the moment map
   $\lambda\mu$ of the rotation action, $\mu$ the height of Tau Ceti's
   `Geometry/Symplectic/Hamiltonian/MomentMap/FubiniStudy.lean`, in the
   page's sign. Then
   $\omega=\tau_A+K\pi^*\omega_S$ is nondegenerate exactly when
   $K+\lambda\mu f>0$ on the image of $\mu$, $f$ being the constant ratio
   of the curvature to $\omega_S$; this is checked by hand at each point,
   not through Thurston's theorem, so part 49 is not needed. The extreme
   values of $\mu$ are taken at the poles, so $\omega$ is symplectic
   exactly when both $\mu_\pm(\omega)>0$, and every pair
   $\mu_+>\mu_->0$ is reached by choosing $\lambda$ and $K$. This answers
   the note of the review of #2280: the form reuses part 50, which becomes
   a dependency of `RuledSurface.lean` (see *Departures*).
9. **The flat model of Exercise 6.2.9 is pulled back from the torus.**
   McDuff–Salamon work the exercise out on the torus. Here the torus case
   is built and computed in coordinates, and the flat model over `S` is its
   pull-back along a map `f : S → T²` of degree ±1, which carries the
   computation over. No universal cover is used, and no class mod 2.
   - *The torus.* `ClosedConnectedOrientedSurface.torus` is `Circle × Circle`
     with Tau Ceti's `TauCeti.torusChartedSpace`, smooth by
     `TauCeti.isManifold_prodEuclideanChartedSpace`, oriented by
     `TauCeti.Manifold.Orientation.ofTopForm` of the wedge of the pull-backs
     of `TauCeti.circleAngularForm` along the two projections. Write
     $z_1=e^{2\pi ix}$, $z_2=e^{2\pi iy}$.
   - *A map of degree ±1.* For `0 < TauCeti.surfaceGenus S` there are smooth
     $u,v\colon S\to$ `Circle` such that $f=(u,v)$ has degree ±1. Since
     the rational $H_1(S)$ is not zero and $H_1(S;\mathbb Z)$ is finitely
     generated, some homomorphism $\beta\colon H_1(S;\mathbb Z)\to\mathbb Z$
     is onto (the issue compares rational and integral $H_1$ by universal
     coefficients, from Tau Ceti if it has the comparison); take $x$ with $\beta(x)=1$, and read $\beta$ as a class of
     $H^1(S;\mathbb Z)$ by `TopCat.singularKroneckerEquivOne`. Integral
     Poincaré duality,
     `TauCeti.HomologicalOrientation.exists_forall_singularCupPairing_eq_singularKronecker`,
     gives $\alpha$ with $\langle\alpha\smile\beta,[S]_{\mathbb Z}\rangle=1$.
     `TauCeti.circlePeriodHom_surjective` gives $u$ and $v$ whose periods
     are $\alpha$ and $\beta$, and
     `ContMDiffMap.singularKronecker_singularCohomologyMap_angularClass`
     (`DeRham/Circle.lean`) identifies these
     classes with $u^*\theta$ and $v^*\theta$, for $\theta$ the integral
     angular class of `Circle` (Tau Ceti's `AddCircle.angularClass`, read on
     `Circle`, with
     `AddCircle.homologyPeriodHom_timeForm_eq_singularKronecker_angularClass_mul`).
     Then
     `TauCeti.HomologicalOrientation.singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`,
     over `ℤ` and for the classes $\mathrm{pr}_1^*\theta$ and
     $\mathrm{pr}_2^*\theta$ of the torus, gives
     $\deg f\cdot\langle\mathrm{pr}_1^*\theta\smile\mathrm{pr}_2^*\theta,[T^2]_{\mathbb Z}\rangle=1$,
     so $\deg f=\pm1$, with no computation on the torus.
     `TauCeti.Manifold.Orientation.degree_toHomologicalOrientation_eq_degree`
     turns this into the smooth degree of `symplecticChernNumber_pullback`.
   - *The flat bundle over the torus.* It is built from Tau Ceti's
     bundles associated with a covering, not from line bundles. Let
     $p\colon T^2\to T^2$ be $(w_1,w_2)\mapsto(w_1^2,w_2^2)$, the square
     map of the group `Circle × Circle`. Its kernel
     $K=\{\pm1\}\times\{\pm1\}$ is finite, so $p$ is a quotient covering
     map for $K$, by
     `Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`
     as in the proof of Mathlib's `Circle.isQuotientCoveringMap_npow`, and
     it is a local diffeomorphism. Let
     $\rho\colon K\to\mathrm{GL}(\mathbb R^3)$ be
     $\rho(\varepsilon_1,\varepsilon_2)=\mathrm{diag}(\varepsilon_1,\varepsilon_2,\varepsilon_1\varepsilon_2)$:
     the Klein four-group of commuting half-turns of Exercise 6.2.8, in
     $\mathrm{SO}(3)$. Put $E$ = `hp.associatedCore ρ`
     (`Topology/Covering/AssociatedBundle.lean`), with fibre
     `EuclideanSpace ℝ (Fin 3)`; it is smooth by
     `IsQuotientCoveringMap.isContMDiff_associatedCore`. Its transitions
     are the values of $\rho$, which are orthogonal and locally constant,
     so the Euclidean inner product of the fibre is a smooth fibre metric:
     neither Mathlib nor Tau Ceti has this, and the issue proves Mathlib's
     `IsContMDiffRiemannianBundle` for `associatedCore` of any
     representation by isometries, reading the metric in a chart, where it
     is constant. This is
     the metric that `TauCeti.sphereBundleChartedSpace` needs; a Whitney
     sum of line bundles would not serve, since Mathlib's fibres of `×ᵇ`
     carry the sup norm. The unit sphere bundle of $E$ is
     `SymplecticGeometry.Bundle.UnitVectors`, homeomorphic to
     `TauCeti.sphereBundle` of radius one, with the smooth structure of
     `TauCeti.sphereBundleChartedSpace` and `TauCeti.isManifold_sphereBundle`.
     Its atlas with fibre `OnePoint ℂ` is `Bundle.unitVectorsAtlas`, which
     reads the fibres by `roundSphereDiffeomorph` of part 46; there the
     half-turns are
     $z\mapsto\pm z$ and $z\mapsto\pm1/z$, so it is an oriented
     $S^2$-bundle. The flat model over `S` is the unit sphere bundle of
     $f^*E$.
   - *Two sections.* By `IsQuotientCoveringMap.associatedSectionEquiv` a
     section of $E$ is a $\rho$-equivariant function on the cover, and by
     `IsQuotientCoveringMap.contMDiff_section_associatedCore_iff` it is
     smooth when that function is. Take
     $s(w)=(\operatorname{Im}w_1,\operatorname{Im}w_2,\operatorname{Re}w_1w_2)$
     and $t(w)=(\operatorname{Re}w_1,\operatorname{Re}w_2,0)$, which are
     equivariant. With $w_1=e^{i\pi x}$, $w_2=e^{i\pi y}$, so that
     $z_1=w_1^2$ and $z_2=w_2^2$, they are
     $s=(\sin\pi x,\sin\pi y,\cos\pi(x+y))$ and
     $t=(\cos\pi x,\cos\pi y,0)$. Then $s$ vanishes nowhere: where its
     first two coordinates vanish, $x$ and $y$ are integers and the third
     is $\pm1$. The metric is the Euclidean one, fixed once, so the
     normalization $\hat s=s/|s|$ carries no choice.
   - *Nontriviality.* The vertical bundle along $\hat s$ is
     $\hat s^\perp\subset E$, with the complex structure
     $w\mapsto\hat s\times w$; the cross product is defined because the
     transitions lie in $\mathrm{SO}(3)$, and it is computed upstairs on
     the equivariant functions. The projection of $t$ to
     $\hat s^\perp$ vanishes where $s\times t=0$, and
     $s\times t=(-\cos\pi(x+y)\cos\pi y,\ \cos\pi(x+y)\cos\pi x,\ \sin\pi(x-y))$.
     So its zeros are $(z_1,z_2)=(i,i),(-1,-1),(-i,-i)$, and at each of
     them the derivative of $s\times t$ has rank two (at $(\pm i,\pm i)$ it
     is spanned by $dx+dy$ and $dx-dy$, at $(-1,-1)$ its first two
     coordinates are $-\pi\,dy$ and $\pi\,dx$). By
     `chernNumber_eq_sum_sign_of_transverse` the first Chern number of
     $\hat s^\perp$ is a sum of three signs, so it is odd; no sign has to
     be computed. Along $f^*\hat s$ the vertical bundle of the flat model
     over `S` is $f^*(\hat s^\perp)$, whose number is $\deg f$ times that
     one (`symplecticChernNumber_pullback`), hence odd. So the flat
     model is not the product (`verticalChernNumber_modEq_of_diffeomorph`,
     `even_verticalChernNumber_prod`), and by the classification it is
     isomorphic to `ruledSurface S`.
   - *The form.* The transitions are rotations, so the Fubini–Study form
     `OnePoint.fubiniStudyForm` of the fibres (up to sign, the round area
     form over $4\pi$) descends to a closed form $\Theta_\rho$ on the sphere
     bundle of $E$, and its pull-back to the flat model over `S` restricts
     to the fibre forms. Then $\kappa\,\pi^*\omega_S+\tau\,\Theta_\rho$ is
     symplectic and compatible for all $\kappa,\tau>0$, since the flat
     horizontal spaces are $\Theta_\rho$-null. Its coefficients are
     $\mu_\pm=\kappa'\pm\tau'$ for positive multiples $\kappa',\tau'$ of
     $\kappa,\tau$, by Decision 7 (with
     $\Theta_\rho\wedge\Theta_\rho=0$ and $\int_F\pi^*\omega_S=0$), which
     covers $\mu_+>|\mu_-|$.
10. **The corollary `IsOrientedCompatible.exists_hasStructureGroup_restrictsTo`
    of part 48 is not used**, which settles the note of the review of
    #2445. Part 1 of the second milestone needs only the fields of
    `IsOrientedCompatible` (the fibres are symplectic and positive, and
    $\omega^2$ is positive); parts 2 and 3 build their forms directly. So
    the part needs from part 48 only `MapFiber.lean`, `StructureGroup.lean`
    and `Basic.lean`, none of which waits for *Parallel transport*.

## Departures from `DESIGN.md`

`DESIGN.md` is corrected in two places. In part 56, *Builds on* and the
build-order row gain part 50, *Principal connections*, only for
`Fibration/Associated.lean`, which `RuledSurface.lean` uses (Decision 8),
and they name the files of part 46 before `Smale.lean` that `diffPlus`,
`mobiusSubgroup` and `mobiusSubgroup_le_diffPlus` come from. Part 50 is at
level 0, so part 56 stays at level 2. Of part 48 the part uses
`MapFiber.lean`, `StructureGroup.lean` and `Basic.lean`, which `DESIGN.md`
already allows. The new blocker of the building issue is proposed in an
issue. And part 56's *The design file decides* no longer lists how the
singular Leray–Hirsch theorem is brought to de Rham classes, which
Decision 7 settles.

## Files

### `Geometry/Diffeomorphism/Smoothing.lean`

- `ContinuousMap.exists_contMDiff_uncurry_homotopyRel_diff`: Decision 4.
  For `[CompactSpace F] [T2Space F]`, `K` a Hausdorff σ-compact manifold
  with corners,
  `γ : C(K, TauCeti.Diff IF F ∞)` and `C` closed with `γ` smooth on a
  neighbourhood of `C` (its uncurried map), there is `γ'` with smooth
  uncurried map and `γ.HomotopyRel γ' C`.
- The openness of diffeomorphisms among $C^1$ maps of a compact
  manifold, `Diffeomorph.isOpen_range_toContMDiffMap`, is Tau Ceti's, in
  `TauCeti/Geometry/Diffeomorphism/Open.lean`, which `Smoothing.lean` imports.
- Corollaries for `diffPlus`-valued maps: a subgroup that is open and
  closed in `TauCeti.Diff` is preserved by small homotopies, and
  `diffPlus` is (orientation is locally constant).

About 350 lines.

### `Geometry/Diffeomorphism/Sphere/Rotation.lean`

- The rotations are Tau Ceti's action of `Circle` on `OnePoint ℂ`
  (*Setting and notation*), which the file imports publicly from
  `TauCeti/Topology/Compactification/OnePoint/Action.lean`.
  `OnePoint.circleToGL u` is `diag(u, 1)`, and
  `OnePoint.circle_smul_def : u • z = circleToGL u • z` is a theorem,
  proved on finite points and on `∞`. The action is jointly smooth
  (`OnePoint.instContMDiffSMulCircle`), acts by elements of
  `mobiusSubgroup`, and fixes `0` and `∞`;
  `rotationLoop n : AddCircle 1 → diffPlus`. There is no
  `OnePoint.circleAction` and no local instance: every file, whether or
  not it imports Tau Ceti's action directly, writes the rotation by `u`
  as `u • z`.
- Gluing, in `SphereBundle/Gluing.lean`: for smooth trivializations over
  an open `U` and over disjoint open discs, whose coordinate changes on the
  collars are maps into a subgroup `K` of `TauCeti.Diff` (here `diffPlus`),
  smoothly homotopic clutching maps give isomorphic bundles over `S`
  (`exists_diffeomorph_of_homotopic_clutching`). The homotopy is cut off
  along the collar coordinate, as in the merged `ChernNumber/Gluing.lean`.

About 350 lines.

### `Geometry/Manifold/FiberBundle/SphereBundle/Clutching.lean`

- `exists_trivialization_compl_discs`: Decision 3, first step; for an
  oriented $S^2$-bundle over a closed surface and `f`, `D i` as there, a
  smooth trivialization over a neighbourhood of `S'` whose coordinate
  changes with the atlas lie in `diffPlus`. Split in two issues: the band
  step (flow lift) and the handle steps.
- `exists_rotationClutching`: Decision 3, second step: the bundle is
  isomorphic over `S` to the bundle glued from the product over `S'`
  and over the discs `D i` by `rotationLoop (ε i)`.
- `rotationClutching_iso_associated`: Decision 3, third step: that bundle
  is `TauCeti.AssociatedBundle Circle P (OnePoint ℂ)` for the circle bundle
  `P` of the line bundle clutched by $e^{i\varepsilon_i\theta}$, the
  `clutchingLineBundle` of `ChernNumber/Gluing.lean` for the discs `D i`,
  with first Chern number $\sum_i\varepsilon_i$.

About 900 lines over three issues.

### `Geometry/Manifold/FiberBundle/SphereBundle/Classification.lean`

- `ruledSurface S` and its atlas (Decision 1), `poleSection S z hz` for
  `z = 0` and `z = ∞`.
- `associatedSphereBundle_iso_of_chernNumber_modEq`: if two Hermitian line
  bundles over `S` have Chern numbers of equal parity, their
  $P\times_{S^1}S^2$ are isomorphic over `S`. Both are read with two unit
  sections, over a disc and over its complement, as `clutchingLineBundle`
  is glued; $\theta\mapsto e^{in\theta}$ and $e^{i(n+2)\theta}$ differ by
  the loop $e^{2i\theta}$ of rotations, which is null-homotopic by an
  explicit smooth homotopy in `SU(2)` (the loop
  $\mathrm{diag}(e^{i\theta},e^{-i\theta})$ misses a point of
  $S^3$), acting by Möbius maps. No smoothing is needed here.
- `verticalChernNumber`: Decision 5, the number of the vertical bundle
  along a section, with `verticalChernNumber_modEq_of_diffeomorph`,
  `even_verticalChernNumber_prod` and
  `verticalChernNumber_poleSection` ($=\pm e(P)$).
- The milestone, in two theorems.
  `exists_diffeomorph_prod_xor_ruledSurface`: every oriented
  $S^2$-bundle over `S` is isomorphic over `S` to exactly one of
  `Prod.fst` and `ruledSurface S`; its docstring ends with "Milestone:
  *Classification of oriented 2-sphere bundles over surfaces*."
  `exists_diffeomorph_prod_iff_even_chernNumber`: for every Hermitian
  line bundle `V` over `S`,
  `TauCeti.AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ)` is
  isomorphic over `S` to the product exactly when its Chern number is
  even. `exists_diffeomorph_prod_iff_even_chernNumber_powerBundle`
  (`SphereBundle/PrincipalCircle.lean`) gives the same for every smooth
  principal `Circle`-bundle `P`, with $e(P)$ as in *Circle bundles*.

About 500 lines.

### `Geometry/Manifold/DeRham/SphereBundle.lean`

- `exists_sub_mem_exactForms_smul_add_mpullback`: Decision 7, for an
  oriented $S^2$-bundle over `S` and a closed $\Theta$ with fibre
  integral `1`.
- `mpullback_mem_exactForms_iff_integralTopForm_eq_zero`.
- `finrank_deRhamCohomology_two_sphereBundle : … = 2`.
- `integralTopForm_wedge_mpullback`: $\int\Theta\wedge\pi^*\beta=(\int_F\Theta)(\int_S\beta)$.
  The form $\beta$ is cohomologous to one supported in a disc over which
  the bundle is trivial. There $\Theta$ is cohomologous to the pull-back
  of its restriction to a fibre, and the integral of
  $\mathrm{pr}_1^*\beta\wedge\mathrm{pr}_2^*\gamma$ over a product splits.
  The issue proves that splitting for Tau Ceti's `integralTopForm` if it
  is missing.

The bridge is one issue.

### `Geometry/Manifold/Degree/Torus.lean`

- `ClosedConnectedOrientedSurface.torus`: `Circle × Circle` as a closed
  connected oriented surface (Decision 9).
- `ClosedConnectedOrientedSurface.exists_contMDiff_torus_natAbs_degree_eq_one`:
  for `0 < TauCeti.surfaceGenus S`, a smooth `f : S → torus` with
  `(degree S.o torus.o f).natAbs = 1`, from integral Poincaré duality
  (Decision 9), with the lemma of `DeRham/Circle.lean` that reads the class
  pulled back from the
  angular class of `Circle` as the period homomorphism of the map.

### `Geometry/Manifold/VectorBundle/Riemannian/AssociatedBundle.lean`

- For `hp : IsQuotientCoveringMap p G` and a representation `ρ` of `G` by
  isometries of a real inner product space `F`, the fibres of
  `hp.associatedCore ρ` with the inner product of `F`, and
  `IsContMDiffRiemannianBundle` for them (Decision 9). The statements are
  about Tau Ceti's notions, in the namespace `IsQuotientCoveringMap`; this
  file has nothing of sphere bundles.

### `Geometry/Manifold/FiberBundle/SphereBundle/Flat/Basic.lean`

- `flatSphereBundle`: the unit sphere bundle of `hp.associatedCore ρ`
  over the torus, for the square map `p` and the representation `ρ` of
  Decision 9, its atlas with fibre `OnePoint ℂ` and its structure group in
  `diffPlus`; its pull-back along a smooth map to the torus is in
  `SphereBundle/Flat/Pullback.lean`.
- `odd_verticalChernNumber_flatSphereBundle` (in `SphereBundle/Flat/Transverse.lean`): the
  number of the vertical bundle of the pull-back along a map of degree ±1 is odd; over the
  torus, along $\hat s$, this is `flatSphereBundle.odd_verticalChernNumber_unitSection`, by
  the three transverse zeros of Decision 9.
- `exists_diffeomorph_flatSphereBundle_ruledSurface` (in `SphereBundle/Flat/Transverse.lean`):
  for `f` as in `Degree/Torus.lean`, the pull-back is isomorphic over `S` to
  `ruledSurface S`.

### `Geometry/Symplectic/RuledSurface.lean`

- `ruledCoefficients S` (Decision 6), `ruledCoefficients_injective`,
  `integralTopForm_wedge_self_eq_sq_sub_sq` ($\mu_+^2-\mu_-^2$) and
  `fiberInclusionIntegral_ruledSurfaceAtlas_eq_sub` ($\mu_+-\mu_-$). By
  Decision 7 it is enough to check them on $\pi^*\omega_S$ and on
  $\Theta=\tau_A$ (normalized).
  The pull-back of $\tau_A$ along a pole section is $\lambda\mu(p)F_A$,
  where $p$ is the pole. Away from the poles
  $\omega_{FS}=d\mu\wedge d\theta$, so $\tau_A$ is exact there, and
  $\int_F\tau_A$ comes from Stokes's theorem on the complement of small
  neighbourhoods of the two pole sections. $\int\tau_A\wedge\tau_A$
  comes instead from $\tau_A\wedge\tau_A=2\tilde\mu\,\tau_A\wedge\pi^*F_A$
  and integration along the fibres. The term
  $\int\Theta\wedge\pi^*\beta=(\int_F\Theta)(\int_S\beta)$
  is a lemma of issue 8.
- Part 1, `ruledCoefficients_abs_lt_of_isOrientedCompatible`: if
  `ω` with `A.IsOrientedCompatible hA S.o oF ω` (part 48) for the atlas of
  `ruledSurface S` has class `a`, then $|\mu_-|<\mu_+$.
- Part 2, `exists_isOrientedCompatible_of_lt_of_pos` (Decision 8).
- Part 3, `exists_isOrientedCompatible_of_abs_lt` for
  `0 < surfaceGenus S` (Decision 9), on the pull-back of `flatSphereBundle`,
  transported to `ruledSurface S` along the isomorphism of `Flat/Transverse.lean`.
  Its fibre maps all preserve or all reverse the fibre orientation, and the
  sign of $\tau$ in $\kappa\,\pi^*\omega_S+\tau\,\Theta_\rho$ is chosen to
  match. The push-forward $\Theta'$ of $\Theta_\rho$ has $\Theta'\wedge\Theta'=0$,
  so its coefficients satisfy $a_+^2=a_-^2$, and part 1 for one compatible
  form gives $a_-=-a_+\neq0$; this fixes $\kappa$ and $\tau$. So nothing on
  the flat model has to be integrated over.
- The milestone, `ruledCoefficients_abs_lt_and_exists_isOrientedCompatible`:
  the three parts together. Its docstring ends with "Milestone: *Symplectic classes on the
  nontrivial 2-sphere bundle over a surface*."

The orientation `oF` of `OnePoint ℂ` is `complexCurveOrientation ℂ (OnePoint ℂ)`, that is
`TauCeti.complexManifoldOrientation` indexed by `Fin 2`.
The flat model itself is in `SphereBundle/Flat/Basic.lean`; this file has its
form. Over issues 9, 10 and 13.

## What the part uses

- Part 46: `diffPlus`, `mobiusSubgroup_le_diffPlus`,
  `roundSphereDiffeomorph`, `exists_homotopyRel_specialOrthogonal_roundDiffPlus`,
  `pathConnectedSpace_roundDiffPlus` and
  `roundDiffPlusFundamentalGroupMulEquiv`, carried to `OnePoint ℂ` along
  `map_diffPlus_diffCongr`.
- Part 48: `HasStructureGroup`, `CoordChangeMem`, the bridge `mapFiberAtlas` with
  `hasStructureGroup_mapFiberAtlas`, `RestrictsTo` and
  `IsOrientedCompatible`.
- Part 50: Weinstein's form on $P\times_{S^1}S^2$
  (`Fibration/Associated.lean`), for `Circle`.
- The merged *First Chern number*: `ClosedConnectedOrientedSurface`,
  `SymplecticSurfaceBundle` with `symplecticChernNumber_nonempty_iso_iff`,
  `symplecticChernNumber_pullback` and `symplecticChernNumber_tangent`,
  `clutchingLineBundle`, `chernNumber_eq_sum_degree_clutching`,
  `unitFrame`, and `chernNumber_eq_integral_curvature_and_exists`.
- Tau Ceti's de Rham theorem
  (`SmoothSingular/DeRham/Equiv.lean`), Tau Ceti's singular Leray–Hirsch
  theorem for finite covers
  (`AlgebraicTopology/Cohomology/LerayHirsch/FiniteCover.lean`) and the
  library's (`AlgebraicTopology/Cohomology/LerayHirsch/Bundle.lean`); for
  the fibre, Tau Ceti's homology of finite CW types
  (`AlgebraicTopology/Cellular/EulerCharacteristic/FiniteCWType.lean`,
  `Topology/CWComplex/Classical/ComplexProjective.lean`) and
  `Geometry/Manifold/Instances/OnePoint/Projectivization.lean`.
- Tau Ceti: `TauCeti.MapFiber.Atlas.IsContMDiff`
  (`Geometry/Manifold/FiberBundle/MapFiber.lean`), Morse functions and
  sublevel deformations (`Geometry/Manifold/Morse/`), Ehresmann
  connections, associated bundles, de Rham cohomology (homotopy
  invariance, spheres, top degree), smooth approximation, circle-valued
  maps with prescribed periods; and for the flat model the bundles
  associated with a covering (`Topology/Covering/AssociatedBundle.lean`,
  `Geometry/Manifold/Quotient/AssociatedBundle.lean`), sphere bundles
  (`Geometry/Manifold/VectorBundle/Riemannian/Sphere.lean`), the torus
  charts and orientations, mapping degrees (`Geometry/Manifold/Degree/`),
  integral Poincaré duality
  (`AlgebraicTopology/Cohomology/CompactSupport/Duality/`) and angular
  classes of circles. From Mathlib, the covering criterion
  `Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`.

## Building issues

In this order. All are sub-issues of #2396, *Build the part Sphere bundles
over surfaces*. Sizes are estimates. "P46-n" is issue `n` of
`design/sphere-diffeomorphisms.md` (#2383 until it is split); "P48-n" is
issue `n` of `design/symplectic-fibrations.md`; "P50" is the issue of
*Principal connections* (#2375 until it is split) that builds
`Fibration/Associated.lean`.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | Smoothing families of diffeomorphisms | `Smoothing.lean` | — | 450 |
| 2 | The rotation action and gluing | `Sphere/Rotation.lean`, `SphereBundle/Gluing.lean` | P48-2; P46-1, P46-3, P46-7 | 350 |
| 3 | Bundles across bands without critical points | `Clutching.lean` | 2 | 300 |
| 4 | Handles of index 0 and 1; triviality away from the maxima | `Clutching.lean` | 1, 3; P46-9 | 350 |
| 5 | Clutching loops and the finite-disc line bundle | `Clutching.lean` | 4 | 300 |
| 6 | Parity of Euler numbers and the vertical invariant | `Classification.lean` | 2; P46-8 | 300 |
| 7 | The classification | `Classification.lean` | 5, 6 | 200 |
| 8 | De Rham Leray–Hirsch for $S^2$-bundles | `DeRham/SphereBundle.lean` | P48-2; P46-1 | 350 |
| 9 | $H^2(X_B)$, the coefficients and part 1 | `RuledSurface.lean` | 7, 8; P48-3; P50 | 350 |
| 10 | Part 2: Weinstein's form | `RuledSurface.lean` | 9 | 250 |
| 11 | A map of degree ±1 onto the torus | `Degree/Torus.lean` | — | 250 |
| 12 | The flat model over the torus and its nontriviality | `Riemannian/AssociatedBundle.lean`, `SphereBundle/Flat/Basic.lean` | 7, 11 | 450 |
| 13 | Part 3 on the flat model; the milestone | `RuledSurface.lean` | 10, 12 | 300 |

Issues 1 and 11 can start at once, and issue 8 once P48-2 and P46-1 are
merged. Issues 2 to 7, and so 9, 10, 12 and 13, wait for part 46 up to its
`Trivialization.lean` (P46-7), and issue 4 for Smale's theorem (P46-9). The
milestones are proved in issues 7 and 13.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd
  ed.][McDuffSalamon2017], §6.2: Lemma 6.2.3, Exercise 6.2.4,
  Theorem 6.2.5, Exercises 6.2.6, 6.2.8 and 6.2.9.
* [S. Smale, *Diffeomorphisms of the 2-sphere*][Smale1959].
* [R. Bott, L. W. Tu, *Differential Forms in Algebraic
  Topology*][BottTu1982], §5, Theorem 5.11 (Leray–Hirsch).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002,
  Theorem 4D.1 (Leray–Hirsch).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton
  University Press, 1963, §3 (handles).
