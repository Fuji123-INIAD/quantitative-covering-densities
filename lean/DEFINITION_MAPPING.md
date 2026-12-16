# Definitions against REV3

The authoritative text is [§1](../paper/sections/introduction.tex) and [§2](../paper/sections/locality.tex). The exact printed signatures are in [statements](verification/statements.txt).

| Manuscript object | Encoding and boundary |
|---|---|
| D, C, R | `Serves d R a` quantifies over demands in d and witnesses in a. `costs` additionally requires a ⊆ c. `optimum` takes the natural infimum. Its value on infeasible input has no optimization meaning. With decidable incidence `enumerate` filters the finite powerset and `mem_enumerate` specifies it. This is exponential. |
| b_S(F) | `window F S` uses c = F − S and incidence f − y ∈ S. `LocalCover` instead chooses a mark with f − s ∈ A. The equivalence and pruning to A ∩ (F − S) justify arbitrary finite centres, including outside F. |
| Q, p, C* | `G →+ Q` on additive commutative groups, `QuotCover p S c` means ∀q ∃s∈S, q−p(s)∈c. This is exactly coverage by the image even with coincident marks. `Optimal` compares against **every** such finset. `hits` filters offsets and `shift` takes a set image. |
| P, [G:P] | `AddSubgroup G`, quotient by P and its Fintype cardinality. Finiteness and finite index convert both ways. AddGroup.FG is equivalent to Module.Finite ℤ G. The order equivalence AddSubgroup.toIntSubmodule retains the carrier. |
| intro:density | `fractions S` quantifies over P, a finite enumeration of G/P and a covering finset c in that quotient. Numerator and denominator cast separately to ℝ. Its inverse image is P-invariant by addition and covers by surjectivity. Conversely `descend` recovers a finset with exactly the given inverse image for each P-invariant set. Surjectivity makes that finset precisely C/P. Thus pairs (C,P) and (P,c) give the same fractions. `density` uses real sInf, without selecting a minimizing period. |
| F ⊖ S | `erosion` filters F − S. If S is nonempty, any w satisfying the universal condition equals (w+s)−s for one s∈S. The formula is used only in that domain. |
| Γ_m, v_i, K | `Gamma k` is the subtype of `zeroSum k` on Fin k → ℤ, with k=m+1. Use base 0 for REV3. `root i j` allows i=j to encode zero. `mark base i`, `quotientMark`, `RootAvoiding` use arbitrary additive subgroups K. |
| P_t, E_t, H_t | `rootBall k t` uses natAbs and the bound 2t. `words base t` is a finset, with zero steps permitted for padding. `layer` takes the distinct quotient image and `volume` counts it. |
| Euclidean metric | `sqLength` sums integer squares over **all** k coordinates. No default product norm is used. The real length is √(sqLength cast to ℝ). The lattice projection theorem allows an arbitrary inner product. |

## Relations and weighted costs

K(S) is the kernel of a ↦ ∑ i, aᵢ • sᵢ. The full integer rows map into rational rows. Rank is rational span dimension. Saturation pulls that span back to Γ, equivalently using a positive integer multiple. Closed tests include equality. Additive closure of short rows gives J_B and rational span pullback gives U_B. Containment of U_B in K uses saturation. The J_B version preserves torsion in arbitrary K.

For [Appendix D](../paper/appendices/weighted.tex) the pairs of type and position keep coincident centres of different types distinct. The inequalities use sums of nonnegative costs and remain valid at zero cost.

## L1-B, REV3 loc:growth

| Mathematics | Lean |
|---|---|
| k=m+1 vertices | `Fin k`, with explicit `base : Fin k`. The manuscript uses 0. Existence of a base permits k=1 as well. |
| Directed coordinates | `Edge k` is the subtype of ordered pairs with distinct endpoints. `edgeRoot` subtracts the second unit row from the first. Neither reversals nor quotient coincidences merge coordinates. |
| u, degree, support | `Edge k → ℕ`, `degree` and `supp`. `atom i` is the unit multiplicity. `cut P t` filters a finite box of functions with values in Fin (t+1). |
| Φ and its quotient | `rootSum` sums natural multiples in Gamma k. `qSum K` projects the result. K is any AddSubgroup (Gamma k), with no quotient finiteness requirement. |
| Normal forms | `Normal (qSum K) u` excludes all strictly preferred alternatives in the fibre. `Prefer` compares degree, then `lexKey` with a fixed finite coordinate numbering. The predicate is independent of t. |
| Signed relation | `UnitFlow s z` bounds all integer entries by −1 and 1 and confines the nonzero entries to s. `flow` is the signed root sum. `positiveWord z` applies Int.toNat coordinatewise. |
| Normal ball | `cut (Normal (qSum K)) t` maps bijectively to `layer base K t`. The target cardinality is the unchanged `volume base K t`. |

Classical choices of an enumeration and decidable equality in finite constructions impose no mathematical hypothesis on K. The factor k−1 depends only on the original vertex set.

## L2-A definitions now implemented

* shape base K is the image of the marked rows and freq base K is its periodic density. demands base K t uses the inner layer t−1. winCount is the existing finite optimum on these demands.
* SameTable t K J compares membership on P_(2t). SameFibres compares induced equivalences on a finite source. The transport off the represented image is arbitrary.
* rowVec is in EuclideanSpace ℝ (Fin k). rowLength is the square root of the cast full integer square. shortRows uses ≤. intTrunc is AddSubgroup.closure. satTrunc is hull, the preimage of the rational span of the full rows. Saturated K means hull K ≤ K, with reverse inclusion from subset_hull.
* relationRank is Module.finrank over ℚ of the rational span. familyY k j requires root avoidance and rank ≤ j. familyX adds saturation. goodRadii and goodIntRadii require B≥0 and the upper relative inequality over their respective families. radius and intRadius take the real infimum. NeZero k supplies label 0, with the bounds proved for k≥2. elementarySteps uses a natural ceiling and elementaryBound multiplies it by 2√2.

## L3-A

`fourMarks` orders S_n as 0, (n+1)e, f, f+ne. `fourShape` is their set image. `fourKer` uses the full zero-sum domain of `fourMap`. `fourRow` is (−n,n,n+1,−n−1), `fourLength` is √(4n²+4n+2). `centerBit` is integer-valued. `forwardRes` subtracts the labelled shifts, `reverseRes` adds them. `fourPull` places the origin at any quotient point. `pairWeight` counts both rows including repetitions. The filter is the right-hand neighbourhood of 0.

## L4-A

`liftOffsets h s ξ y` is Z_y in H. `liftCentres h s ξ C a` is B_a in Q, written as a filter by a ∈ C−Z_y. The labels range over any finite type, so they may repeat in either group. `scalePeriod G m` is mG, the image of natural scalar multiplication.

## L4-B

G = Λ, W = L in the grid construction, j embeds W in V. P is the lattice restriction. `grid j D` is the inverse image of j(W) under multiplication by D. `Transversal j D F` requires F inside this group and a unique translating lattice element for each point. Injectivity of j makes this exactly one representative per class. `RationalOn j P` is pointwise denominator existence. `transferPeriod L P M` is L + M ker(P). E is written directly as F − T.image P with pointwise finite-set subtraction.

## L4-C

`width` takes the maximum over ordered pairs from T, with value zero for an empty auxiliary input. The main theorems require nonempty T. `ProjectionBound` and `StrictProjection` compare all ordered pairs against the quadratic form, with the identity contribution moved to the left. `Nearest` minimizes the norm over translates by j(W). The scalar estimates use a nontrivial L for the shortest nonzero length. Rank is the finite integer rank of L, equal to the real dimension by the compatible bases.

## L5-A

`RowSpace k` uses the full Euclidean model. `RatVec` is coordinatewise rationality. `gsCoeff` and `gsStep` give the scalar coefficient and residual map. `Rounded K Q c` means every row of K admits an integer lift with the same residual and squared length at most the residual energy plus c. `correction a q s` is the quarter-sum over s < j ≤ q. `scheduleBound a q` is the square root of the maximum in 4.2, defined to be zero when q=0. The values of a outside 1…q are irrelevant. `Stopped` records the saturated subgroup and the alternative stated in the lemma.

## L5-B

`threshold ε s` is r_s and `linearThreshold q ε s` is r_q s/q. The main uses are at positive s, ε and q. `energy a q s` is the expression inside the schedule maximum. `profile q s` is G_s, and `comparisonC q` uses the proved maximum index min(q,7). `nonlinearBound` and `linearBound` reuse scheduleBound. `numericalTest` explicitly quantifies the independent numerical inputs of the restricted criterion.

## L2-B

`SetCover` means ∀ x, ∃ s ∈ S, x−s ∈ C. `Tiles` uses unique existence with the same predicate. `Folner` uses cardinalities of symmetric differences divided by the sample size. `sample` and `lowerDensity` use a real ratio and the lower limit at infinity. `box` is a pullback of the zero-based product box with finite factor T. `diffGroup` is the subgroup generated by S−S and `normalized` is based at any selected mark. `configMap` sums all k signed integer coefficients, including the base label. `RationalAffine` chooses those base marks as origins for an isomorphism of the two rational difference spans.

## L3-B

`primeC p` is the binomial coefficient (2p−2 choose p−1). `primeOffset` sums multisets of labels. `primeExcess` uses a natural-valued indicator before real subtraction. `productRows` and the column map read the p-by-ℓ matrix by finProdFinEquiv. `productKernel l K` is the kernel of the actual paired marks. `twoKer m` is the kernel of the second coordinate reduced to ZMod m and `twoOffenders` uses a strict upper bound.

## L3-C

`symInterval` is the inclusive integer interval [−n,n]. `Dominates` allows a point to dominate itself. `tripleSet` uses positive gaps a,b and `ceilDiv3_eq` checks the natural ceiling. `tripleOffenders` requires L≥5, L mod 3=2, L<1/ε. `huangL` sums squares through k−2. `HGap` puts the forward gap at centres and zero elsewhere. `HRate` records the two rate inequalities and a specified weight. The final results instantiate these predicates with no external proof requirement.

## B.1–B.3

Use `attribute [local instance] membershipTopology` for all statements on subgroups. The topology is induced from the full product of the discrete Bool spaces by membershipIndicator. The cone is Set.Ici in the inclusion order. Families X and Y use the original saturated and unrestricted root-avoiding rank bounds. The zero subgroup is ⊥. The layer indexed by −1 is written ∅ separately to avoid natural subtraction at zero. The spectrum uses the base label 0. The assumption [NeZero k] needed to write that label is implied by 2 ≤ k. The two existential spectra quantify over groups in Type, with universe-polymorphic realization lemmas reducing every larger input to a quotient of Gamma k.

## C.1

A RowTests k is a finite set of zero-sum integral rows, with order and multiplicity irrelevant. A rational subspace in H is represented by a finite spanning set of such rows. span_rowLattice clears denominators and represent_space proves coverage of all subspaces of H. bundle_rows expresses all positive subspace requirements by their union. A pair in Meets encodes B and C in that order. jointRows adds all the C generators to the required set, so its rowSpace is W. Equality of the intersection with C enforces C ≤ B. xCriterion writes the dimension inequality additively with no truncating subtraction.

BranchCode consists of an exact rank s, required rows, intersection tests for X, and excluded rows for Y. The single family bit selects the applicable tests and the interpretation of presented, by saturation for true and integer closure for false. capOK enforces the ambient bound j. branchSet checks s ≤ j separately. constrained is a finite union. BranchLaw records the rank filtration, its least group W and the ability to reach each rank while preserving every finite list of membership tests. Its use sets p to relationRank W, equal to the dimension of W by span_rowLattice in the X case.

## C.2–C.4

* A full pattern is stored as the positive subset S of the test set P. A negative zero is rejected before passing to line intersections. tableSteps uses a rational ceiling with half the requested tolerance. tableRows uses the ball at twice that integer. Additional tests may be inserted by union. tableInterval is a pair of rationals. SpectrumData is a finite set of triples with a realizer and both endpoints. Multiple surviving branches may contribute witnesses on one pattern. interval_constant proves that equal patterns give identical intervals.
* spectrumAlgorithm returns codes interpreted by presented x. The conversion integerTable returns ordinary generating rows in either family. Its SpectrumLaw uses false for decoding and retains the original constrained set as its domain. The output group does not change. The conversion searches for images of all based roots under a retraction onto the saturation. A free quotient splits, so such a map exists. Checking the images and agreement on P suffices since the kernel of the difference from the identity is saturated.
* ApproxMenu and ExactMenu impose the antichain on the represented groups. IntMenu and IntPredicate always take integer generating lists, including in X. The Boolean predicate must be correct on all valid inputs at the specified k, family, rank bound and threshold. LeftGap stores the positive rational and the weak upper bound α−δ on every strictly low value. No choice of an exact threshold oracle is made.

## D.1

I is any finite type, S and A are indexed families of finite subsets of the ambient abelian group. shapeUnion S is the union over all indices. Only this union needs to be nonempty. typedPairs uses (type, position) and byType is inverse in both directions. weightCost sums the cardinalities multiplied by their own real costs. Reusing one location under two different labels charges both. typedCosts restricts A i to F − S i. typedWindow is the real infimum of that finite nonempty list of feasible costs, attained by typed_window_exists. typedDensity is the infimum of typedFractions over finite-index common periods. weighted_period identifies this set with separateTypedFractions, in which each type chooses its own finite-index period. The marked specialization starts with one family of labelled rows of union marks b and maps it into both quotients.

## L6 · finite inputs

integerApprox maps the C.3 codes through integerRows and always decodes via integer span. The represented set, its antichain property and both thresholds are unchanged. CoversThreshold allows any finite list of integer presentations after order and duplicate removal. Its domain is the specified family. It makes no assertions about invalid queries.
