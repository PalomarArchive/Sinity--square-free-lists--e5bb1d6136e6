# The minimum number of square-free paths in a ternary tree

**Theorem.** In a rooted tree of depth n, every node of depth less than n has three children, with different letters on the three outgoing edges. At least T_n paths of length n spell a square-free word, where T_n is the number of square-free words of length n over one fixed alphabet of three letters. Equality is attained by putting the same three letters at every vertex. The case n=0 includes the empty word.

A list may depend on the entire path preceding it. Lists depending only on the depth give the original fixed-list comparison. These are the two questions in the paragraph on counting in [Rosenfeld, §8](https://arxiv.org/pdf/2611.26768#page=13).

This is a computer-assisted proof. The finite arithmetic uses integers and fractions. The [ternary estimates](transfer/q.md) and the first-payment bounds are regenerated from source by [verify.py](verify.py).

Write F(s,j) for the exact number of square-free continuations by j letters of a history s over one ternary alphabet, with zero value if s is already illegal. T_n=F(empty,n). A history on fewer than three letters can be embedded into an arbitrary ternary alphabet. Renaming does not affect the count. A square is a contiguous factor XX with X nonempty. Its period here means |X|.

The main idea is to compare conditional counts at successive depths of the prefix tree. A short filter sees only certain square endings. For every other first invalid extension we identify two earlier places where a letter outside the current palette was used. Disjoint intervals bound the cost assigned to the second place. A scan of earlier letters bounds the remaining cost at the first. The resulting fees are small enough for a finite verification with p=13, even when each child receives a different next list.

## The potential inequality

Fix the entire labelled tree. Identify a vertex with its unique word from the root. Call it valid if that word is square-free. Let S(u) be the longest suffix of u on at most three actual letters. Use a filter rejecting an edge if it creates a suffix square of period ≤p, or if its new ternary suffix is not square-free. A fresh edge appends a letter outside the current palette (the most recent three distinct letters) when three distinct letters have already occurred.

Assume W is positive and W_(j+1)≥β W_j for β>1. Put j=n−|u|. Assign a nonnegative value H_j(u) to each valid u and each first invalid child passing the filter. Give every edge a nonnegative fee, zero unless the edge is fresh. Use H_0≤1 on valid leaves and H_n(empty)=T_n. Require at each valid internal node, writing B for its outgoing labels,

    H_j(u) ≤ Σ_{z in B, passing filter} [H_(j−1)(uz) − fee(uz) W_(j−1)]₊.     (1)

Here [x]₊=max(x,0). Prune every branch with a zero summand. Sum (1) over surviving valid internal vertices. The root value is at most the number of surviving valid leaves plus the **net** cost [H_k(w)−fee(w)W_k]₊ of surviving first invalid children w, less the fees times their weights on surviving valid edges. Thus it suffices to pay each net cost from fees on valid ancestors. We can upper-bound the load by considering all first invalid children passing the filter, including ones pruned from the tree. Every ancestor of a surviving error survives as well.

Assign each such child just one terminal square XX. Its period q exceeds p, and X contains at least four distinct letters because the second filter would see a ternary square. Below we use M(U) W_k to bound the net cost, where U=S(w).

## Two distinguished fresh edges

Let t be the last fresh edge in the first X. The first appearance of a fourth distinct letter within X is fresh, so t occurs at or after that position. Its new suffix s=S(t) has shape 012 or 0102, of length c=3 or 4, and is contained in X with a preceding outsider still in X. Indeed the preceding triple is either all distinct or an alternating triple. In the latter case the preceding fourth letter is present because at least three different letters have already occurred in X, and it differs from both alternating letters by square-freeness. In both cases this preceding outsider lies outside the new palette A.

Let r be the number of letters from just after t to the center, and U=s y with |y|=r. By choice of t there is no subsequent change of A in copy one. Thus S at the center and at the invalid child equals U, since the outsider immediately preceding U is copied too. Let x be the first letter of X outside A, at position h, and t′ its occurrence in copy two. Its preceding h−1 letters in X form a word Z over A. The index of its earlier occurrence is t−a, with

    a≥c,   q=a+r+h,   t′=t+r+h,   S(t′−1)=UZ,   e=|UZ|=c+r+h−1<q.

Both t and t′ are valid fresh edges, because t′ leaves at least c+r further positions in copy two.

## Second payment

Choose a common ρ≥0 for charges at a given t′. Set m=max(p,e)+1 and l=max(2,h). Give the charged invalid child up to

    ρ W_(n−t′) β^(m−q) (1−β^(−l))

from t′. This costs at most ρ W_(n−t′) in total at each such edge. Indeed q≥m, and the overlap of the prefix ending at t′ with its q-shift is exactly h. A longer match would give the same square shifted one position earlier, contradicting validity of the parent. If XX starts at the very beginning, the shift is impossible and the overlap cannot be longer. So for fixed history through t′ and fixed q, h is determined and the remaining suffix of the square is forced.

For q₂>q₁, the earlier occurrence of x at offset q₂ cannot lie in the h₁−1 letters before its occurrence at q₁, since those are in A. The occurrences cannot be adjacent either. Thus the integer intervals [q,q+l−1] are disjoint. The amounts above sum to at most the full geometric series starting at m. The prefix before t′ contains the entire first X, hence has length greater than p.

## First payment

Let k=n−(t+r+q) at the rejected child. As W_(n−t′)≥W_k β^(q−h), the amount still needed is at most

    W_(n−t) β^(−a−2r−h)
    [M(U) − ρ β^max(p+1−h,c+r) (1−β^(−max(2,h)))]₊ .               (2)

Here n−t=k+q+r. The exponent on the allowance is m−h=max(p+1−h,c+r).

At the history through t, scan backward, using offsets a from the new letter at offset zero. For every occurrence at a≥c outside A, let Y be the maximal A-string immediately preceding that occurrence, in chronological order. Define D(c,a,Y) as follows. For each r≥0, every square-free U of length c+r with prefix s, and 1≤h≤|Y|+1, include (2) divided by W_(n−t) only if all the following hold.

* a+r+h>p.
* U followed by Z, the suffix of Y of length h−1, is square-free.
* If |Y|≥h, the letter immediately before Z in Y differs from the last letter of U.

Each summand pays at most one rejected descendant, since U fixes y and q=a+r+h fixes the entire second copy. The preceding mismatch is necessary from the exact h-overlap at t′. Conversely all needed first payments appear among these summands, and it is safe to overcount. The first charge at t is at most W_(n−t) times the sum of D over all these outside occurrences.

For example take p=7 and X=10203012, with the square beginning at the first position. Its first four distinct letters appear by position 5. The final fresh edge of copy one is position t=8, giving s=U=012 and r=0. The earlier outsider 3 is at t−3, so a=3, Y=Z=1020, h=5 and e=7. The second edge t′=13 has m=q=8. Its allowance in units of W_k is at least ρβ³(1−β⁻⁵), and the first price in units of W_(n−t) is β⁻⁸ [M(012)−ρβ³(1−β⁻⁵)]₊. The h=5 term passes the predecessor test because there is no earlier letter.

## Finite first prices

Only finitely many r need be considered if M is bounded and the ordinary rate is positive. At the ordinary rate stop once ρ β^(c+r)(1−β⁻²) exceeds it. A reduced rate below is possible only for a+r≤9, which is also enumerated. Write D=β^(−a)d. For each r,U,h and each Z of length h−1 with UZ square-free, put the summand into a trie at Z and subtract it at last(U)Z, indexing words in reverse order. Summing along the suffixes of Y gives exactly d. Truncating at |Z|≤H needs a uniform remainder. For each a,r,U,h only one Z can fit the given history, so one may add

    β^(−H−2)/(1−β⁻¹) Σ_{r active} β^(−2r) Σ_{U} M(U)

to d. The d function is independent of a once a≥p. The implementation accumulates d in units of 10⁻¹². A base term and any positive correction for an exceptional horizon are rounded up separately. A predecessor subtraction uses exactly the same rounded term as its addition. The tail, recursive discounts and conversion from β^(−a)d and β^(−a)R to millionths are rounded upward.

At a known outsider of offset a, knowing only suffix Y so far, bound the remaining charges by β^(−a)R(a,Y), with c implicit and

    R(a,Y) ≥ d(a,Y) + β^(−1−|Y|) R(min(p,a+1+|Y|),empty),
    R(a,Y) ≥ R(a,zY)   for every legal prepend z.

This suffices by induction on the remaining history. For a≥p take R(p,empty) at least the maximum d(p,Y)/(1−β^(−1−|Y|)); for a<p proceed by descending a. Beyond the trie cutoff H+1 all longer Y have the same retained contributions and the same tail bound, with at least as much discount to the next outsider. Thus prepend inequalities may stop at that depth. A cutoff H without the final subtraction layer is safe when the retained positive terms are kept as upper bounds.

## States and starting words

For histories with at most three total symbols, and for histories with |S|≥p, use H=F(S,j). Old actions contribute their exact continuation counts. It suffices that every fresh child after fee dominates the largest single old continuation count. This follows by matching common letters first. Before three distinct letters have occurred, the only possible histories up to renaming are empty, 0, 01 and 010. At empty every choice has the same value. After 0, a new letter is at least as good as repeating 0. After 01, a new letter is worth F(012,j)≥F(010,j), and repeating the last is illegal. After 010 only a new letter can survive. The displayed comparison is checked directly in q.json for j<50 and from lo(012)=999008>hi(010)=628653 for j≥50.

Other histories have seen at least four letters and e=|S|<p. Store the last min(p,|u|) letters newest first as ranks 0,1,2 in recency order and 3 for any outsider. Keep overlaps r_q at periods q≤p. In particular this still applies to e=p−1 when at least four letters have occurred. For a warm start, when the entire earlier word has ≤3 different letters, its first fresh action has r=0 and the mask of this new letter in the retained window is empty. For a full window, all ternary seeds of length p−1 cover these post-fresh states, using the preceding p−1 letters to upper-bound old continuation via suffix inclusion. For shorter warm starts use all ternary seeds of lengths 3 through p−2. Actual history lengths smaller than p stay distinguished. They incur no second fee, and final segments in the first charge use D instead of the unknown-tail bound.

In a mixed state use a single value H independent of the next list. Every list contains at least two labels different from rank zero, the current last letter. Distinct labels have disjoint sets of occurrences. Thus we can lower-bound the right side of (1) by the minimum over all pairs of nonlast actions with disjoint occurrence masks, including rejected actions with zero contribution. An absent label has empty mask. Two absent labels may use the same empty mask. Nothing couples the outgoing lists at distinct vertices.

A fresh action's occurrence mask over the retained history can use only outsider positions. Include every mask realized by such a letter, along with the empty mask. To enumerate a superset of possible fresh masks, join positions known equal by membership in a common rank 0,1,2 or by any of the r_q overlap equalities. Every fresh mask is a union of resulting outsider groups. Exclude adjacent matches, any mask covering both groups of a known mismatch at positions r_q and q+r_q, and any mask that makes some existing pair of adjacent equal-length blocks identical. For this last test the mask must cover both groups of every aligned pair not already known equal. These exclusions are safe because the parent word is valid. The three old masks are known. The child's new overlap at q is r_q+1 when bit q−1 of the chosen mask is set, and zero otherwise. Discard the extension at r'_q≥q. The stored ranks after transition are obtained by moving the chosen letter to rank zero, preserving the previous order of the rest, and merging older ranks into outsider. A nonfresh action reaching |S|=p enters the exact F zone. The first fee on a fresh action is fully determined by the child's ranks, its length and the price tables above. The reversal and renaming of 012 and 0102 give 012 and 0121 respectively in recency ranks. Thus the maps back to letters on the new palette send (0,1,2) to (2,1,0) and (2,0,1) respectively. Code 3 marks the positions outside A.

A prescribed string from a given vertex follows at most one path, since outgoing labels are distinct. This is all that the two payment arguments use about the tree. In particular they apply unchanged to adaptive choices.

## Exact integer checker for p=13

The integer checker consists of bellman.cpp and bellman.py. The input files are the separately checked transfer/q.json and prices/first.txt. The latter uses β=1.30143, the first trie depth 28 and a horizon-dependent second payment. Put ρ(j′)=0 for j′=4 or 5, ρ(6)=.070, ρ(9)=.064, and ρ=.075 otherwise. The second-edge proof is unchanged since all charges at that edge have the same horizon j′=n−t′. In (2) replace ρ by ρ(j′). At a fixed offset a, if j′ is one of these exceptional horizons then k=j′−a−r≥0 and the terminal cap can be taken as exactly F(U,k)/W_k. The first table uses the maximum over possible cases, as verified by fees.py.

A first fee is needed only when j=n−t≥p+1, by q+r≥p+1. A second fee is needed only when the length before the edge exceeds p and j′≥q−h≥3. If the pre-edge ternary suffix has length e<p, then h≤e−2, so j′≥p+3−e. The implementation conservatively charges the second fee also at pre-edge length exactly p. For pure seeds of pre-edge length exactly p−1 a common bound is used with the longer pure histories, so these seeds may also bear the second fee when j′≥3.

On pure histories with three distinct letters the checker compares each possible fresh child after fees to max_x F(sx,j), where s is the entire history if shorter than p−1 or its last p−1 letters otherwise. Every old action contributes at most this bound by suffix inclusion. All older terms from F satisfy the exact unfiltered ternary recurrence, because any old appended action creating a short square after |S|≥p puts it wholly inside the new ternary suffix. Indeed the final q≤p letters of the square lie on this palette and its preceding q letters are equal to them.

The compressed transition graph includes a length coordinate n*=min(p,current length). Before the p-window fills, the unused positions contain distinct nonoccurring sentinels coded as outsiders, and a mask may select only actual positions. The sentinels cause no additional equality, because a true overlap cannot run into the padding and all sentinels are distinct. The retained post-fresh signature is sufficient for the first fee with its latest p letters including the fresh edge. At n*<p the scan sees the entire history and uses D in the final block. At n*=p the scan uses R.

For mixed states define V_j as a vector of nonnegative integers indexed by the mixed states. There is a zero sink for a failed filter. Write K=10^8, k₀=50. For 0≤j<k₀ the value represented is V_j/L_j where L_j is the largest power of two ≤K/W_j. The initial V₀ has every entry L₀. For j≥k₀ use a single stationary V with value V W_j/K. All mixed coordinates are capped by F(S,j)L_j at a short horizon and by K hi(S)/10^6 in the stationary range, where hi is from q.json. Specifically for 3≤|S|≤p, let M₀(S) be the maximum of hi(S)/10^6 and all short ratios F(S,j)/W_j, with upward rounding to a millionth permitted. For a longer S use M₀ of its last p letters, valid by suffix inclusion. Call this unadjusted bound M₀(S). Then H≤M₀(S)W_j at every first invalid child. The cap at a truly short horizon is the exact count, as required for a waived second price at j′<p.

The net cap M can improve on M₀ for two keys. If r=0, the final letter of X is the fresh letter at t. The previous three distinct letters all occur earlier in X. The copy of this last edge at the rejected terminal is therefore also fresh. The terminal has pre-edge length greater than p and pre-edge suffix length at least three, so at k≥13 it is charged at least .075 W_k. Its incoming fee has already been deducted in (1), and this invalid edge pays for no descendant. For U=012 or 0102 take the larger of M₀(U)−.075 and all F(U,k)/W_k for 0≤k<13, rounded up to millionths. This gives .926171 and .765499, respectively. Only r=0 can give these keys. A three-letter reset followed by one more letter starts with three different letters and cannot make 0102. Truncation to 13 letters cannot give a key of length 3 or 4. All other M equal M₀. Only the price calculation uses the reduced caps. In particular H is unchanged.

The pure values of a mixed child entering |S|=p are represented exactly in short steps. At the stationary step the lower bound K lo(S)/10^6 is used. In checking pure seeds use exact old counts at short horizons and the corresponding upper endpoint in the stationary range. The values of H on the pure zone remain F themselves.

At horizon j the first and second fees are input in millionths. For a short step, multiply each by ceil(W_j L_j)/10^6 and round up, so subtracting both from the child units is conservative. For a pure seed they can instead be rounded up together. For stationary steps multiply by K/10^6. Use positive parts. The pair minimum is exact. A partial pair of cost at least the current minimum may be skipped since contributions are nonnegative. A vector u of lower bounds for the child sums is thus in units L_j (short) or K/W_j (stationary).

To obtain the mixed parent vector, take the floor of each lower bound times the indicated factor and clip to the indicated parent cap.

* For j+1<k₀ use L_(j+1)/L_j.
* For j+1=k₀ use K/ceil(W_k₀ L_(k₀−1)).
* For j≥k₀ use 1/1.30177, valid by the upper growth bound on W.

This proves (1) in each finite step, including the transition. Starting with the mixed vector at the transition, apply the stationary step, always taking the minimum of the old entry and the newly calculated one. During one sweep earlier mixed states may already have been reduced in place. A sweep with no reductions is a certificate. Each entry is then ≤ its lower bound computed from that same vector, using the stationary factor. Because the final vector is also no larger than at the transition, it still satisfies (1) as the parent vector at j+1=k₀. Pure seed checks are performed on every finite step and on the stationary vector, including the terminal sweep.

## Arithmetic and replay

At p=13 a word of rank codes takes 26 bits. Its length tag above those bits uses at most four more. Each overlap takes four bits, hence the whole vector takes 52, and the occurrence mask takes 13. The hash is unsigned and key equality checks all fields. There are 1,627,839 states including pure entries and sink, and 24,245,574 actions. These totals are below the limits of the 32-bit indices.

The C++ checks enforce nonnegative pure values and mixed caps below 300,000,000. This bounds every individual child term. A pair is below 600,000,000. All signed integer sums and differences fit in 32 bits. Fees in the input are bounded by 60,532 millionths per block. At most 13 blocks are used, and the sum before adding the second fee is checked below one million. The second fee is at most 75,000 millionths. The raw fee multiplier and all step factors use at most 2·10^8 as numerator or denominator. The products with a fee or a child sum fit in 64 bits. All scales outside this C++ calculation are handled by Python integers and fractions.

From the common parent directory the following commands describe the certificate in order. They require Python 3 with assertions enabled and a C++20 compiler.

    python3 transfer/q.py
    python3 prices/fees.py transfer/q.json prices/first.txt 28 4=0 5=0 6=0.070 9=0.064
    python3 words/check_inputs.py transfer/q.json prices/first.txt
    python3 words/bellman.py transfer/q.json prices/first.txt 160

The last argument is the maximum number of stationary sweeps. The program fails if it does not reach exact stabilization. The checker uses all 216 canonical three-distinct-letter histories of lengths 3 through 13. The additional reference history 010 is used only in the initial two-color comparison.

All seed comparisons passed at every short horizon and through the stationary computation. The maximum decrease was 0 at sweep 117, numbering from 0, with a minimum stationary seed gap of 4,362,263 in units of 10⁻⁸. This verifies (1) for every horizon. Combining it with the two bounds on assigned payments proves the theorem.

Both this adaptive statement and the fixed-list conjecture have [complete proofs in Lean 4](lean/SquareFree.lean). The two numerical checkers give separate ways to verify the finite inequalities in these notes.
