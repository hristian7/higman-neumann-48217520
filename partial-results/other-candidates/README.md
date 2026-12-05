# The other 12 Higman–Neumann candidates: searches and partial results

**None of the other 12 `unknown-candidate` laws is proved or refuted here.** This page records what was tried, so that others need not repeat it. The scripts here (and [`../bonus.py`](../bonus.py), which screens each candidate's shape) were run inside an ETP checkout during the search; their paths may need adjusting. The `logs/` folder keeps their outputs; files named `bonus-*` come from that search.

## Terms used below

- **Normalized family.** Operations of the form $x\diamond y = A(x)B(y)^{-1}k$ on a group $G$, with $A, B$ automorphisms and $k\in G$. For E48217520, every finite model has this form (NOTE.md, Steps 1–3). For 48217671, the same reduction is proved in Lean (see below). For the other candidates, the family is only a natural place to search for counterexamples.
- **Bijective translations.** The first step of the E48217520 proof: on a finite model, the law writes the identity map as a composite of translations, so every factor is a bijection. Whether this works depends on the shape of each law.

## Summary

Every one of the 13 candidates was also checked exhaustively over all magmas of size at most 3, with no counterexample ([log](logs/small-magmas-replay.txt)).

| Equation | Counterexample search in the normalized family | Translations bijective on finite models? |
| --- | --- | --- |
| 48217671 | None found on all abelian groups of order ≤ 64 and all nonabelian groups of order ≤ 48 | Yes, in Lean. The group representation and normal form are also in Lean. |
| 58095440 | None found up to group order 8 | Yes, rows and columns, in Lean |
| 121884950 | None found up to group order 8 | Yes, rows and columns, in Lean |
| 73169078 | None found up to group order 8 | Only rows indexed by squares (composition argument, not in Lean) |
| 73169229 | None found up to group order 8 | Only rows indexed by squares (composition argument, not in Lean) |
| 102743259, 102745815, 102749116, 113067945, 113071354, 122693826, 122697948 | None found up to group order 8 | Not established. The law does not directly force bijective translations. |

## 48217671 in more detail

This is the closest sibling of E48217520: $x = y\diamond\bigl((((x\diamond x)\diamond x)\diamond((z\diamond y)\diamond y))\diamond(y\diamond z)\bigr)$ swaps $y$ and $z$ in two places. Lean proves that every nonempty finite model is a normalized operation on a group of the same size (`sibling_reference_of_group_case`, [log](logs/bonus-full-replay.txt)). So a finite counterexample would have to appear in the normalized family. The searches below rule this out up to size 48.

- **Abelian groups.** The operation is $f(x) - g(y) + k$. For each of the 27 nontrivial elementary abelian groups of order at most 64, the program took one rational canonical form for each similarity class of $f$. It solved the necessary linear equation $(f^4+f^3)gf^2 - f^4g = 1$ and checked every solution against the three coefficient equations and invertibility. Only $f = g = 1$ survives. A written lifting argument through the subgroups $p^iG$, not formalized in Lean, extends this to every finite abelian group in range: writing $f = 1+N$ and $g = 1+M$, the linearized coefficients give $N + 3M = 0$ and $-N - 4M = 0$ on each successive quotient. [Search log](logs/abelian-sibling-search.txt) · [Symbolic check](logs/sibling-relations.txt)
- **Nonabelian groups.** GAP's SmallGroups library supplied all 168 nonabelian groups of order at most 48. A necessary conjugation relation rejected 8,273,463,102 parameter triples $(A, B, k)$. The remaining 3,653,666 operation tables with $A\neq B$ were checked against the law in full, and none satisfies it. On groups of order at most 8, the excluded triples were also tested, confirming that the filter never discarded a model. [Group inventory](logs/gap-groups-48.tsv) · [Per-group results](logs/group-scan-48.tsv) · [Replay comparison](logs/bonus-final-checks.txt), 333 rows

**Toward a proof.** For E48217520 the outer-automorphism step (NOTE.md §4a) used three relations. For 48217671 only one has been found. The third-variable identity is $B^3 = \mathrm{Ad}_M\,BABA^2$ with $M = B^2(k)\,(BA)(k)^{-1}$, which holds in every group (checked in Lean) and gives $b^2 = aba^2$ in the outer automorphism group. The other two variable identities give equalities of products of automorphism values, but no further usable relations were found. Two partial results:

- *Symbolic check.* When both twists are already trivial on $G/Z(G)$ and on $Z(G)$, the central-lift coefficients for this law are $\alpha + 3\beta$, $-\alpha - 4\beta$ and $3\alpha - \beta$, and the first two force $\alpha = \beta = 0$.
- *In Lean.* If the difference $D = B^{-1}A$ is an involution, then the map $z\mapsto y(Dz)^{-1}Dy$ is an involution. Substituting it for the third variable turns 48217671 into E48217520, so the main theorem applies. This covers the case $A = B$ in particular.

The row and column results come from peeling translations off the right side of each law. For 58095440, the outer factors are $L_yR_z$. For 121884950 they are $R_{y\diamond z}L_{y\diamond y}L_z$, where surjective rows let $y\diamond z$ range over the whole set. [Composition screen](logs/translation-spines.tsv) · [Lean checks](logs/finite-translations-lean.txt) · [First screen](logs/bonus-screen.tsv)
