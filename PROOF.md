# Equation 48217520 implies the Higman–Neumann law on finite magmas

_December 2026. Every step below names the Lean declaration that checks it. The Lean files are in [`lean/`](lean/), and a reading guide is at the end._

## The result

A magma is a set $M$ with a binary operation $\diamond$. Consider the laws

$$x = y\diamond\Bigl(\bigl(((x\diamond x)\diamond x)\diamond((y\diamond z)\diamond y)\bigr)\diamond(z\diamond y)\Bigr) \qquad\text{(E48217520)}$$

$$x = y\diamond\Bigl(\bigl(((y\diamond y)\diamond x)\diamond z\bigr)\diamond\bigl(((y\diamond y)\diamond y)\diamond z\bigr)\Bigr) \qquad\text{(E42323216)}$$

The second is the Higman–Neumann law. Its models are exactly the groups with right division, $x\diamond y = xy^{-1}$ [HN52].

> **Theorem.** Every finite magma satisfying E48217520 satisfies E42323216. The same holds for every magma, finite or not, in which all left and right translations are bijective. Conversely, E42323216 implies E48217520 in every magma.

So on finite magmas, E48217520 is another single law for group division. In the Equational Theories Project's [data file](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/Higman-Neumann.json), 48217520 is one of 13 `unknown-candidate` laws, which the paper describes as having "neither a counterexample nor a proof even for finite magmas" [ETP, §10]. This result would move it to `finite-equivalent`. For infinite magmas, Douglas McNeil has reported models of E48217520 that do not satisfy E42323216, in the Lean Zulip chat (channel #Equational, thread "Infinite counterexamples", 10 October 2026). We have not checked them. If they are confirmed, E48217520 is `finite-equivalent` and not equivalent to E42323216 on all magmas, so the theorem above is the full answer for this law.

_Context._ The Equational Theories Project searched all laws of order at most 8 for single axioms of group division. For the 21 laws it showed to be equivalent to E42323216 on finite magmas, the technique the paper illustrates is a short composition argument followed by an automated prover run [ETP, §10]. The 13 remaining candidates, E48217520 among them, resisted both proof and countermodel searches. The proof below instead identifies every finite model with a group isotope and then uses group theory.

## Notation

Write $L_a(t) = a\diamond t$ and $R_a(t) = t\diamond a$ for the left and right translations. Thinking of the operation table, $L_a$ is the row of $a$ and $R_a$ its column. Maps compose right to left. Put

$$C(x) = (x\diamond x)\diamond x,\qquad P(y,z) = (y\diamond z)\diamond y,\qquad Q(y,z) = z\diamond y,$$

so E48217520 says that $x = L_y\,R_{Q(y,z)}\,R_{P(y,z)}\,C(x)$ for all $x, y, z$. For group automorphisms, a product $XY$ means $X\circ Y$, and $\mathrm{Ad}_g(t) = gtg^{-1}$. Letters such as $t, d, r, s$ are reused as local notation within each section.

## Outline

1. In a finite model every translation is a bijection.
2. With bijective translations, the magma is a disguised group: $x\diamond y = f(x)\,g(y)$ for some group structure and bijections $f, g$.
3. The law forces this into the normal form $x\diamond y = A(x)\,B(y)^{-1}k$ with automorphisms $A, B$.
4. It suffices to show $A = B$, because then every square $x\diamond x$ equals $k$, and constant squares give the Higman–Neumann law.
5. We prove $A = B$ by passing to central quotients twice. This uses a relation computation among outer automorphisms, a computation for inner automorphisms, the abelian case, and a lift through the center.

## 1. Translations are bijections

**Lemma 1.** In any model, each $L_y$ is onto. $C$ is one-to-one, and so is $R_a\circ C$ for every $a$.

*Proof.* The law writes $x$ as $y\diamond(\cdots)$, so $L_y$ is onto. Fix $y = z = x_0$. Then the law reads $t = D(C(t))$ for one fixed map $D$, so $C$ is one-to-one. Given $a$, choose $y$ with $a\diamond y = a$ and then $z$ with $y\diamond z = a$, using that rows are onto. Then $P(y,z) = a$, and the law $x = y\diamond\bigl((C(x)\diamond a)\diamond(z\diamond y)\bigr)$ recovers $x$ from $C(x)\diamond a$. ∎ _Lean: `candidate_left_surjective`, `candidate_cube_injective`, `candidate_right_injective_on_cubes`._

On a finite set, a map from the set to itself is one-to-one exactly when it is onto. So $C$ is bijective, each $R_a$ is one-to-one on the image of $C$ (which is everything) and hence bijective, and each $L_y$ is bijective. _Lean: `candidate_bijective_of_finite`, `candidate_finite_bijective`._ The empty magma satisfies every law, so we may also fix a base point.

_Remark (infinite magmas)._ Finiteness is used only in this paragraph. In any model, rows are onto and $C$ is one-to-one (Lemma 1). If moreover every row is one-to-one and $C$ is onto, then the columns are one-to-one and onto, and everything below applies unchanged. _Lean: `candidate_right_injective_of_cube_surjective`, `candidate_right_surjective_of_left_injective`._ So a model of E48217520 that fails E42323216 (necessarily infinite) must have a row that is not one-to-one or a map $C$ that is not onto. The infinite models reported by McNeil (see "The result" above) must fail one of these two properties.

## 2. A disguised group

**Lemma 2.** Suppose all translations are bijective, and fix $o\in M$. Then there are a group structure on $M$ with identity $o$ and bijections $f, g$ with $x\diamond y = f(x)\,g(y)$.

*Proof sketch.* First, $C$ is onto: given $t$, the law with $y = z = o$ exhibits $t$ as a cube, after cancelling bijective translations. Next, a composite $R_aR_c$ of two right translations is determined by its value at $C(o)$. Choose $y$ with $y\diamond R_aR_c(C(o)) = o$, then $z$ with $z\diamond y = a$, so $Q(y,z) = a$. Comparing with the law at $(o, y, z)$ and cancelling bijective translations gives $c = P(y,z)$. The law then says $L_yR_aR_cC = \mathrm{id}$, so $R_aR_c = L_y^{-1}C^{-1}$ depends only on $y$. _Lean: `decode`, inside `candidate_group_isotope_functions`._ From this, any such composite can be rewritten as $R_{a'}R_{c'}$ with either index chosen in advance. Consequently the maps $T_a = R_aR_o^{-1}$ are closed under composition: $T_aT_c = T_d$ for some $d$. The map $a\mapsto T_a(o)$ is a bijection, so setting $x\cdot y = T_{a}(x)$ where $T_a(o) = y$ defines an associative product with identity $o$ and inverses. In these coordinates $x\diamond y = R_o(x)\cdot\bigl(T_y(o)\bigr)$. ∎ _Lean: `candidate_group_isotope_functions`, `candidate_group_isotope`._

## 3. The normal form

**Lemma 3.** If a group $G$ carries an operation $x\diamond y = f(x)\,g(y)$, with $f, g$ bijections, that satisfies E48217520, then there are automorphisms $A, B$ of $G$ and $k\in G$ with

$$x\diamond y = A(x)\,B(y)^{-1}k.$$

*Proof sketch.* All translations are bijective here, and $C$ is onto. Because $L_y$ is one-to-one, the law shows that for fixed $y$ the map $u\mapsto (u\diamond P(y,z))\diamond Q(y,z)$ does not depend on $z$. Take $y = 1$ and choose $z_0$ with $g(P(1,z_0)) = 1$. Comparing $z$ with $z_0$ gives $f(ts) = f(t)\,f(1)^{-1}f(s)$ for all $t, s\in G$. So $A(x) = f(x)f(1)^{-1}$ is an automorphism, and $x\diamond y = A(x)\,v(y)$ with $v(y) = f(1)g(y)$. Comparing the law at general $y$ with $y = 1$, after substituting the new form, gives $v(ts) = v(s)\,v(1)^{-1}v(t)$ for all $t, s$. _Lean: the steps `law`, `translate` and `offsetOnto` inside the proof._ So $B(x) = v(1)\,v(x)^{-1}$ is an automorphism. With $k = v(1)$, $x\diamond y = A(x)B(y)^{-1}k$. ∎ _Lean: `candidate_has_automorphisms`. The operation $A(x)B(y)^{-1}k$ is called `twisted A B k`._

**Lemma 4.** If all squares $x\diamond x$ equal one element $e$, then E48217520 implies E42323216. ∎ _Lean: `reference_of_constant_square`._ This is a short equational derivation. It first gets the right identity $y\diamond e = y$ and the involution $e\diamond(e\diamond x) = x$, then the Higman–Neumann law.

In the normal form, $x\diamond x = A(x)B(x)^{-1}k$, so **it suffices to prove $A = B$**. Then every square equals $k$. (The argument below in fact gives $A = B = 1$.)

## 4. Proving $A = B$

Let $Z = Z(G)$ be the center and $\bar G = G/Z$. Automorphisms preserve $Z$, so $A, B$ induce automorphisms $\bar A, \bar B$ of $\bar G$, and the normal-form operation descends to $\bar G$. _Lean: `quotient_candidate`._

### 4a. Outer automorphisms: $\bar A$ and $\bar B$ are inner

Expanding the right side of E48217520 for the normal form gives

$$y\diamond(\cdots) = A(y)\,B(k)^{-1}\,(B^2A)(z)\;m_y\;(BABAB)(z)^{-1}\;n_y\;\bigl(BA^2(C(x))\bigr)^{-1}k,$$

$$m_y = (B^3y)^{-1}\,B^2(k)\,(BA\,k)^{-1}\,(BABA^2)(y),\qquad n_y = (BABA)(k)\,(BAB^2y)^{-1}\,(BAB)(k).$$

_Lean: `expand_rhs`._ The left side $x$ does not depend on $z$. Comparing $z$ with $z = 1$ gives an identity of automorphisms:

$$B^2A = \mathrm{Ad}_{m_y}\circ BABAB\qquad\text{for every } y.$$

_Lean: `third_var_conj`._ Two values of $y$ give the same automorphism, so $m_1^{-1}m_y$ is central. _Lean: `middle_word_central`._ Comparing the law at $x = z = 1$ for general $y$ and for $y = 1$ gives a third identity in $G$:

$$A(y)\,B(k)^{-1}\,m_y\,n_y = B(k)^{-1}\,m_1\,n_1\qquad\text{for every } y.$$

_Lean: `second_var_word`._

Project to $\bar G$ and work in the outer automorphism group $\mathrm{Out}(\bar G) = \mathrm{Aut}(\bar G)/\mathrm{Inn}(\bar G)$. In this subsection only, $a$ and $b$ denote the classes of $\bar A$ and $\bar B$ there. Each identity, read in $\mathrm{Aut}(\bar G)$ as a function of $y$ or $z$, says that two automorphisms differ by an inner one:

- the conjugation identity gives $\bar B^2\bar A \equiv \bar B\bar A\bar B\bar A\bar B$;
- centrality of $m_1^{-1}m_y$, with the formula for $m_y$, gives $\bar B\bar A\bar B\bar A^2 \equiv \bar B^3$;
- the third identity gives $\bar A \equiv \bar B\bar A\bar B^2$.

Here $\equiv$ means equal modulo $\mathrm{Inn}(\bar G)$. After cancelling a leading $b$ in the first two, the relations in $\mathrm{Out}(\bar G)$ are

$$ba = (ab)^2,\qquad aba^2 = b^2,\qquad a = bab^2.$$

These force $a = b = 1$. Let $r = b^{-1}a$, so $a = br$.

- **$r^2 = 1$.** The first two relations give $b^2 = aba^2 = (abab)(b^{-1}a) = (ba)(b^{-1}a) = b\,a\,b^{-1}a$. So $b = ab^{-1}a$, which says $(b^{-1}a)^2 = 1$.
- **$rbr = b^{-2}$.** The third relation gives $r = b^{-1}a = ab^2 = brb^2$. Multiply on the right by $b^{-2}$ and on the left by $r$.
- **$(ab)^2 = b$.** We have $ab = brb$. Rearranging $rbr = b^{-2}$ gives $brb = rb^{-1}$ and $rb^{-1}r = b^2$. Hence $(ab)^2 = rb^{-1}\,rb^{-1} = b^2b^{-1} = b$.
- **$a = b = 1$.** The first relation gives $b^2r = ba = (ab)^2 = b$, so $r = b^{-1}$. Then $rbr = b^{-1}$ and $rbr = b^{-2}$, so $b = 1$ and $a = br = 1$.

Thus $\bar A$ and $\bar B$ are inner: $\bar A = \mathrm{Ad}_{\bar a}$ and $\bar B = \mathrm{Ad}_{\bar b}$ for some elements $\bar a, \bar b\in\bar G$ (a new use of these letters, not the classes above). ∎ _Lean: `three_relations_trivial`, `automorphisms_inner_mod_center`._

### 4b. Inner automorphisms agree on the next quotient

In this subsection, $a, b$ are group elements again.

**Lemma 5.** Let $H$ be any group, and suppose $x\diamond y = \mathrm{Ad}_a(x)\,\mathrm{Ad}_b(y)^{-1}k$ satisfies E48217520 on $H$. Then $\mathrm{Ad}_a$ and $\mathrm{Ad}_b$ induce the same automorphism of $H/Z(H)$.

*Proof sketch.* Write the operation as $x\diamond y = u\,x\,v\,y^{-1}w$ with $u = a$, $v = a^{-1}b$ and $w = b^{-1}k$. At $x = 1$ the law becomes

$$1 = \lambda(y)\cdot z\,K(y)\,z^{-1}\cdot \rho(y)\qquad\text{for all } y, z,$$

where $t = w\,v^{-1}w^{-1}u^2$, $K(y) = v\,y^{-1}t\,y\,v$, and $c = (1\diamond 1)\diamond 1$,

$$\lambda(y) = u\,y\,v\,w^{-1}u,\qquad \rho(y) = w\,v\,y^{-1}w\,v^{-1}c^{-1}u^{-2}w.$$

(We write $\lambda, \rho$ rather than $L, R$ to avoid a clash with translations.) Independence of $z$ makes every $K(y)$ central in $H$. Now pass to $\bar H = H/Z(H)$ and write bars for images. There $\bar K(y) = 1$ and $\bar\lambda(y)\bar\rho(y) = 1$ for every $y$. From $\bar K(y) = 1$ for all $y$: $\bar t$ is central in $\bar H$, and $\bar v\bar t\bar v = 1$. From $\bar\lambda(y)\bar\rho(y) = 1$ for all $y$: $\bar d = \bar v\,\bar w^{-1}\bar u\,\bar w\,\bar v$ is central in $\bar H$. Let $U, V, W$ be conjugation by $\bar u, \bar v, \bar w$ on $\bar H$. Then $\bar t$ central gives $WV^{-1}W^{-1}U^2 = 1$, $\bar d$ central gives $VW^{-1}UWV = 1$, and $\bar v\bar t\bar v = 1$ gives $V^2 = 1$. With $V^{-1} = V$, the second relation gives $W^{-1}UW = V^{-2} = 1$, so $U = 1$; then the first gives $V = 1$. So conjugation by the image of $v = a^{-1}b$ is trivial on $\bar H$, which is the claim. ∎ _Lean: `inner_word`, `inner_finish`, `inner_maps_agree_mod_center`._

### 4c. The abelian case

**Lemma 6.** Let $S$ be an abelian group, written additively, with automorphisms $f, g$ and $k\in S$. If $x\diamond y = f(x) - g(y) + k$ satisfies E48217520, then $f = g = 1$. No finiteness is needed.

*Proof.* Work in the ring of additive endomorphisms, with $fg = f\circ g$. Expanding the law and evaluating at $(0,0,0)$ and on each coordinate axis gives

$$g^2f = gfgfg,\qquad f + gfgf^2 = gfg^2 + g^3,\qquad -gf^4 + gf^3g + gf^2g = 1.$$

_Lean: `abelian_coefficients_of_candidate`._ Put $s = fg$ and $t = g$. The first equation gives $gf = s^2$ after cancelling $g$ on the left, hence $ts = s^2t$ and $t^is = s^{2^i}t^i$. Substituting, the other two equations become

$$Y:\; t^4 + s^2t^3 = s + s^5,\qquad X:\; (s^{12}-1)\,t^3 + s^{14}t^2 - s^{15} = 0.$$

_Lean: `candidate_abelian_maps_unrestricted`._ In $Y$, put $p = t^4$ and $q = s^2t^3$. Then $ps = s^{16}p$, $qs = s^8q$, and $p + q$ commutes with $s$. Eliminating gives $(s^{16}-s)(s^{16}-s^8)\,p = 0$ and $(s^8-s)(s^{16}-s^8)\,q = 0$. Cancelling the invertible factors, with $r = s^8 - 1$, leaves $(s^{15}-1)r = (s^7-1)r = 0$, hence $(s-1)r = 0$. _Lean: `eliminate_sum`, `candidate_abelian_annihilator`._ Put $d = s - 1$. Since $r = (1 + s + \cdots + s^7)\,d$ and $dr = 0$, we get $r^2 = 0$. The skew relation gives $t^3d = rt^3$, so $t^3d^2 = r^2t^3 = 0$. Cancelling $t^3$ gives $d^2 = 0$. _Lean: `candidate_abelian_operators_unrestricted`._ Finally, $d^2 = 0$ gives $sd = ds = d$. Multiplying $X$ and $Y$ by $d$ on the left gives $dt = d$. The skew relation gives $td = 2d$, so $t^jd = 2^jd$. Multiplying $X$ and $Y$ by $d$ on the right then gives $4d = d$ and $16d + 8d = 2d$. Together these force $d = 0$. Then $s = 1$, $X$ gives $t^2 = 1$ and $Y$ gives $t = 1$, so $f = g = 1$. ∎ _Lean: `operators_of_square_zero`, `maps_eq_one_of_abelian_affine`._ The polynomial identities are also checked by [`check-abelian-note.py`](verification/check-abelian-note.py).

### 4d. Lifting through the center

**Lemma 7.** If the normal-form operation satisfies E48217520 on $G$, and $\bar A = \bar B$ on $G/Z$, then $A = B$. (The proof gives $A = B = 1$; the Lean theorem `same_of_quotient_same` states $B = A$.)

*Proof.* On $\bar G$ the operation has equal twists, $\bar x\diamond\bar y = \bar A(\bar x)\bar A(\bar y)^{-1}\bar k$. Every square is $\bar k$, and the law at $(x,x,x)$ gives $\bar x\diamond\bar k = \bar x$. At $\bar x = 1$ this gives $\bar A(\bar k) = \bar k$, and then $\bar A = 1$. So $\bar A = \bar B = 1$. _Lean: `equal_twist_is_identity`, `quotient_identities`._

Hence $A(x) = x\,\alpha(x)$ and $B(x) = x\,\beta(x)$ for homomorphisms $\alpha, \beta\colon G\to Z$. The coset $Zk$ is closed under $\diamond$, because $A(k)B(k)^{-1}\in Z$. On it, $\diamond$ is an abelian affine operation with the restrictions $A|_Z, B|_Z$. By Lemma 6 these are the identity, so $\alpha$ and $\beta$ vanish on $Z$. _Lean: `abelian_twists_identity`, `center_fixed`._

Now compare $\diamond$ with $x\diamond_0 y = xy^{-1}k$. This is right division for the product $x\circ y = xk^{-1}y$, so it satisfies E48217520. Evaluate the law's right side node by node, tracking each value's central error relative to $\diamond_0$. A node whose inputs carry errors $p$ and $q$ outputs error $p - q + \alpha(\text{left input}) - \beta(\text{right input})$. Because $\alpha$ and $\beta$ vanish on $Z$, these errors may be evaluated at the unperturbed $\diamond_0$ values. In additive notation the total error is

$$(\alpha + 3\beta)(x) + (3\alpha - 4\beta)(y) - (\alpha + \beta)(z) - 3\alpha(k) + 2\beta(k).$$

_Lean: `frozenTerm_lift`, `totalError`._ The law makes this zero for all $x, y, z$. Subtracting its value at $(1,1,1)$ gives $\alpha + 3\beta = 0$, $3\alpha - 4\beta = 0$ and $\alpha + \beta = 0$. So $\beta = -\alpha$, $2\alpha = 0$ and $7\alpha = 0$, hence $\alpha = \beta = 0$ and $A = B = 1$. ∎ _Lean: `candidate_error_zero`, `deviations_zero`, `same_of_quotient_same`._

### 4e. Putting it together

Start with the normal form on $G$. By 4a, $\bar A = \mathrm{Ad}_{\bar a}$ and $\bar B = \mathrm{Ad}_{\bar b}$ on $\bar G$, and the operation descends to $\bar G$. By Lemma 5 applied to $H = \bar G$, these induce the same automorphism of $\bar G/Z(\bar G)$. By Lemma 7 applied to $\bar G$, $\bar A = \bar B$. By Lemma 7 applied to $G$, $A = B$, in fact $A = B = 1$. So every square equals $k$, and Lemma 4 gives the Higman–Neumann law. ∎ _Lean: `candidate_twists_equal`, `reference_of_group_isotope`, `reference_of_bijective`, `reference_of_finite`._

## 5. The converse

Assume E42323216 and fix $y$, with $e = y\diamond y$. The law gives that rows are onto and that $L_e$ is one-to-one, from which every square equals $e$ and $a\diamond e = a$. From these one derives $(a\diamond c)\diamond(b\diamond c) = a\diamond b$. With $p = P(y,z)$ this gives $(e\diamond y)\diamond p = z\diamond y$. Substituting $p$ into the Higman–Neumann law yields E48217520. The Lean proof uses no axioms. ∎ _Lean: `Equation42323216_implies_Equation48217520`._

## How this was checked

The theorems are stated with the project's own `Magma` class and `equation` definitions. The project's numbering script maps both laws to their equation numbers ([output](verification/logs/equation-id-both-laws.txt)). Strict compilation, Lean's kernel re-check and the axiom audit pass on two machines. The independent Lean4Lean checker passed on the current version of the patch on the owner's laptop, and on an earlier version on the cloud machine used by the AI agents. Both kernels re-check the declarations of the new files and of the edited equation file; Mathlib and the rest of ETP are taken as already checked. The axioms used are `propext`, `Classical.choice` and `Quot.sound`, and the converse uses none. [Verification record](verification/README.md) · [Statement check](verification/STATEMENT-CHECK.md)

_This note was written by Anthropic's Claude from the Lean proof, which AI agents (OpenAI Codex) found and formalized under the author's direction. The prose is a guide to the Lean code and omits some routine identities; the kernel checks the cited Lean declarations, not the prose. See [PROVENANCE.md](PROVENANCE.md)._

## Reading the Lean code

The Lean files use a few internal names:

| Lean name | Meaning |
| --- | --- |
| `OpenHN.candidate op` | E48217520 for the operation `op`, quantified over all $x, y, z$ (in `Target.lean`) |
| `OpenHN.reference op` | E42323216 for `op` (in `Target.lean`) |
| `OpenHN.Goal` | the implication from `candidate` to `reference` on every magma, finite or not (in `Target.lean`). It states the original open question. It is **not** proved here: it appears only in a restatement in `Algebra.lean`, and McNeil's reported infinite models (see "The result") would make it false. |
| `twisted A B k` | the operation $x\diamond y = A(x)B(y)^{-1}k$ (in `Twisted.lean`) |
| `quotientCenterAut A` | the automorphism of $G/Z(G)$ induced by $A$ (in `CenterDefs.lean`) |

The root file proves `candidate_iff` and `reference_iff`, which identify these predicates with ETP's `Equation48217520` and `Equation42323216` by definitional equality.

Suggested reading order, in the order of this note:

| Step | File |
| --- | --- |
| Statement | [`Target.lean`](lean/HigmanNeumann48217520/Target.lean), [`HigmanNeumann48217520.lean`](lean/HigmanNeumann48217520.lean) |
| §1 Translations | [`Algebra.lean`](lean/HigmanNeumann48217520/Algebra.lean), [`InfiniteElementary.lean`](lean/HigmanNeumann48217520/InfiniteElementary.lean), [`FiniteRows.lean`](lean/HigmanNeumann48217520/FiniteRows.lean), [`Isotope.lean`](lean/HigmanNeumann48217520/Isotope.lean) |
| §2 Group | [`IsotopeFunctions.lean`](lean/HigmanNeumann48217520/IsotopeFunctions.lean) |
| §3 Normal form | [`Twisted.lean`](lean/HigmanNeumann48217520/Twisted.lean), [`GroupForm.lean`](lean/HigmanNeumann48217520/GroupForm.lean) |
| §4 Central quotients | [`CenterDefs.lean`](lean/HigmanNeumann48217520/CenterDefs.lean), [`OuterGroup.lean`](lean/HigmanNeumann48217520/OuterGroup.lean), [`InnerGroup.lean`](lean/HigmanNeumann48217520/InnerGroup.lean) |
| §4c Abelian case | [`AbelianElimination.lean`](lean/HigmanNeumann48217520/AbelianElimination.lean), [`AbelianEndomorphisms.lean`](lean/HigmanNeumann48217520/AbelianEndomorphisms.lean) |
| §4d Lift | [`CenterLift.lean`](lean/HigmanNeumann48217520/CenterLift.lean) |
| §4e Assembly | [`AllFinite.lean`](lean/HigmanNeumann48217520/AllFinite.lean) |
| §5 Converse | [`Reverse.lean`](lean/HigmanNeumann48217520/Reverse.lean) |

`AuditPolicy.lean` defines a small command, `auditProof`, that prints the axioms each declaration uses and fails on anything beyond the three standard ones.

## References

- [HN52] G. Higman and B. H. Neumann, *Groups as groupoids with one law*, Publ. Math. Debrecen 2 (1952), 215–221. [doi](https://doi.org/10.5486/pmd.1952.2.3-4.10)
- [ETP] M. Bolan et al. (Equational Theories Project contributors), *The Equational Theories Project: Advancing Collaborative Mathematical Research at Scale*, arXiv:2512.07087 (2025), §10. [arXiv](https://arxiv.org/abs/2512.07087) · [data](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/Higman-Neumann.json)
