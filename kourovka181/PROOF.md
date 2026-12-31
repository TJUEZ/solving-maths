# Kourovka 18.1 — review of Amiri's proof, what survives, and the remaining gap

Research notes, 2026-12-31 (research sub-agent). Sources: Amiri, arXiv:2002.11455v18 (TeX file
`amiri_2002.11455v_last.tex`; its title "On a bijection between a finite group and cyclic group" matches the title of
the JPAA 228 (2024) 107632 paper; we could not access the JPAA text itself); Ladisch, MO 107395; coordinator notes
`HINTS_coordinator.md`. All line numbers below refer to `amiri_2002.11455v_last.tex`.

Throughout: $G$ is a finite group, $n=|G|$, $C_n$ is cyclic of order $n$, $C_d\le C_n$ is its subgroup of order $d$.
For a set $\pi$ of primes, $x_\pi$ and $x_{\pi'}$ are the $\pi$-part and $\pi'$-part of $x$ (commuting powers of $x$
with $x=x_\pi x_{\pi'}$). $G\preceq H$ means: there is a bijection $f:G\to H$ with $o(x)\mid o(f(x))$ for all $x$.
For an up-set $U$ and a down-set $L$ of the divisor lattice $(\mathrm{Div}(n),\mid)$ put
$A_G(U)=\#\{x\in G: o(x)\in U\}$ and $N_G(L)=\#\{x\in G:o(x)\in L\}$.

---------------------------------------------------------------------------------------------------------------------

## (a) Verdict

**Amiri's proof is not correct, and the gap is not a local one.** Both main intermediate theorems of Section 2 are
**false as stated**, with small counterexamples. Lemma `jai` (ii), which is the tool used everywhere to "move cosets",
is also false.

| statement (lines) | status | smallest counterexample found |
|---|---|---|
| Prop. `dis` (i)–(v) (155–220) | true (proofs of (iii), (iv) wrong but repairable) | — (3009 cases checked) |
| Remark (221–227) | true | — |
| Lemma `ja` (230–274) | true (typos) | — |
| Remark (276–284) | true | — |
| Lemma `jai` (i) (290–293) | statement true; the proof's map $f(xh)=yh$ and its claim $o(xh)=\mathrm{lcm}(o(x),o(h))$ (line 307) are wrong (fix: canonical representative) | $C_6$: $o(g\cdot g^2)=2$ |
| Lemma `jai` (ii) (295–297) | **false**; no bijection whatsoever satisfies it in the example | $C_{18}$, $d=6$, $p=2$ |
| Theorem `main3341` (324–330) | **false** | $SL(2,3)$, $p=2$, $B=B_2=\{-1\}$, $d=3$ |
| Theorem `main33` (430–441) | **false** (conditions (2),(3) cannot hold) | $A_4$, $d=6=\exp A_4$; also $A_5$, $d=30$ |
| Corollary (569–581) = the main result | proof invalid: it is `main33` with $d=\exp G$, false for $A_4$, $A_5$, … | — |

The same counterexamples refute the versions in arXiv v17 (there `main3341` has $B=B_{p^\alpha}$; $B_2=\{-1\}$ in
$SL(2,3)$, so nothing changes; `main33` is word-for-word the same). arXiv v1 (2020) is a different, naive argument
("choose nested subsets $A_{i,j}$ of $L_d(G)$ of the right sizes", "Clearly, we may assume…"), which cannot work by the
counter-model in `HINTS_coordinator.md`.

The statement of Kourovka 18.1 itself is very probably **true**. It holds in every group we tested: 72 groups with full
Cayley tables, plus 69 larger permutation groups up to $A_{10}$ and $A_5\wr C_3$ (section (d)). Groups with trivial
Fitting subgroup have a lot of slack: in every case where we enumerated all up-sets, the only tight one is the trivial
one, $\mathrm{Div}(n)\setminus\{1\}$. But we have **no complete proof**. What we can prove is collected in (b). It
covers solvable groups (Ladisch) and groups in which every element has prime-power order, and it gives reductions that
pin down a minimal counterexample. It does not cover simple groups such as $PSL(2,11)$, $A_7$, $M_{11}$.

Precedent check: the Kourovka Notebook (arXiv:1401.0300v52, 14 Dec 2026) lists 18.1 as solved, citing Amiri. Papers
citing Amiri (Cameron–Dey EJC 2025, Tărnăuceanu arXiv:2504.01682, Lazorec arXiv:2610.24950, …) use the theorem as a
black box. We found no published discussion of these errors (arXiv search plus the list of citing papers): **no
precedent found** for the refutation. (We did not contact anyone; the rules forbid it.)

---------------------------------------------------------------------------------------------------------------------

## Line-by-line review of Amiri, Section 2

### Notation (lines 107–108)
$Sol(B,d,G)=\{x\in G: x^m\in B^G \text{ for some } m\mid d\}$, $B_d=\{x\in G:o(x)=d\}$, $[x]$ = generators of
$\langle x\rangle$. For a subgroup $H$, $Sol(B,d,H)$ must be read with $B^H$ (the paper writes $B^G$).

**Lemma 0 (used implicitly everywhere; true).** If $B$ is a union of $G$-classes of elements of order $t$ and
$\gcd(t,d)=1$, put $\pi=\pi(t)$. Then $Sol(B,d,G)=\{x: x_\pi\in B,\ x_{\pi'}^d=1\}$.
*Proof.* Let $x^m\in B$ with $m\mid d$; $m$ is a $\pi'$-number. Comparing $\pi$-parts in
$t=o(x^m)=o(x)/\gcd(o(x),m)$ gives $o(x_\pi)=t$ and $o(x_{\pi'})\mid m\mid d$. Then
$x^m=x_\pi^m x_{\pi'}^m=x_\pi^m$, and since $\gcd(m,t)=1$, $x^m$ is a generator of $\langle x_\pi\rangle$. So
$x_\pi\in B$, because $B$ is closed under conjugation and under taking generators (true for $B_d$ and for $[a]^G$, the
only cases used). Conversely, if $x_\pi\in B$ and $x_{\pi'}^d=1$, take $m=o(x_{\pi'})$. $\square$
(Without $\gcd(t,d)=1$ the set is larger: it also contains elements of higher $p$-power order. In the paper all
$Sol(B_{q^k},\lambda,G)$ have $\gcd(q,\lambda)=1$, so Lemma 0 applies. The computer confirms literal = structural
definition in all 3009 tested cases.)

### Proposition `dis` (155–220)
Setting: $d,t\mid |G|$, $\gcd(t,d)=1$, $a\in B_t$, $S_a=\{ba: b\in C_G(a), b^d=1\}$,
$D_a=Sol(1,d,C_G(a)/\langle a\rangle)$.
* (i) $a_1\ne a_2\Rightarrow S_{a_1}\cap S_{a_2}=\emptyset$. **True** (the $\pi(t)$-part of $ba$ is $a$). The proof at
  176–181 is acceptable.
* (ii) $ba\mapsto b\langle a\rangle$ is a bijection $S_a\to D_a$, and $o(ba)=t\cdot o(b\langle a\rangle)$. **True.**
  Surjectivity ("Clearly", line 184) needs an argument. Given $c\langle a\rangle\in D_a$, put $b=c_{\pi'}$. Then
  $c_\pi\in\langle c^d\rangle\subseteq\langle a\rangle$, because $c_\pi$ has order prime to $d$ and
  $c^d\in\langle a\rangle$. So $c\langle a\rangle=b\langle a\rangle$ and $b^d=1$.
* (iii) For every $H\le G$, $Sol([a_1],d,H)$ and $Sol([a_2],d,H)$ are equal or disjoint. **True**: they are equal iff
  $\langle a_1\rangle,\langle a_2\rangle$ are $H$-conjugate. The proof (189–191) concludes "$a_1=a_2$", which is
  false. The correct conclusion is that the $\pi(t)$-parts are $H$-conjugate generators.
* (iv) **True**. The proof (193) wrongly invokes (v). The right reason is
  $Sol([a],d,C_G(a))=\bigsqcup_{a'\in[a]}S_{a'}$, which depends only on $\langle a\rangle$; then use (i).
* (v) $\mathrm{lcm}(\varphi(t),d)\mid |Sol([a],d,G)|$. **True.** Proof (repaired):
  $|Sol([a],d,G)|=|[a]^G|\cdot|S_a|$. Here $|[a]^G|=|G:N_G(\langle a\rangle)|\varphi(t)$ is a multiple of $\varphi(t)$
  and of $|a^G|$. Next, $|S_a|=|D_a|$ is a multiple of $k=\gcd(d,|C_G(a)|)$ by Frobenius in $C_G(a)/\langle a\rangle$.
  Finally $d/k$ divides $|G:C_G(a)|=|a^G|$. Typos: line 200 reads "$x^d=(a^i)^g$" for $x^m$, and line 201 uses "$x^t$"
  for the $\pi(t)'$-part of $x$.

### Remark (221–227)
True ($Sol(h^3,3,C_{15})=\{h,h^3,h^6,h^{11}\}$). The last sentence mentions an undefined "$Q$".

### Lemma `ja` (230–274)
Statement: $d\mid\exp G$, $p\mid d$ prime, $p^\alpha=d_p$. Suppose $Y\subseteq C_n$ has $|Y|=|Sol(1,d/p,G)|$, and for
all $y\in Y$, $x\notin Y$: $o(yC_{d/p})_p\le o(xC_{d/p})_p$. Then
$|Sol(1,d,G)\setminus Sol(1,d/p,G)|\le\#\{x\in C_n\setminus Y: p^\alpha\mid o(x)\}$. **True.** Minimality of $p$ is
not needed. Proof OK with typos: line 252 "$z\in C_{d/p}\setminus Y$" should be
"$z\in C_{n_{p'}p^{\alpha-1}}\setminus Y$"; line 269 "$n_{p'}(n_p\cdot-p^{\alpha-1})$" should be
$n_{p'}(n_p-p^{\alpha-1})$.

### Remark (276–284)
True: $Sol(1,d,G)\setminus\{1\}$ is partitioned by (smallest prime $q$ of $o(x)$, $\nu_q(o(x))$), i.e. into the sets
$Sol(B_{q^k},d^{>q},G)$, where $d^{>q}$ is the part of $d$ made of primes $>q$.

### Lemma `jai` (286–321)
Setting: $d\mid n$, $p\mid d$, $x,y\in C_n$ with $d_p\mid\gcd(o(x),o(y))$.
* (i) There is a bijection $f:xC_{d/p}\to yC_{d/p}$ with $\mathrm{lcm}(d_p,o(h))\mid o(f(xh))$. **True**, but not with
  the proof's map. Line 307 claims $o(xh)=\mathrm{lcm}(o(x),o(h))$, which is false: in $C_6=\langle g\rangle$,
  $o(g\cdot g^2)=2$. The map $f(xh)=yh$ of line 312 can fail: $n=d=6$, $p=2$, $y=g$, $h=g^2$ gives $o(yh)=2$.
  *Correct construction:* choose $y'\in yC_{d/p}$ whose $r$-component, for each prime $r$, is either $1$ or lies outside
  $C_{(d/p)_r}$ ("canonical representative"), and put $f(xh)=y'h$. In a cyclic $r$-group,
  $o(u)>o(v)\Rightarrow o(uv)=o(u)$, so $o(y'h)_r\ge o(h)_r$ for every $r$, and $o(y'h)_p=o(y)_p\ge d_p$.
* (ii) "If $\beta:T\to xC_{d/p}$ is a bijection with $o(t)\mid o(\beta(t)^{o(\beta(t)C_d)})$, then
  $o(t)\mid o(f\beta(t)^{o(f\beta(t)C_d)})$." Note $o(z^{o(zC_d)})=\gcd(o(z),d)$. **False.** Take $n=18$, $d=6$, $p=2$,
  $x=g$ (order 18), $y=g^9$ (order 2). Then $xC_3=\{g,g^7,g^{13}\}$ (orders 18,18,18) and $yC_3=\{g^3,g^9,g^{15}\}$
  (orders 6,2,6). Let $T$ be three elements of order 6 (e.g. in $C_3\times C_6$); the hypothesis holds since
  $\gcd(18,6)=6$. Every bijection $xC_3\to yC_3$ sends some $\beta(t)$ to $g^9$, and $\gcd(2,6)=2$ is not divisible by
  $o(t)=6$. Moving a "big" coset (whose representative has a component outside $C_{d_r}$) onto a "small" one loses
  order. (`certificates.py`, part 1.)
* (iii) trivial.

Every later "by Lemma `jai` we may replace $xC_\ast$ with $yC_\ast$" (lines 356–358, 380, 385, 412, 450–465, 483,
557, 562, and the fragments after `\end{document}`) needs (ii) or a regrouping of cosets. These steps are unjustified,
and the next two counterexamples show they cannot be repaired.

### Theorem `main3341` (324–418) — false
Statement: $d\mid\exp G$, all primes of $d$ larger than the prime $p$, $\emptyset\ne B\subseteq B_{p^\alpha}$ closed
under $[\cdot]$. Claim: there are a subset $X$ of a transversal of $C_d$ in $C_n$ and a bijection
$f:Sol(B,d,G)\to XC_d$ with $o(z)\mid o(f(z))$. (Here $o(f(z)^{o(f(z)C_{dp^\alpha})})=\gcd(o(f(z)),dp^\alpha)$ and
$o(z)\mid dp^\alpha$, so this is just $o(z)\mid o(f(z))$.)

**Counterexample:** $G=SL(2,3)$, $n=24$, $p=2$, $B=B_2=\{-1\}$, $d=3$. $Sol(B,3,G)=\{-1\}\cup\{-w: o(w)=3\}$ has 9
elements: one of order 2, eight of order 6. A union of three cosets of $C_3$ in $C_{24}=C_8\times C_3$ consisting of
even-order elements has the form $\{u\}\times C_3$ three times, with $u\in C_8\setminus 1$. It contains only $6$
elements of order divisible by 3, but 8 are needed. Computer search over all such unions gives max 6
(`certificates.py`, part 2).
In total, 49 of 890 tested instances fail, in 19 groups (`logs/run_m3341.out`): $SL(2,3)$, $GL(2,3)$,
$SL(2,3)\times C_5$, $AGL(1,7)_3\times C_2$, $SL(2,5)$, $SL(2,5)\times C_3$, $SL(2,5)\times C_7$, $SL(2,7)$, $SL(2,9)$,
$A_5\times C_k$ ($k=2,3,4,6$), $A_5\times C_2\times C_2$, $A_5\times S_3$, $S_5\times C_3$, and $PSL(2,7)\times C_k$
($k=2,3,5$). In 47 of the 49 instances $B$ consists of central elements (Case 2 of the proof). The other two are in
$A_5\times S_3$, with $B$ the class of $(1,(12))$ ($d=5$) or of $(1,(123))$ ($d=5$); there $C_G(a)\supseteq A_5$.
**Where the proof breaks:** Case 2 ($a$ central; in the example $a=-1$), line 386: "since $d\mid|Sol([a],d,G)|$, we
may assume $(Y\cup T)C_m=HC_d$". Divisibility of the size does not allow regrouping into $C_d$-cosets while keeping
the order condition. The same regrouping happens in Case 1 (lines 352–358) and in the step $t>1$ (407–414) via Lemma
`jai`. (Minor, line 349: the induction is applied to $C_G(a^g)$ with $\bar d=\gcd(|C_G(a)|,d)$, which need not divide
$\exp C_G(a)$.)

### Theorem `main33` (430–565) — false
Reading of the notation: $\lambda_i(\cdot)$ is the part made of primes larger than $q_i$. Line 427 defines it via the
primes $\rho_i$ of $n$; for the counterexamples below both readings agree. The G-layers are
$L^G_{q,k}(d)=Sol(B_{q^k},d^{>q},G)$ ($q\mid d$, $1\le k\le\nu_q(d)$). The C-layers are
$L^C_{q,k}=C_{n^{>q}}(C_{q^k}\setminus C_{q^{k-1}})$ (elements of $C_n$ whose smallest prime is $q$, with exponent
$k$), of size $\varphi(q^k)n^{>q}$. The theorem claims a bijection $f:Sol(1,d,G)\to C_n$ (into; onto when
$d=\exp G$) mapping $L^G_{q,k}(d)$ onto a union of $C_{d^{>q}}$-cosets, with divisibility, such that
(2) $|L^G_{q,k}|\ge|L^C_{q,k}|\Rightarrow L^C_{q,k}\subseteq f(L^G_{q,k})$ and
(3) $|L^G_{q,k}|\le|L^C_{q,k}|\Rightarrow f(L^G_{q,k})\subseteq L^C_{q,k}$.

**Counterexample:** $G=A_4$, $d=6=\exp A_4$, $n=12$.
$|L^G_{2,1}|=3=|L^C_{2,1}|$ (involutions vs. elements of order 2, 6), so the involutions fill $\{$orders $2,6,6\}$.
$|L^G_{3,1}|=8\ge|L^C_{3,1}|=2$, so the 8 elements of order 3 need 8 images of order divisible by 3 outside
$\{0\}\cup L^C_{2,1}$. Only the 6 elements of orders 3 and 12 exist (`certificates.py`, part 3).
Same for $A_5$, $d=30$: 44 elements of orders 3, 5 must go into 44 slots, two of which have order 4. The necessary
condition (cosets ignored) also fails for $SL(2,3)$ ($d=12$), $PSL(2,7)$ ($d=84$), $PSL(2,8)$, $A_5\times C_k$,
$A_4\times C_5$, $AGL(1,8)$, … (`logs/amiri_checks_m33.log`).
**Where the proof breaks:** the conditions (2),(3) are kept in the induction (claim at 466–547 uses them, e.g. line
504) and are "re-established" in the last paragraph (561–562) by moving cosets with Lemma `jai`. That is impossible when
the target layer is occupied, as in $A_4$.

### Corollary (569–581)
It is `main33` with $d=\exp G$, so the proof of the main result is invalid. Lines 715–749 are text after
`\end{document}` (old fragments, ignored by LaTeX).

---------------------------------------------------------------------------------------------------------------------

## (b) What is proved (clean, complete proofs) and the remaining gap

### B1. Hall reformulation
$G\preceq C_n$ iff $A_G(U)\le A_C(U):=\sum_{e\in U}\varphi(e)$ for every up-set $U$, iff $N_G(L)\ge N_C(L)$ for every
down-set $L$. *Proof.* Use Hall's theorem with $t(x)=\{y:o(x)\mid o(y)\}$. For $S\subseteq G$ the neighbourhood is
$\{y:o(y)\in{\uparrow}o(S)\}$, and $S\subseteq\{x:o(x)\in{\uparrow}o(S)\}$. An injection between sets of equal size
is a bijection. $\square$
The same argument gives, for any two finite multisets of positive integers, "there is an injection with divisibility
iff every up-set has at most as many elements on the left".

### B2. Cyclic facts
* (P1) If $h\mid m$, then $m/h$ disjoint copies of $C_h$ biject onto $C_m$ with $o(c)\mid o(\mathrm{image})$.
  *Proof:* for each coset $\kappa$ of $C_h$, take $u\in\kappa$ whose $r$-component is $1$ when
  $\kappa_r=C_{h_r}$ and lies outside $C_{h_r}$ otherwise, and map $c\mapsto uc$. In a cyclic $r$-group,
  $o(u_r)>o(c_r)$ implies $o(u_rc_r)=o(u_r)$.
* (P2) *Cyclic packing.* If $h_1,\dots,h_r\mid m$ and $\sum h_i\le m$, then $\bigsqcup_i C_{h_i}$ injects into $C_m$
  with divisibility. *Proof:* by B1 it suffices that $\sum_i A_{C_{h_i}}(U)\le A_{C_m}(U)$. By (P1),
  $A_{C_{h_i}}(U)\le (h_i/m)A_{C_m}(U)$; sum over $i$. $\square$
* (P3) $\gcd(a,b)=1\Rightarrow C_a\times C_b\cong C_{ab}$ and $o((u,v))=o(u)o(v)$.

### B3. Frobenius alone: prime-power up-sets, and groups whose element orders are all prime powers
**Proposition 1.** If an up-set $U$ is generated by prime powers, then $A_G(U)\le A_C(U)$.
*Proof.* $U=\{e:\exists p\in S,\ p^{j_p}\mid e\}$. Its complement is the principal down-set $\mathrm{Div}(m)$ with
$m=\prod_{p\in S}p^{j_p-1}\prod_{p\notin S}n_p$. Frobenius gives $N_G(\mathrm{Div}(m))\ge m=N_C(\mathrm{Div}(m))$. $\square$

**Lemma 2 (spectrum reduction).** Let $U^\ast={\uparrow}(U\cap\omega(G))$, where $\omega(G)$ is the set of element
orders. Then $A_G(U)=A_G(U^\ast)$ and $A_C(U^\ast)\le A_C(U)$. So only up-sets generated by element orders matter.

**Corollary 3 (CP-groups).** If every element of $G$ has prime-power order, then $G\preceq C_n$. This covers $A_5$,
$A_6$, $PSL(2,7)$, $PSL(2,8)$, $PSL(2,17)$, $PSL(3,4)$, $Sz(8)$, ….
*Proof.* Lemma 2 plus Proposition 1. $\square$

### B4. Ladisch's lifting lemma, the solvable case, and $F(G)=1$
**Proposition 4 (Ladisch).** Let $N\trianglelefteq G$ be a nontrivial elementary abelian $p$-group. If
$G/N\preceq C_{|G/N|}$, then $G\preceq C_{|G|}$.
*Proof.* Let $|N|=p^k$, $k\ge1$, $m=n/p^k$, and identify $C_n/C_{p^k}\cong C_m$.
(a) For $x\in gN$, $x^{o(\bar g)}\in N$ has order $1$ or $p$, so $o(x)\in\{o(\bar g),\,p\,o(\bar g)\}$.
(b) If $p\nmid o(\bar g)$, then $g_{p'}\in gN$ and $o(g_{p'})=o(\bar g)$. (Indeed $\bar g_p=1$ gives $g_p\in N$.)
(c) In $C_n=C_{n_p}\times C_{n_{p'}}$, take a coset $cC_{p^k}$ with image $\bar c$. If $p\nmid o(\bar c)$, the coset is
$C_{p^k}\times\{c_{p'}\}$: exactly one element has order $o(\bar c)$, the rest have order divisible by $p\,o(\bar c)$.
If $p\mid o(\bar c)$, all elements of the coset have order $p^k o(\bar c)$.
Now let $\sigma:G/N\to C_m$ be the given bijection. For each coset, build a bijection $gN\to cC_{p^k}$ with
$\bar c=\sigma(\bar g)$:
* if $p\mid o(\bar c)$, any bijection works, since $o(x)\mid p\,o(\bar g)\mid p^k o(\bar c)$;
* otherwise $p\nmid o(\bar g)$: send $g_{p'}$ to the unique element of order $o(\bar c)$, and the rest arbitrarily.

Glue these bijections over the cosets. $\square$

**Corollary 5.** (i) Every solvable group satisfies 18.1. (A nontrivial solvable group has a nontrivial normal
elementary abelian $p$-subgroup: take $\{a\in A: a^p=1\}$ for the last nontrivial term $A$ of the derived series and
a prime $p\mid|A|$; induct on $|G|$.)
(ii) A minimal counterexample has $O_p(G)=1$ for all $p$, i.e. $F(G)=1$, hence $Z(G)=1$. (Use
$\Omega_1(Z(O_p(G)))$.)

### B5. New reductions: normal Hall subgroups and direct products
**Proposition 6.** Let $1<K<G$ be a normal Hall subgroup, $\pi=\pi(|G:K|)$. If $G/K$ and every subgroup of $K$ satisfy
18.1, then so does $G$. In particular this applies to a normal $p$-complement.
*Proof.* Write $t=o(xK)$.
1. For $x\in G$: $x_{\pi'}\in K$, because its image in the $\pi$-group $G/K$ has $\pi'$-order. So $x_\pi\in xK$.
2. A $\pi$-element $y$ in a coset $gK$ has order exactly $t=o(gK)$: $y^t\in K$ is a $\pi$-element of the
   $\pi'$-group $K$, hence $1$.
3. The map $x\mapsto(x_\pi,x_{\pi'})$ is a bijection from $gK$ onto $\{(y,z): y\in gK$ a $\pi$-element,
   $z\in C_K(y)\}$, and $o(x)=t\cdot o(x_{\pi'})$.
4. By hypothesis $C_K(y)\preceq C_{|C_K(y)|}$, and $\sum_y|C_K(y)|=|K|$. By (P2) there is a bijection
   $\theta_{gK}:gK\to C_{|K|}$ with $o(x_{\pi'})\mid o(\theta_{gK}(x))$.
5. With $\tau:G/K\to C_{|G:K|}$ from 18.1 for $G/K$, the map $f(x)=(\tau(xK),\theta_{xK}(x))\in C_{|G:K|}\times
   C_{|K|}\cong C_n$ is a bijection with $o(x)=o(xK)\,o(x_{\pi'})\mid o(f(x))$. $\square$

**Proposition 7.** If $H$ and $K$ satisfy 18.1, so does $H\times K$. (Use $H\times K\preceq C_h\times C_k$, then
$C_h\times C_k\preceq C_{hk}$ by Corollary 5, and transitivity.)

### B6. A CFSG-free class-size criterion (Lemma Z)
**Lemma Z.** Fix a prime $p$ and put $n'=n_{p'}$. Suppose that for every down-set $M\subseteq\mathrm{Div}(n')$,
$\sum\{|Z|_{p'}: Z$ a class of $p'$-elements, $o(Z)\in M\}\ \ge\ \#\{c\in C_{n'}:o(c)\in M\}$. Then $G$ satisfies 18.1.
*Proof.* For a down-set $L$ let $\ell(e')=\max\{j:p^je'\in L\}$. Grouping elements by their $p'$-part $z$ gives
$N_G(L)=\sum_{z: o(z)\in L_1}\#\{y\in C_G(z): y^{p^{\ell(o(z))}}=1\}$, where $L_1=L\cap\mathrm{Div}(n')$. By
Frobenius each term is at least $\min(p^\ell,|C_G(z)|_p)$. Summed over a class $Z$, the contribution is at least
$p^{\ell}|Z|_{p'}$, because $|Z|_p=n_p/|C_G(z)|_p$. Abel summation over the down-sets $\{\ell\ge k\}$ finishes the
proof. $\square$
It holds for 42 of our 72 groups (for some prime), but for no non-solvable group in the list except
$A_5\times C_7$, $SL(2,5)\times C_7$, $PSL(2,7)\times C_5$, with $p$ the prime of the cyclic factor. There Lemma Z
just restates 18.1 for the non-solvable factor (`logs/explore2.log`).

### B7. The remaining gap, stated precisely
A counterexample $G$ of minimal order would have all of the following properties:
* every proper subgroup and every proper quotient satisfies 18.1;
* $F(G)=Z(G)=1$ (B4);
* no nontrivial proper normal Hall subgroup, in particular no normal $p$-complement for any $p$ (B5);
* $G$ is not a direct product of nontrivial groups;
* $G$ has an element whose order has two distinct prime factors (B3);
* every violating up-set is generated by element orders of $G$, at least one of which is not a prime power;
* Lemma Z fails for every prime.

Every such $G$ is non-solvable. Many groups have all these properties except minimality, for example $PSL(2,11)$,
$PGL(2,11)$, $PSL(2,13)$, $S_6$, $A_7$ (checked, including the failure of Lemma Z). They satisfy 18.1 by computer,
but we know no argument for them.

**Why the obvious inductions fail (diagnosis, with data).** Fix $p$ and split $N_G(L)$ by $p$-parts $y$: the term for
$y=1$ is $N_G(L_1)$, the other terms are counts of $p'$-elements of $C_G(y)$.
* Bounding every term with $y\ne1$ by 18.1 for $C_G(y)$ (sharp class terms $|Y|\cdot\Phi_{|C_G(y)|_{p'}}$), and the
  $y=1$ term by its inductive lower bound $\Phi_{n'}(L_1)$, fails for every non-solvable group and every $p$
  (`logs/explore4.log`). The only exceptions are the three products $H\times C_r$ above with $p=r$, where the
  criterion reduces to 18.1 for $H$. This sharpens the coordinator's $A_5$, $p=5$ observation.
* Keeping instead the **exact** value of $N_G(L_1)$ (the $p'$-elements of $G$) makes the inequality hold for every one
  of the 72 groups, for some $p$ (usually for all $p$) (`logs/explore3.log`).
* The analogous bound with the exact number of $p$-elements (grouping by $p'$-parts, otherwise Frobenius) fails for
  all non-solvable groups, with the same three exceptions.

So the missing ingredient is a lower bound for the number of $p'$-elements of $G$ with orders in a down-set that
captures the surplus over $C_{n'}$. Frobenius only gives the multiple $k\cdot n'$ of the total. We could not find such
a bound.

**18.1 has Frobenius-conjecture-type content.** Apply the up-set ${\uparrow}(pq)$ ($p\ne q$). 18.1 implies
$s(n_{p'})+s(n_{q'})-s(n_{pq'})\ge n_{p'}+n_{q'}-n_{pq'}$, where $s(m)=\#\{x:x^m=1\}$. In particular: *if
$s(n_{p'})=n_{p'}$ and $s(n_{q'})=n_{q'}$, then $s(n_{\{p,q\}'})=n_{\{p,q\}'}$.* This follows at once from the
Frobenius conjecture (Iiyori–Yamaki 1991, proved with CFSG: the $p'$-elements and the $q'$-elements then form normal
subgroups $K,L$, and $|K\cap L|=n_{pq'}$). We found no elementary proof. This suggests that a proof of 18.1 from
Frobenius' theorem and counting alone, as Amiri attempts, would need a genuinely new idea.

**Empirical facts that may guide a future proof** (all hold in every group tested, none proved):
* $G\preceq\prod_p\mathrm{Syl}_p(G)$, the direct product of the Sylow subgroups of $G$;
* $\#\{x:o(x)_p\le p^j\}\ \ge\ n_{p'}\cdot\#\{y\in P:o(y)\le p^j\}$ for $P\in\mathrm{Syl}_p(G)$, often with
  equality;
* for the groups with $F(G)=1$ where all up-sets were enumerated ($A_5$, $S_5$, $A_6$, $PSL(2,q)$ for
  $q=7,8,9,11,13$, $PGL(2,7)$), the only tight up-set is $\mathrm{Div}(n)\setminus\{1\}$ (`logs/explore1.log`).

---------------------------------------------------------------------------------------------------------------------

## (c) Lean formalization: what is feasible now, with rough sizes

**The general theorem cannot be formalized from Amiri's paper.** There is no known correct proof to follow. What can be
formalized now are the partial results of (b). They give a sorry-free proof of 18.1 for solvable groups and for
CP-groups, and reusable infrastructure for any future proof.

| # | lemma | Mathlib / status | est. Lean lines |
|---|---|---|---|
| L1 | Hall reformulation (B1): bijection ⇔ up-set (or down-set) inequality; also the multiset version | `Finset.all_card_le_biUnion_card_iff_exists_injective`; cardinality ⇒ bijective | 200–300 |
| L2 | order statistics of a cyclic group: $\#\{y: o(y)\mid m\}=\gcd(m,n)$, $\#\{o(y)=d\}=\varphi(d)$ | `IsCyclic.card_orderOf_eq_totient` (or `ZMod`) | 100–150 |
| L3 | Frobenius' theorem | other agent | — |
| L4 | Proposition 1 + Lemma 2 + Corollary 3 (CP-groups) | needs L1–L3 | 250–400 |
| L5 | $\pi$-part decomposition $x=x_\pi x_{\pi'}$ (CRT on exponents), $o(x)=o(x_\pi)o(x_{\pi'})$, uniqueness for commuting coprime pairs | `Commute.orderOf_mul_eq_mul_orderOf_of_coprime`, `Nat.chineseRemainder` | 200–300 |
| L6 | (P1)+(P2) cyclic packing | L1, L2 | 250–400 |
| L7 | Ladisch lifting (Prop. 4): orders in $gN$, orders in cosets of $C_{p^k}$ in $C_n$, gluing bijections over cosets | `QuotientGroup`, `Equiv.sigmaFiberEquiv`-style gluing | 600–1000 |
| L8 | nontrivial solvable ⇒ normal elementary abelian $p$-subgroup ≠ 1 | `derivedSeries`, `IsSolvable`, Cauchy | 200–350 |
| L9 | solvable case (strong induction on card) | L7, L8 | 100–200 |
| L10 | normal Hall reduction (Prop. 6) and direct products (Prop. 7) | L5, L6, L9 | 400–700 |

Total for L1–L10: about 2,500–4,000 lines. The minimal-counterexample reductions (B4 ii, B5) are only useful once
someone supplies an argument for the remaining non-solvable groups.

---------------------------------------------------------------------------------------------------------------------

## (d) Computational checks

Machine: server 186, python3 + numpy + networkx (sympy was not needed), `nice`, at most 2 processes at a time. Scripts
in `D:/mathwork/r1231b/k181/` (copies in `/data/workspace/wzx/r1231b/math18/`); logs in `k181/logs/`.

* `fglib.py`: group toolkit (BFS closure + full Cayley table; orders, classes, centralizers; constructions of
  $S_n$, $A_n$, $D_{2m}$, $Dic_m$, $SL/GL/PSL/PGL(2,q)$ for $q$ prime or $q\in\{4,8,9,16,25,27,32,49\}$, affine groups
  $AGL(1,q)_k$, cyclic semidirect products, direct products). `groups_list.py`: the 72 test groups (orders up to
  2520). They include 31 non-solvable groups, e.g. $A_5\times C_k$ ($k\le7$), $S_5$, $SL(2,5)\times C_{3,7}$,
  $PSL(2,q)$ for $q=7,8,9,11,13,17$, $PGL(2,7)$, $PGL(2,9)$, $PGL(2,11)$, $SL(2,7)$, $SL(2,9)$, $A_6$, $S_6$, $A_7$, and
  groups with three or four prime divisors.
* `amiri_checks.py` (`hall` on all 72 groups; `dis`, `m3341`, `m33` on the 69 groups of order at most 1100):
  * `hall`: the 18.1 Hall condition (max-flow) holds for all 72 groups.
  * `dis`: Prop. `dis`(v), 3009 cases (all $a$, all $d\mid n$ coprime to $o(a)$), **0 failures**, literal =
    structural $Sol$.
  * `m3341`: Theorem `main3341`, exact feasibility search over coset types: **49 failures in 890 cases**
    (`logs/run_m3341.out`).
  * `m33`: necessary condition for Theorem `main33`: **fails** for $A_4$, $SL(2,3)$, $AGL(1,8)$, $A_4\times C_{5,7}$,
    $A_5$, $A_5\times C_{3,5,7}$, $SL(2,5)$, $PSL(2,7)$, $PSL(2,8)$, … (`logs/amiri_checks_m33.log`).
* `certificates.py` (pure Python, runs on Windows): independent checks of the three counterexamples (Lemma `jai`(ii),
  `main3341` for $SL(2,3)$, `main33` for $A_4$).
* `bigcheck.py`: 18.1 Hall condition from element orders only (BFS + cycle types) for 69 larger groups. These are
  $M_{11}$, $M_{12}$, $A_8$, $S_8$, $A_9$, $A_{10}$, $S_6$, $S_7$, $PSL(3,3)$, $PSL(3,4)$, $PGL(3,4)$, $PSL(3,5)$,
  $P\Gamma L(2,q)$ for $q=8,9,16,25,27,32,49$, $PSL(2,q)$ and $PGL(2,q)$ for $q=16,\dots,67$, $A_5\wr C_2$, $S_5\wr C_2$,
  $A_5\wr C_3$, $A_5\times A_5$, $A_5\times S_5$, $A_5\times A_6$, $A_5\times PSL(2,7)$. **All satisfy 18.1**
  (`logs/bigcheck.log`).
* `explore1.py`: $G\preceq\prod_p\mathrm{Syl}_p(G)$ and the $p$-marginal inequality (all true); tight up-sets.
  `explore2.py`: Lemma Z. `explore3.py`: exact-identity-fibre criteria (YE/ZE). `explore4.py`: the sharpened
  coordinator criterion (fails for all non-solvable groups).
