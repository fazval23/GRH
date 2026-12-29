# NEXUS-Z I · One-sided energy transfer

**Fernando Zavala Zuloaga and ChatGPT**

> **Historical note.** This note records the argument and the scope of the Lean checks in NEXUS-Z I. [NEXUS-Z II](./mean.md) develops the discrete detector and the Mellin energy argument further.

This note concerns the generalized Riemann hypothesis for Dirichlet L-functions. The main result is an implication from two auxiliary results in the shorter edition of Alpöge’s argument. The proof proceeds without invoking a theorem of nonvanishing in the half-plane. The final section on formalization describes exactly what Lean checked in NEXUS-Z I.

## Statement

Fix a modulus $q\ge1$ and put $Q=18480q$, $\varphi=\varphi(Q)$ and $d_0=Q/2-1$.
Let $d$ be a prime congruent to $d_0$ modulo $Q$. With $\chi_d(n)=(n/d)$, define

$$
\lambda(n)=\Lambda(n)\mathbf1_{n\equiv1\pmod Q}(1-\chi_d(n)),\qquad
b(n)=\varphi\lambda(n)-1,
$$

$$
R(x)=\sum_{n\le x}\lambda(n)(1/n-1/x)-\log x/\varphi-c.
$$

The sum includes prime powers. The constant $c$ is the one in `New.primeRemainder`. It cancels the polar part at 1. We hold $Q,d$ fixed as the scale tends to infinity.

For $w\in C_c^2((0,\infty))$ supported in $[1/2,2]$ with $w\ne0$, write

$$
f_u(t)=t^{-1/2-iu}w(t),\qquad
F(P,u)=P^{-1/2}\sum_{n\ge1}b(n)f_u(n/P),\qquad
\mathcal Q(P)=\int_{-1}^1|F(P,u)|^2\,d\nu(u).
$$

One choice is $d\nu=du/(\pi\sqrt{1-u^2})$. The upper bound holds for any probability measure on this interval. To detect a pole we use a measure with full support.

**Theorem.** Suppose $1/2<a<1$ and $R(x)\le x^{a-1}$ for all sufficiently large arguments. Assume that the transform of $R$ admits a meromorphic continuation to the right of $a$, with at most simple poles and nonnegative real residues at real poles. Then for each $a<\alpha<1$ we have

$$
M_\alpha=\int_1^\infty |R(x)|x^{-\alpha}\,dx<\infty,\quad
\mathcal Q(P)=o(P^{2\alpha-1}),\quad
\int_2^\infty \mathcal Q(P)P^{1-2\alpha}\frac{dP}{P}<\infty.
$$

Section 1 gives the continuation and sign conditions in detail. A pole of the detector at $\rho$ with $\beta=\Re\rho>\alpha$ contradicts the last estimate. The conclusion holds for the chosen twist, with no claim of uniformity in the moduli.

## 1. Selecting a twist and computing the residues

Fix a hypothetical zero $\rho$ with real part in the range $1/2<\beta<1$. Choose $1/2<a<\alpha<\beta$. The class $d_0$ is invertible because $Q=2(d_0+1)$ and $d_0$ is odd. Also $d_0\equiv7\pmod8$.

* The selection lemma `New.exists_entireL_quadTwist_ne_zero` gives a single prime $d$ in this class such that, for every character $\psi$ modulo $Q$, the twists $\psi\chi_d$ have no zeros in the region $\Re s\ge a$, $|\Im s|\le|\Im\rho|$. This region contains the relevant real half-line and the candidate zero.
* For this $d$, the inequality `New.eventually_primeRemainder_le_rpow` with $\varepsilon=a-1/2$ supplies the one-sided bound. Its threshold may depend on $Q,d,a$. This is the deep arithmetic input.

For $\Re s>1$, character orthogonality gives

$$
A(s)=\sum_{n\ge1}\frac{\lambda(n)}{n^s}
=\frac1\varphi\sum_{\psi\bmod Q}\left(-\frac{L'}L(s,\psi)+\frac{L'}L(s,\psi\chi_d)\right).
$$

The twists are nonprincipal because $d$ is odd and coprime to $Q$. Indeed, the Chinese remainder theorem gives an integer congruent to 1 modulo $Q$ that is a quadratic nonresidue modulo $d$. If $A(s)=1/(\varphi(s-1))+a_0+O(s-1)$, then $c=a_0-1/\varphi$. Integrating in the region of absolute convergence and using
$\int_n^\infty(1/n-1/x)x^{-s}dx=n^{-s}/(s(s-1))$, we obtain the meromorphic continuation

$$
\Phi(s)=\int_1^\infty R(x)x^{-s}\,dx
=\frac{A(s)}{s(s-1)}-\frac1{\varphi(s-1)^2}-\frac c{s-1}.
$$

The singularity at 1 is removable. Let $m(z)$ and $m_d(z)$ denote the sums of the orders of vanishing in the original and twisted families, respectively. In the open critical strip,

$$
\operatorname{Res}_z\Phi=\frac{m(z)-m_d(z)}{\varphi z(1-z)},\qquad
B(s)=\varphi A(s)-\zeta(s),\qquad
\operatorname{Res}_z B=-m(z)+m_d(z).
$$

In particular, the residue of $\Phi$ is nonnegative on the real interval $(a,1)$. There are no poles for real $s\ge1$, by cancellation at 1 and the Euler product to its right. The argument uses the sign only on the real axis. At $\rho$ the detector has residue $-m(\rho)$.

## 2. From a one-sided bound to absolute integrability

For $x\ge X_0$ define $g(x)=x^{a-1}-R(x)\ge0$. In the initial region of convergence the transform of this tail is

$$
G(s)=\frac{X_0^{a-s}}{s-a}-\Phi(s)+\int_1^{X_0} R(x)x^{-s}\,dx .
$$

The last term is entire. If the abscissa of convergence $\sigma_c$ exceeded $a$, Landau’s lemma for transforms of nonnegative functions would force a singularity at the real point $\sigma_c$. It would be a simple pole with positive residue, since $G(\sigma)\ge0$ for $\sigma>\sigma_c$. Yet its residue would be $-\operatorname{Res}_{\sigma_c}\Phi\le0$. This rules out $\sigma_c>a$. If the transform converges everywhere, the same integrability conclusion follows immediately.

For $\alpha>a$ we have $|R|\le x^{a-1}+g$ on the tail. Both terms are integrable against $x^{-\alpha}$. The integral on the remaining compact interval is finite, so $M_\alpha<\infty$. The strict gap ensures that the majorant is integrable.

**Why the sign matters.** The example $R(x)=-x^{\eta-1}$ with $a<\alpha<\eta<1$ satisfies the one-sided bound and violates integrability. Its transform has residue $-1$ at $\eta$. A one-sided bound alone therefore does not justify squaring the inequality.

**Variant.** With the same sign condition on residues, it suffices to assume $\int_1^\infty R_+(x)x^{-a}dx<\infty$. The transform of $R_-=R_+-R$ is holomorphic except for the poles inherited from $-\Phi$ in $\Re s>a$. Landau’s argument applies directly to $R_-$. This observation plays no role in the code.

## 3. Passing to the discrete sum

For $P\ge2$ put $h(x)=P^{-1/2}f_u(x/P)$ and $Lh=(x^2h')'$. The support and regularity of the window make the boundary terms vanish. Integration by parts gives

$$
\int_n^\infty(1/n-1/x)Lh(x)\,dx=h(n),\qquad
\int_1^\infty\log x\,Lh(x)\,dx=\int_1^\infty h(x)\,dx,\qquad
\int_1^\infty Lh(x)\,dx=0.
$$

The first equality follows by integrating $-h'$ on $[n,\infty)$. The second uses the integral of $-xh'$ on $[1,\infty)$. The sum is locally finite, so we obtain the exact identity

$$
F(P,u)=\varphi\int_1^\infty R(x)Lh(x)\,dx+\Delta(P,u),\qquad
\Delta(P,u)=\int_1^\infty h(x)\,dx-\sum_{n\ge1}h(n).
$$

Comparing the value at each integer with the integral over the next unit interval gives $|\Delta|\le\int_1^\infty|h'|\le P^{-1/2}\sup_{|u|\le1}\|f'_u\|_1$. This correction need not vanish.

For $t=x/P$ we have

$$
Lh=x^{-1/2}e^{-iu\log t}\left[t^2 w''(t)+(1-2iu)t w'(t)-(1/4+u^2)w(t)\right].
$$

Hence $|Lh|\le C_wP^{-1/2}\mathbf1_{[P/2,2P]}(x)$. Let $T(P)=\int_{P/2}^{2P}|R(x)|x^{-\alpha}dx$. For a fixed constant we obtain

$$
P^{1/2-\alpha}|F(P,u)|\le C\left(T(P)+P^{-\alpha}\right).
$$

Here $T(P)\le M_\alpha$ and $T(P)\to0$. Tonelli’s theorem gives $\int_2^\infty T(P)dP/P\le (\log 4) M_\alpha$, since each $x$ contributes only for $P\in[x/2,2x]$. Thus $\int T^2dP/P\le(\log4)M_\alpha^2$. Squaring **this two-sided estimate** and integrating over $u$ and $P$ yields both energy statements. In particular, the weighted integral is at most $2C^2((\log4) M_\alpha^2+2^{-2\alpha}/(2\alpha))$.

## 4. Why a pole forces the critical energy to diverge

Let $H=L^2(\nu)$ and $W(z)=\int_0^\infty w(t)t^z dt/t$. For $\Re s>1$, Fubini’s theorem and the substitution $t=n/P$ give the following identity in $H$.

$$
\int_0^\infty F(P,\cdot)P^{1/2-s}\frac{dP}{P}
=B(s)W(s-1/2-i\cdot).
$$

The contribution from $0<P<2$ is entire in $s$, since $F$ vanishes for $P<1/2$ and only finitely many integers occur. The vector $V(u)=W(\rho-1/2-iu)$ has positive norm. Otherwise continuity and full support would force $W$ to vanish on a segment. The identity theorem and Fourier uniqueness applied to $w(e^v)$ would then give $w=0$.

Suppose $I_\beta=\int_2^\infty \mathcal Q(P)P^{1-2\beta}dP/P$ is finite. Project onto $V$ by $F\mapsto\int F\overline V\,d\nu$. The Cauchy–Schwarz inequality gives locally uniform convergence and holomorphy for $\Re s>\beta$. At $s=\rho+h$ with $h>0$, the modulus of the projected tail is at most

$$
\|V\|\sqrt{I_\beta}\,2^{-h}(2h)^{-1/2}.
$$

After multiplication by $h$ the limit is zero. By meromorphic continuation from $\Re s>1$, the same limit would equal $-m(\rho)\|V\|^2\ne0$. Thus $I_\beta=\infty$. The argument requires neither a rightmost zero nor a pointwise lower bound at every scale.

The estimate in Section 3 for $\alpha<\beta$ gives $I_\beta\le I_\alpha<\infty$. This contradiction excludes the candidate zero.

## 5. Returning to the original modulus and using symmetry

Lifting a character from $q$ to $Q$ multiplies its $L$-function by the factors $1-\chi(p)p^{-s}$ for $p\mid Q$, $p\nmid q$. Each is nonzero in $\Re s>0$. The argument covers $q=1$ and imprimitive characters, with the usual exception for the pole of the principal character at 1. Reflecting zeros inside the strip by the functional equation for the inducing primitive character and its inverse gives $\Re\rho=1/2$.

## Scope of the NEXUS-Z I formalization

The written proof above uses DUG window energy to obtain the contradiction. In Lean, `New.IsPolar.nexus_transfer` derives integrability and the vanishing of the squared norm of the residue from the same real abscissa. The second conclusion follows directly from local continuity. The theorem `NexusZ.onLine` uses this local argument.

The theorem `New.IsPolar.nexus_window_transfer` combines integrability with `New.nexus_window_bound`. The latter assumes the integral identity with its error term and a bound on the kernel. In coordinates $v=\log x$, the kernel is $K_u(v)=\varphi e^v Lh(e^v)$ and the remainder is $E(v)=R(e^v)$. The [integrated lemma](../Audit/Integrated.lean) also uses measurability in the scale variable to show that $I_\beta$ is finite when $\beta>\alpha$. Indeed the exponent $2\alpha-1-2\beta$ is strictly less than $-1$.

Sections 3 and 4 give written proofs of the specialization to the discrete detector, the little-$o$ estimate, integrability at the endpoint $\alpha$ and divergence in the presence of a pole. The local Lean proof and the finite tests in NEXUS-Z I did not formalize these global steps. The integrability in Section 2 already gives a holomorphic continuation to the right of $a$. The energy formulation provides an additional characterization of the detector’s signal.

The reduction depends on Alpöge’s work. It assumes neither RH nor GRH. It gives no independent proof of the deep results underlying the arithmetic bound.

## Sources and attribution

* [Readable edition of lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh). This is a shorter rewriting of the argument by Levent Alpöge with Claude. We use the linked revision and retain its Apache-2.0 notice.
* [One-sided bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L200-L235), [twist selection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean), [residues](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean), and [local Landau lemmas](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge University Press, 2007, §15.1, for the classical Landau argument.

See [Sources and contributions](../SOURCES.md) for the upstream credits and the mathematical references used across both versions.
