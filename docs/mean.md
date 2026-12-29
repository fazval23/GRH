# NEXUS-Z II · The accumulated mean and the Mellin contradiction

**Fernando Zavala Zuloaga and ChatGPT**

[Lean proof](../NexusZ/Mean.lean) · [Arithmetic specialization](../NexusZ/MeanDirichlet.lean) · [Dependency audit](../Audit/Energy.lean) · [Sources](../SOURCES.md)

## Statement

Let $E$ be a real measurable function on the positive half-line with $|E(v)|\le C e^v$. Assume the transform

$$
\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv,\qquad \Re s>2
$$

has the meromorphic continuation specified by `New.IsPolar E r`. In particular, for $\Re\rho>0$ the limit of $(s-\rho)\Phi(s)$ is $r(\rho)$ on a punctured neighborhood. This allows a simple pole. Assume $0<\alpha<\Re\rho=\beta$ and

$$
M_\alpha=\int_0^\infty |E(v)|e^{(1-\alpha)v}\,dv<\infty.
$$

Then **$r(\rho)=0$**. The Lean theorem is `NexusZ.mean_residue_zero`. Its inputs contain neither the value of the residue nor a transform identity for the accumulated mean. The meromorphic representation of the original remainder is essential.

For the application to Dirichlet L-functions, [the conditional theorem](../NexusZ/MeanDirichlet.lean) is

```lean
NexusZ.onLineMean (A : NexusZ.ArithmeticBound) : DirichletLZerosOnLine
```

The letter `A` in this Lean declaration names the arithmetic assumption. Below, $A(t)$ denotes the accumulated mean. The two have different types.

## 1. A finite detector with a known transform

Put $E(v)=R(e^v)$, $P=e^t$ and $t\ge 0$. Use the prime remainder, twist and normalization of [NEXUS-Z I](transfer.md). For a prime $d$ and level $Q>0$, let

$$
\lambda(n)=\Lambda(n)\mathbf{1}_{n\equiv 1\pmod Q}\left(1-\left(\frac nd\right)\right),\qquad
R(x)=\sum_{1\le n\le x}\lambda(n)(1/n-1/x)-\log(x)/\varphi(Q)-c,
$$

where $c=\Re G_Q(1)$ is the actual constant in `New.logDerivMean`. Define the accumulated mean without dividing by the length of the interval. Its log-scale expression is the one used in Lean.

$$
\begin{aligned}
A(t)&=\int_0^t E(v)e^v\,dv=\int_1^P R(x)\,dx\\
&=\sum_{1\le n\le P}\lambda(n)\left(\frac{P}{n}-1-\log(P/n)\right)
-\frac{P(\log P-1)+1}{\varphi(Q)}-c(P-1).
\end{aligned}
$$

Each term starts at $x=n$ with value zero. Integrating $1/n-1/x$ from $n$ to $P$ gives its weight. [MeanSum.lean](../NexusZ/MeanSum.lean) proves the finite formula for every $t\ge0$ in the equivalent form $t-\log n=\log(P/n)$. It includes prime powers and the integer endpoint. This identity is a separate evaluation of the same primitive used by the energy proof.

## 2. Upper energy from absolute mass

For $0<v<t$, $e^{\alpha v}\le e^{\alpha t}$. Thus

$$
|A(t)|\le e^{\alpha t}M_\alpha,\qquad
\mathcal E_\rho=\int_0^\infty |A(t)e^{-\rho t}|^2\,dt
\le \frac{M_\alpha^2}{2(\beta-\alpha)}.
$$

[Constant.lean](../NexusZ/Constant.lean) proves this explicit bound. The denominator explains why the strict gap is needed. The proof does not take a limit with $\alpha=\beta$.

## 3. Why averaging preserves the residue

For $\Re s>\alpha$ write $H(s)=\int_0^\infty A(t)e^{-st}\,dt$. The integrand before interchanging the two integrations is supported on $0<v<t$. Its absolute value there is bounded by the product

$$
|E(v)|e^{(1-\alpha)v} e^{(\alpha-\Re s)t}.
$$

Each factor is integrable in its own variable. [Primitive.lean](../NexusZ/Primitive.lean) applies Fubini and evaluates the inner integral from $v$ to infinity as $e^{-sv}/s$. Hence $sH(s)=\Phi(s)$ first for $\Re s>\max(2,\alpha)$.

[Continuation.lean](../NexusZ/Continuation.lean) splits $A$ into positive and negative parts and represents each transform as a complex moment-generating function. The exponential envelope places $\Re s>\alpha$ inside its domain of analyticity. The identity principle for meromorphic functions now gives $\Phi(s)=sH(s)$ on a punctured neighborhood of $\rho$. Since $\rho\ne0$, an alleged simple pole would leave residue $r(\rho)/\rho$ in the mean transform.

## 4. Contradiction at the candidate exponent

Let $f(t)=A(t)e^{-\rho t}$. For $h>0$, the pointwise inequality

$$
h|f(t)|e^{-ht}\le\frac{\sqrt h}{2}\bigl(|f(t)|^2+h e^{-2ht}\bigr)
$$

follows by expanding a square. Integrate and use $h\int_0^\infty e^{-2ht}\,dt=1/2$. Then

$$
|h H(\rho+h)|\le\frac{\sqrt h}{2}\left(\mathcal E_\rho+\frac12\right)\longrightarrow0.
$$

On the same radial path $h\Phi(\rho+h)=(\rho+h)hH(\rho+h)\to0$. The defining residue limit gives $r(\rho)$, so uniqueness of limits forces $r(\rho)=0$. This is the [energy step](../NexusZ/LogEnergy.lean). No rightmost zero is needed.

Analyticity in Section 3 would already suffice to remove the pole. The explicit energy estimate gives a second quantitative way to control the radial limit. The Lean dependency audit verifies that this particular proof uses that estimate. It does not claim the estimate is logically necessary for every proof.

## 5. Arithmetic inputs and conclusion

For an alleged zero in the open critical strip with $\beta>1/2$, choose $1/2<a<\alpha<\beta$. Enlarge the level from $q$ to $Q=18480q$. The auxiliary twist-selection result supplies one prime $d\equiv Q/2-1\pmod Q$ avoiding cancellation in the relevant box. The pole computation supplies $r(\rho)=m(\rho)/(\varphi(Q)\rho(1-\rho))$ there, with $m$ the sum of the orders of the original entire L-functions. The arithmetic hypothesis gives $R(x)\le x^{a-1}$ eventually.

The [real-abscissa argument](../NexusZ/RealAbscissa.lean) uses this upper bound and the nonnegative real-axis residues to obtain $M_\alpha<\infty$. It stops before any assertion of vanishing at a complex zero. The preceding energy argument gives $r(\rho)=0$, contradicting positive multiplicity. The level change and the functional equation then place all zeros in the open critical strip on the line. This covers Dirichlet characters, including imprimitive characters and level one.

The [full adapter](../Audit/EnergyFull.lean) supplies the arithmetic input from `New.eventually_primeRemainder_le_rpow`. Its verification status is recorded in the [README](../README.md). The conditional result remains dependent on this deep input and the other cited auxiliaries.

## 6. Relation to the original compact window

[Discrete.lean](../NexusZ/Discrete.lean) proves the finite Green identity of NEXUS-Z I and bounds its discrete centering error by total variation. [Projection.lean](../NexusZ/Projection.lean), [Mellin.lean](../NexusZ/Mellin.lean) and [WindowMellin.lean](../NexusZ/WindowMellin.lean) turn the resulting frequency energy into an obstruction to a nonzero projected pole. The last theorem assumes regularity, envelope and variation bounds, measurability, the projected transform formula near the pole, and nonzero limiting factors. It does not prove those data for every compact window. The accumulated mean supplies its own transform and avoids that assumption entirely.

See the [audit notes](../Audit/II/README.md) for independent computations and their finite scope.
