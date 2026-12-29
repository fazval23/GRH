# Wolfram Language checks for the discrete window

For the accumulated mean, see [NEXUS-Z II](../II/README.md). These earlier tests cover the discrete window and the integration by parts formula in the [transfer argument](../../docs/transfer.md).

The Wolfram connector evaluated each file in its own session. A file ending in `.out.txt` contains the corresponding output. To repeat the checks, run these commands from this directory.

```sh
wolframscript -code 'Print[Get["identities.wl"]]'
wolframscript -code 'Print[Get["window.wl"]]'
wolframscript -code 'Print[Get["discrete.wl"]]'
```

## Algebra

[identities.wl](identities.wl) checks eight identities. The first four concern the operator on a modulated window, a Green kernel antiderivative, the sign of the jump, and logarithmic centering. The remaining four concern the kernel's Mellin transform for real $s>1$, the sign of the generic residue, cancellation at 1, and the power in the change of scale. The last two `False` entries in [the output](identities.out.txt) mean that the search for counterexamples to the exponent gap and absolute value bound found none in the stated real domains.

## Continuous centering

[window.wl](window.wl) uses $Q=18480$, $d=9239$, $P=406560$ and $w(t)=(t-1/2)^3(2-t)^3$ on $[1/2,2]$, extended by zero. This window is of class $C^2$. Every prime power congruent to 1 modulo $Q$ up to $2P$ receives weight $\Lambda(n)(1-(n/d))$. Two weights are nonzero.

The test compares $\sum \lambda(n)h(n)-\varphi(Q)^{-1}\int h(x)\,dx$ with $\int R(x)(x^2 h'(x))'\,dx$ after splitting at each jump. The pairs of frequency and subtracted constant are $(0,0)$, $(2/3,1/17)$ and $(-1,-3/29)$. Varying the constant checks its cancellation under the operator. [All three comparisons](window.out.txt) met the absolute tolerance $10^{-25}$ at 50 working digits. A zero carrying a precision mark indicates numerical cancellation within that precision.

## Discrete centering

[discrete.wl](discrete.wl) checks the exact discrete identity at zero frequency for the same $Q,d,P$. Multiplication of the window by $\sqrt t$ makes $h$ polynomial up to the factor $1/\sqrt P$. The script evaluates antiderivatives between jumps, sums the polynomial exactly and expands logarithms of integers by prime factorization.

The [three outputs](discrete.out.txt) are `0`, `True` and `True`. The identity has zero error, the correction $\int h-\sum h$ is bounded in absolute value by the total variation $2h(5P/4)$ and the correction is nonzero. Its approximate value is $-1.313\times10^{-21}$. These tests address finite identities only. They cannot establish the eventual one-sided bound or the existence of a twist with the required zero-free region.
