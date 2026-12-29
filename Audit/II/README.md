# NEXUS-Z II · Accumulated mean and Mellin energy

## Accumulated mean

The detector accumulates the arithmetic remainder on the original scale. Writing $P=e^t$ gives

$$
A(t)=\int_0^t R(e^v)e^v\,dv=\int_1^P R(x)\,dx.
$$

The first check uses $Q=18480$, $d=9239$ and the twisted prime-power weights $\lambda$ in the [transfer argument](../../docs/transfer.md). At $P=406560$ and $813120$, the two implementations compare the integral with

$$
\sum_{n\le P}\lambda(n)\left(P/n-1-\log(P/n)\right)
-\frac{P(\log P-1)+1}{\varphi(Q)}-c_0(P-1).
$$

Python integrates in $v$ and Wolfram integrates in $x$. Both split at all active prime powers. The test sets $c_0=1/17$ to check the centering term. The actual arithmetic constant must be determined separately. The maximum absolute discrepancy in [Python](mean.json) was $1.53\times10^{-56}$ at 60 working digits. [Wolfram](mean_numeric.out.txt) passed both checks at tolerance $10^{-30}$.

### A real signal with two conjugate poles

We set $\rho=\beta+i\gamma=5/8+7i/3$, $c=2/(\varphi(Q)\rho(1-\rho))$ and $U=c/\rho$. The test signal is synthetic. Its two conjugate terms make the remainder real.

$$
R(e^v)=2\Re\bigl(c e^{(\rho-1)v}\bigr),
\qquad A(t)=2\Re\bigl(U(e^{\rho t}-1)\bigr).
$$

Writing $\Phi(s)=c/(s-\rho)+\bar c/(s-\bar\rho)$, we test the two factors that link the arithmetic and energy arguments.

* The Laplace transform of $A$ is $\Phi(s)/s$ for $\Re s>\beta$. Its residue at $\rho$ is $U$. Both programs check the transform at $2+i$ and $3-i/2$. Python tests the omission of $1/s$ and checks the radial limit for four positive shifts.
* The critical energy $\int_0^T |A(t)|^2e^{-2\beta t}\,dt$ grows as $2|U|^2T+O(1)$. The oscillatory part of the normalized signal has mean square $2|U|^2$ over a period. All terms containing $e^{-\beta t}$ have finite integral. The predicted slope is $2.85303370734\times10^{-9}$. At 16 periods both programs obtain $2.82762644020\times10^{-9}$ for energy divided by duration. At 64 periods Python obtains $2.84668189055\times10^{-9}$.

[SymPy](mean.py) passed eight symbolic checks. [Wolfram](mean.out.txt) passed nine, including the transform of the triangular integration kernel and the energy bound in the strict gap $0<\alpha<\beta$. The numerical agreement concerns these finite tests and the specified model. It does not establish an arithmetic pole, meromorphic continuation or the eventual bound of Alpöge. The tail estimate in Python bounds the contribution beyond the cutoff. Quadrature and rounding errors are not certified.

## Supplementary checks for the discrete window

The finite packet uses $n\in\{1,2,258720,258721,258722,794641,9239^2\}$. The last index checks $\chi_d(n)=0$ on a prime power. The window is $w(t)=[(t-1/2)(2-t)]^3$ on $[1/2,2]$ and zero elsewhere.

For four pairs $(s,u)$, the programs compare the integral of $F(P,u)P^{1/2-s}$ against $dP/P$ with the product of the finite Dirichlet polynomial and $W(s-1/2-iu)$. [Wolfram](packet.wl) integrates each term in $P$ and evaluates $W$ by quadrature. [Python](verify.py) sums the active windows in $\log P$, applies 72-point Gauss-Legendre quadrature on each interval and uses antiderivatives for $W$. Python records the contribution from $P<2$ separately and checks that changing the sign of $iu$ changes the three values with $u\ne0$.

All four [Wolfram comparisons](packet.out.txt) passed at tolerance $10^{-32}$. The largest [Python discrepancy](results.json) was $4.55\times10^{-64}$ at 65 working digits. The test at $\Re s=5/8$ uses only a finite sum.

### Projection and Cauchy inequality

For the same $\rho$, set $m=2$ and $V(u)=W(\rho-1/2-iu)$. Python uses 24 equally weighted Chebyshev nodes for the arcsine probability measure. The model is $F_r(P,u)=-mV(u)P^{\rho-1/2-r}$ for $P\ge2$. Write $q_V=\|V\|^2$. Projection integrates against $\overline V$. As a negative control, omitting conjugation makes the vector $(1,i)$ pair to zero with itself.

* For $r=0$ the energy up to $X$ equals $m^2q_V\log(X/2)$. Multiplying the projected transform at $\rho+h$ by $h$ gives a limit of $-m q_V$, approximately $-0.01650608$ in the Python model.
* For $r>0$ the total energy is $m^2q_V2^{-2r}/(2r)$ and the same limit is zero. The squared ratio of the transform's magnitude to the Cauchy bound is $4hr/(h+r)^2\le1$. Python checked five values of $h$ with $r=1/8$, including equality at $h=r$.

All twelve symbolic [Wolfram checks](mellin.out.txt) returned `True`. The two `False` entries in the second list are the results of searches for counterexamples using `Reduce`.

## Reproduction

Run the commands from this directory with Python 3.12 and separate Wolfram Language sessions. The Python programs output JSON. The files ending in `.out.txt` contain the Wolfram connector responses. A zero carrying a precision mark indicates cancellation within the working precision.

```sh
python -m pip install -r ../python/requirements.txt
python mean.py
wolframscript -code 'Print[Get["mean.wl"]]'
wolframscript -code 'Print[Get["mean_numeric.wl"]]'
python verify.py
wolframscript -code 'Print[Get["mellin.wl"]]'
wolframscript -code 'Print[Get["packet.wl"]]'
```
