# NEXUS-Z I · Transferencia energética unilateral

El objeto de esta nota es la GRH de Dirichlet. El resultado central es una implicación desde dos entradas auxiliares de la versión abreviada del argumento de Alpöge. La demostración siguiente se puede leer sin importar un teorema de no anulación en el semiplano. El último apartado identifica el alcance de Lean.

## Enunciado

Para un módulo $q\ge1$ fijo, ponemos $Q=18480q$, $\varphi=\varphi(Q)$ y $d_0=Q/2-1$.
Sea $d$ primo congruente con $d_0$ módulo $Q$. Con $\chi_d(n)=(n/d)$, definimos

$$
\lambda(n)=\Lambda(n)\mathbf1_{n\equiv1\pmod Q}(1-\chi_d(n)),\qquad
b(n)=\varphi\lambda(n)-1,
$$

$$
R(x)=\sum_{n\le x}\lambda(n)(1/n-1/x)-\log x/\varphi-c.
$$

Incluimos las potencias de primos. La constante $c$ es la de la función `New.primeRemainder`, caracterizada por la cancelación de la parte polar en 1. Los parámetros $Q,d$ se mantienen fijos al hacer tender la escala a infinito.

Para $w\in C_c^2((0,\infty))$, con soporte en $[1/2,2]$ y $w\ne0$, escribimos

$$
f_u(t)=t^{-1/2-iu}w(t),\qquad
F(P,u)=P^{-1/2}\sum_{n\ge1}b(n)f_u(n/P),\qquad
\mathcal Q(P)=\int_{-1}^1|F(P,u)|^2\,d\nu(u).
$$

Se puede usar $d\nu=du/(\pi\sqrt{1-u^2})$. La cota superior vale para cualquier probabilidad en ese intervalo. Para la detección inferior tomamos una de soporte pleno.

**Teorema.** Supongamos $1/2<a<1$, $R(x)\le x^{a-1}$ eventualmente y que la transformada de $R$ tiene, a la derecha de $a$, residuos reales no negativos en el eje real y a lo sumo polos simples. Para cada $a<\alpha<1$ se tiene

$$
M_\alpha=\int_1^\infty |R(x)|x^{-\alpha}\,dx<\infty,\quad
\mathcal Q(P)=o(P^{2\alpha-1}),\quad
\int_2^\infty \mathcal Q(P)P^{1-2\alpha}\frac{dP}{P}<\infty.
$$

Concretaremos las condiciones de continuación y signo en el primer paso. Un polo del detector en $\rho$ con $\beta=\Re\rho>\alpha$ contradice la última estimación. La conclusión es para la torsión elegida, sin uniformidad en los módulos.

## 1. Selección y polos

Fijemos un supuesto cero $\rho$ en $1/2<\beta<1$. Elegimos $1/2<a<\alpha<\beta$. La clase $d_0$ es invertible porque $Q=2(d_0+1)$ y $d_0$ es impar. Además $d_0\equiv7\pmod8$.

* El selector `New.exists_entireL_quadTwist_ne_zero` proporciona un solo primo $d$ en esa clase tal que, para todos los caracteres $\psi$ módulo $Q$, las torsiones $\psi\chi_d$ carecen de ceros en $\Re s\ge a$, $|\Im s|\le|\Im\rho|$. La caja incluye el eje real pertinente y el punto candidato.
* Para ese $d$, la desigualdad `New.eventually_primeRemainder_le_rpow` con $\varepsilon=a-1/2$ proporciona la cota unilateral. El umbral puede depender de $Q,d,a$. Es la entrada aritmética profunda.

En $\Re s>1$ la ortogonalidad da

$$
A(s)=\sum_{n\ge1}\frac{\lambda(n)}{n^s}
=\frac1\varphi\sum_{\psi\bmod Q}\left(-\frac{L'}L(s,\psi)+\frac{L'}L(s,\psi\chi_d)\right).
$$

Las torsiones no son principales porque $d$ es impar y coprimo con $Q$. En efecto, se puede elegir por el teorema chino del resto un entero congruente con 1 módulo $Q$ y no residuo cuadrático módulo $d$. Si $A(s)=1/(\varphi(s-1))+a_0+O(s-1)$, entonces $c=a_0-1/\varphi$. Integrando absolutamente y usando
$\int_n^\infty(1/n-1/x)x^{-s}dx=n^{-s}/(s(s-1))$, se obtiene la continuación meromorfa

$$
\Phi(s)=\int_1^\infty R(x)x^{-s}\,dx
=\frac{A(s)}{s(s-1)}-\frac1{\varphi(s-1)^2}-\frac c{s-1}.
$$

La singularidad en 1 es removible. Denotemos por $m(z)$ y $m_d(z)$ las sumas de los órdenes de los ceros de la familia inicial y la torcida. En la franja abierta,

$$
\operatorname{Res}_z\Phi=\frac{m(z)-m_d(z)}{\varphi z(1-z)},\qquad
B(s)=\varphi A(s)-\zeta(s),\qquad
\operatorname{Res}_z B=-m(z)+m_d(z).
$$

En particular, el residuo de $\Phi$ es no negativo en el intervalo real $(a,1)$. Para $s\ge1$ real no hay polos, por la cancelación en 1 y el producto de Euler. Sólo se usa el signo sobre el eje real. En $\rho$ el detector tiene residuo $-m(\rho)$.

## 2. De una sola desigualdad al valor absoluto

Para $x\ge X_0$ definimos $g(x)=x^{a-1}-R(x)\ge0$. En la región inicial, su transformada sobre esa cola es

$$
G(s)=\frac{X_0^{a-s}}{s-a}-\Phi(s)+\int_1^{X_0} R(x)x^{-s}\,dx .
$$

El último sumando es entero. Si la abscisa de convergencia $\sigma_c$ excediera $a$, el lema de Landau para integrales positivas impondría una singularidad en el punto real $\sigma_c$. Sería un polo simple con residuo positivo, pues $G(\sigma)\ge0$ para $\sigma>\sigma_c$. Pero su residuo sería $-\operatorname{Res}_{\sigma_c}\Phi\le0$. Esto excluye $\sigma_c>a$. Si la transformada converge en todas partes, la misma conclusión de integrabilidad es inmediata.

Para $\alpha>a$, $|R|\le x^{a-1}+g$ en la cola. Ambos sumandos son integrables con peso $x^{-\alpha}$. La región compacta no causa dificultad. Hemos obtenido $M_\alpha<\infty$. Se requiere un margen estricto para integrar el mayorante.

**Control de necesidad.** El modelo $R(x)=-x^{\eta-1}$ con $a<\alpha<\eta<1$ satisface la cota unilateral y viola la integrabilidad. La transformada tiene residuo $-1$ en $\eta$. Esto muestra por qué la mera unilateralidad no permite cuadrar la desigualdad.

**Variante.** Basta que $\int_1^\infty R_+(x)x^{-a}dx<\infty$ con el mismo signo polar. La transformada de $R_-=R_+-R$ es holomorfa salvo los polos heredados de $-\Phi$ en $\Re s>a$. El argumento de Landau se aplica directamente a $R_-$. Esta variante es una observación analítica y no interviene en el código.

## 3. El puente con la suma discreta

Para $P\ge2$ escribimos $h(x)=P^{-1/2}f_u(x/P)$ y $Lh=(x^2h')'$. Los términos de borde se anulan por el soporte y la regularidad. Integrando por partes,

$$
\int_n^\infty(1/n-1/x)Lh(x)\,dx=h(n),\qquad
\int_1^\infty\log x\,Lh(x)\,dx=\int_1^\infty h(x)\,dx,\qquad
\int_1^\infty Lh(x)\,dx=0.
$$

La primera igualdad sigue al integrar $-h'$ en $[n,\infty)$. En la segunda se integra $-xh'$ en $[1,\infty)$. La suma es localmente finita. Resulta la identidad exacta

$$
F(P,u)=\varphi\int_1^\infty R(x)Lh(x)\,dx+\Delta(P,u),\qquad
\Delta(P,u)=\int_1^\infty h(x)\,dx-\sum_{n\ge1}h(n).
$$

Comparar el valor en cada entero con la integral sobre el intervalo unitario siguiente da $|\Delta|\le\int_1^\infty|h'|\le P^{-1/2}\sup_{|u|\le1}\|f'_u\|_1$. El término no es idénticamente nulo.

Para $t=x/P$ tenemos

$$
Lh=x^{-1/2}e^{-iu\log t}\left[t^2 w''(t)+(1-2iu)t w'(t)-(1/4+u^2)w(t)\right].
$$

Por tanto $|Lh|\le C_wP^{-1/2}\mathbf1_{[P/2,2P]}(x)$. Sea $T(P)=\int_{P/2}^{2P}|R(x)|x^{-\alpha}dx$. Con una constante fija,

$$
P^{1/2-\alpha}|F(P,u)|\le C\left(T(P)+P^{-\alpha}\right).
$$

Aquí $T(P)\le M_\alpha$ y $T(P)\to0$. Tonelli da $\int_2^\infty T(P)dP/P\le (\log 4) M_\alpha$, porque cada $x$ aparece sólo para $P\in[x/2,2x]$. Así $\int T^2dP/P\le(\log4)M_\alpha^2$. Al cuadrar **esta estimación bilateral** e integrar en $u$ y $P$ se obtienen las dos afirmaciones de energía. Por ejemplo, la integral ponderada es a lo sumo $2C^2((\log4) M_\alpha^2+2^{-2\alpha}/(2\alpha))$.

## 4. Por qué un polo hace divergir la energía crítica

Sea $H=L^2(\nu)$ y $W(z)=\int_0^\infty w(t)t^z dt/t$. Para $\Re s>1$, Fubini y $t=n/P$ dan en $H$

$$
\int_0^\infty F(P,\cdot)P^{1/2-s}\frac{dP}{P}
=B(s)W(s-1/2-i\cdot).
$$

El tramo $0<P<2$ es entero en $s$, porque $F$ se anula para $P<1/2$ y sólo intervienen finitos enteros. El vector $V(u)=W(\rho-1/2-iu)$ tiene norma positiva. En otro caso la continuidad y el soporte pleno anularían a $W$ en un segmento. Por identidad analítica y unicidad de Fourier aplicada a $w(e^v)$, resultaría $w=0$.

Supongamos finita $I_\beta=\int_2^\infty \mathcal Q(P)P^{1-2\beta}dP/P$. Proyectemos sobre $V$ mediante $F\mapsto\int F\overline V\,d\nu$. Cauchy–Schwarz da convergencia localmente uniforme y holomorfía para $\Re s>\beta$. En $s=\rho+h$ con $h>0$ la cola está acotada por

$$
\|V\|\sqrt{I_\beta}\,2^{-h}(2h)^{-1/2}.
$$

Multiplicar por $h$ y tomar el límite da cero. Por continuación meromorfa desde $\Re s>1$, el mismo límite sería $-m(\rho)\|V\|^2\ne0$. Así $I_\beta=\infty$. No se requiere elegir un cero extremo ni afirmar una cota inferior puntual en todas las escalas.

La cota de la sección 3 en $\alpha<\beta$ implica $I_\beta\le I_\alpha<\infty$. La contradicción excluye el cero.

## 5. Módulo inicial y simetría

Elevar un carácter de $q$ a $Q$ multiplica su función $L$ por los factores $1-\chi(p)p^{-s}$ para $p\mid Q$, $p\nmid q$. Son no nulos en $\Re s>0$. Se incluyen $q=1$, los caracteres imprimitivos y la excepción del polo principal en 1. Reflejar los ceros interiores por la ecuación funcional del carácter primitivo inductor y su inverso da $\Re\rho=1/2$.

## Alcance de la formalización

La prueba escrita anterior utiliza la energía de las ventanas de DUG para la contradicción. En Lean, `New.IsPolar.nexus_transfer` produce la integrabilidad y la anulación de la energía del residuo mediante la misma abscisa real. La segunda parte es una consecuencia directa de la continuidad local. El teorema `NexusZ.onLine` sigue esa vía local. El teorema conjunto `New.IsPolar.nexus_window_transfer` compone la integrabilidad con `New.nexus_window_bound`. Esta cota abstracta supone la identidad integral con su error y la mayoración del núcleo. En coordenadas $v=\log x$, su núcleo es $K_u(v)=\varphi e^v Lh(e^v)$ y su resto es $E(v)=R(e^v)$. El [lema integrado](../Audit/Integrated.lean) usa además la medibilidad en la escala para demostrar que $I_\beta$ es finita cuando $\beta>\alpha$. En efecto, la potencia $2\alpha-1-2\beta$ es estrictamente menor que $-1$. Las secciones 3 y 4 justifican en papel la especialización al detector discreto, la estimación con $o$, la integrabilidad en el extremo $\alpha$ y la divergencia ante un polo. Ni la prueba de Lean de la vía local ni los ensayos finitos constituyen una formalización de esos pasos globales. La integrabilidad de la sección 2 ya proporciona, por sí misma, una continuación holomorfa a la derecha de $a$. La formulación energética da una caracterización adicional de la señal del detector.

La reducción es dependiente de Alpöge. No presupone RH o GRH ni aporta una demostración independiente de los resultados profundos usados para la cota aritmética.

## Fuentes y atribución

* [Edición abreviada de lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh), reescritura del argumento de Levent Alpöge con Claude. Se utiliza la edición indicada por el hash y se conserva su aviso Apache-2.0.
* [Cota unilateral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L200-L235), [selector](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean), [residuos](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean) y [lemas locales de Landau](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/Landau.lean).
* H. L. Montgomery y R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge University Press, 2007, §15.1, para el argumento clásico de Landau.
