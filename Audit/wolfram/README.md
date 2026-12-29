# Auditoría en Wolfram Language

Los tres ficheros se evaluaron por separado mediante el conector de Wolfram. Las respuestas textuales del evaluador se conservan en los ficheros de sufijo `.out.txt`. Para ejecutarlos de nuevo desde este directorio en una sesión nueva, usar

```sh
wolframscript -code 'Print[Get["identidades.wl"]]'
wolframscript -code 'Print[Get["ventana.wl"]]'
```

## Comprobaciones algebraicas

`identidades.wl` verifica ocho identidades y busca dos contraejemplos reales. Las primeras cuatro tratan del operador diferencial aplicado a la ventana modulada, la primitiva del núcleo de Green, el signo de su contribución en el salto y la primitiva del centrado logarítmico. Las cuatro siguientes comprueban la transformada de Mellin del núcleo para s real mayor que uno, el signo del residuo genérico, la anulación del residuo en uno y la potencia del cambio de variable en la ventana. Los dos últimos resultados `False` significan que no hay contraejemplos para las desigualdades de exponentes y de mayoración del valor absoluto en sus dominios reales.

## Prueba finita

`ventana.wl` usa Q = 18480, d = 9239, P = 406560 y el polinomio (t − 1/2)³(2 − t)³ en [1/2,2], extendido por cero fuera. La ventana es de clase C². Se incluye toda potencia de primo congruente con 1 módulo Q hasta 2P con peso Λ(n)(1 − (n/d)). Hay dos pesos no nulos. Se compara la suma con centrado **continuo** ∑ λ(n) h(n) − φ(Q)⁻¹ ∫ h(x) dx con la integral ∫ R(x) (x² h′(x))′ dx, partida en los saltos. Las tres parejas (frecuencia, constante sustraída) son (0, 0), (2/3, 1/17) y (−1, −3/29). Se varía la constante porque el operador elimina toda constante con esta ventana. Las tres comparaciones pasaron la tolerancia absoluta 10⁻²⁵, con precisión de trabajo de 50 dígitos. Las magnitudes escritas como cero con indicación de precisión expresan cancelación numérica dentro de esa precisión.

La prueba finita se refiere al centrado continuo. Para el detector con centrado discreto hay que sumar la diferencia entre la integral y la suma de la ventana después de multiplicar por φ(Q). Los controles no prueban la hipótesis unilateral, la existencia de la torsión ni ninguna estimación asintótica.

## Prueba exacta con centrado discreto

`discreto.wl` comprueba además la identidad con centrado discreto en los mismos Q, d y P, con frecuencia cero. La ventana se multiplica por √t para que h sea polinómica salvo el factor constante 1/√P. Se calculan las primitivas en cada tramo, la suma de h por sumación polinómica y los logaritmos de los enteros positivos por factorización. El error de la identidad es exactamente cero. La corrección ∫ h − ∑ h es no nula y está acotada por la variación total 2 h(5P/4). Su valor es aproximadamente −1,313 × 10⁻²¹. Estos tres controles dan respectivamente 0, True y True, en el orden de comprobación del programa. Para repetirlo, usar `wolframscript -code 'Print[Get["discreto.wl"]]'`.
