# GRH

## NEXUS-Z I · Transferencia energética unilateral

[Demostración y alcance](docs/transferencia.md) · [Código Lean](NexusZ) · [Auditorías](Audit)

Esta rama estudia la GRH de Dirichlet a partir de una cota aritmética auxiliar de Alpöge. La prueba escrita lleva el resto unilateral a una integral absoluta y a una cota para la energía de ventanas del detector DUG con torsión cuadrática. Conserva el término de discretización y trata cada módulo fijo, incluido 1.

La parte aritmética se toma de la [edición abreviada](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) en la revisión `72fead102f663d5c7a407964a13dc0cf9d977207`. Se excluyen el teorema principal `New.grh`, su criterio final y los módulos de resultados. La demostración sigue dependiendo de la cota unilateral y del selector de torsiones.

### Resultado de la ejecución local

Lean 4.35.0 aceptó la compilación compacta el 29 de diciembre de 2026. El [registro de Lean](Audit/lean-compact.txt) muestra los tipos y los axiomas. Se comprobó `NexusZ.onLine (A : NexusZ.ArithmeticBound) : DirichletLZerosOnLine`. El argumento `A` es la desigualdad sobre el resto de primos, visible en la primera parte del registro. No se compiló localmente la demostración geométrica de `A`.

El recorrido de la prueba condicional incluyó 224 declaraciones del proyecto. El de `New.IsPolar.nexus_window_transfer` incluyó 21. El [registro del lema integrado](Audit/lean-integrated.txt) confirma que `New.IsPolar.nexus_integrated` da $\int_2^\infty \mathcal Q(P)P^{-2\beta}\,dP<\infty$ bajo las hipótesis de ventana y medibilidad, para $\beta>\alpha$. Su recorrido incluyó 22 declaraciones. Las tres verificaciones registraron únicamente `propext`, `Classical.choice` y `Quot.sound`. El [control negativo](Audit/negative-controls.txt) confirma que el auditor rechaza una referencia prohibida ficticia, un axioma de prueba y la ausencia de una dependencia requerida. Se ejecuta con `bash scripts/test-audit.sh` en un proceso aislado.

### Qué comprueba cada ejecución

| Modo | Contenido |
|---|---|
| `compact` | Reúne la parte analítica en un archivo, conserva la selección de torsiones, las multiplicidades y la reflexión. La cota unilateral es una hipótesis explícita. |
| `conditional` | Mismo objetivo en módulos separados, con la clausura original de los lemas auxiliares. |
| `full` | Añade la deducción aritmética de la cota desde la geometría de la edición fijada. Es la compilación extensa. |

La vía de Lean hacia `NexusZ.onLine` pasa por el residuo local. `New.nexus_window_bound` demuestra una estimación de ventanas suponiendo la identidad con su error y la cota del núcleo. Las secciones 3 y 4 del texto contienen los pasos concretos de la vía global que no están formalizados de extremo a extremo. La presencia de `Full.lean` por sí sola no certifica esa compilación.

### Reproducir

En Linux con Python 3, curl, Git, elan y espacio para Lean 4.35.0, Mathlib y sus archivos compilados, ejecutar desde la raíz

```bash
bash scripts/check.sh compact
bash scripts/check.sh conditional
bash scripts/check.sh full
```

Cada orden es autónoma. La primera descarga del código y de la caché puede tardar. La tercera necesita mucho más cómputo. El [proyecto original](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh#build) recomienda 24 GB de memoria para su compilación.

`prepare.py` genera en `.build/grh` una copia separada con la clausura de importaciones permitida. Comprueba las huellas de los auxiliares en `Audit/sources.sha256`. `compact.py` conserva las definiciones de caracteres del archivo de cuerpos cuadráticos, descarta el resto de ese archivo y corta el módulo de Landau antes de su criterio final. La auditoría Lean recorre las declaraciones del proyecto y recoge los axiomas del entorno completo. Debe fallar si encuentra un resultado prohibido, un axioma adicional o si falta una dependencia requerida.

Para la verificación finita, ejecutar en un entorno de Python 3.12

```bash
python -m pip install -r Audit/python/requirements.txt
python Audit/python/verify.py
```

El informe de [Python](Audit/python/results.json) contiene cuatro escalas con doce frecuencias cada una. La [guía de Wolfram](Audit/wolfram/README.md) incluye las comprobaciones simbólicas, la cuadratura y la corrección exacta. Estos ensayos comprueban identidades y normalizaciones. El argumento asintótico se encuentra en el texto matemático.

### Atribución

Material adaptado de la edición de Sernau y colaboradores del trabajo de Alpöge con Claude. Las modificaciones figuran en los encabezados de los módulos y en los scripts de preparación. Se conservan [LICENSE](LICENSE) y [NOTICE](NOTICE) de la edición Apache-2.0. La atribución de sus adaptaciones de Mathlib se descarga junto con las fuentes.
