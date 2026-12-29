"""Combine the analytic subproofs into one file, to import Mathlib only once."""
from pathlib import Path
import re
root=Path(__file__).resolve().parents[1]
src=root/'.build/grh/src'
def read(n):
    if n.startswith('NexusZ.'):return (root/(n.replace('.','/')+'.lean')).read_text()
    return (src/(n.replace('.','/')+'.lean')).read_text()
top=['import Mathlib','set_option autoImplicit false','set_option relaxedAutoImplicit false',
     'set_option maxSynthPendingDepth 3','set_option maxHeartbeats 4000000']
for n in ['Lib.Speed','Lib.Base','Statements','Lib.General.NumberTheory.ImaginaryQuadraticField',
          'Lib.Analytic.EntireLFunction','Lib.Analytic.Landau','NexusZ.LandauL1','NexusZ.WindowBound',
          'New.Reduction.Zeros.PrimeError','Lib.Analytic.ZeroSymmetry','Lib.Analytic.PolyaVinogradov',
          'Lib.Analytic.DirichletTheta','Lib.Analytic.QuadraticTwist','NexusZ.TwistL1',
          'NexusZ.PolarEnergy','NexusZ.Conditional']:
    t=read(n)
    if n.endswith('ImaginaryQuadraticField'):
        t=t[t.index('noncomputable section'):t.index('end Characters')]+'end Characters\nend New\nend QuadField\nend\n'
    if n=='Lib.Analytic.Landau':
        t=t[:t.index("/-- **No pole to the right")]+'end New\n'
    top.extend(['-- '+n,'section',re.sub('^import .*$', '',t,flags=re.M),'end'])
top.append((root/'Audit/Check.lean').read_text().replace('import Lean',''))
top.append((root/'Audit/Conditional.lean').read_text().split('-- audit start')[-1])
(src.parent/'Compact.lean').write_text('\n'.join(top)+'\n')
