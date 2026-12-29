"""Assemble the second proof with a single Lean import for each build mode."""
from pathlib import Path
import re, sys

root = Path(__file__).resolve().parents[1]
mode = sys.argv[1] if len(sys.argv)>1 else 'compact'
assert mode in ('full', 'compact')
head = ['import Compact'] if mode == 'compact' else [
    'import NexusZ.Input', 'import NexusZ.Conditional', 'import NexusZ.WindowBound', 'import Lib.Analytic.QuadraticTwist',
    'import New.Reduction.Zeros.PrimeError', 'import Lib.Analytic.ZeroSymmetry',
    'import Lib.Analytic.Landau', 'import Statements', 'import Audit.Check']
text = head + ['set_option autoImplicit false','set_option relaxedAutoImplicit false',
              'set_option maxHeartbeats 4000000']
def append(path, content=None):
    if content is None: content = (root/path).read_text()
    body = re.sub('^import .*$', '', content, flags=re.M)
    if '\nnoncomputable section\n' in body:
        body += '\nend\n'
    text.extend(['-- '+path,'section',body,'end'])
for name in ['Primitive','LogEnergy','Continuation','Mean','RealAbscissa','MeanDirichlet','Mellin','Projection']:
    append('NexusZ/'+name+'.lean')
append('Audit/Integrated.lean')
append('NexusZ/Discrete.lean')
append('NexusZ/WindowMellin.lean')
append('Audit/Energy.lean')
append('NexusZ/MeanSum.lean')
append('NexusZ/Constant.lean')
if mode == 'full':
    append('Audit/EnergyFull.lean')
(root/'.build/grh/Energy.lean').write_text('\n'.join(text)+'\n')
