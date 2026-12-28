"""Offline replay. Run with Python 3 in a Lean 4.28 environment with Mathlib on LEAN_PATH."""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
targets = {
    'ShortBand': ['Chords.excess_nonneg', 'Chords.stability', 'Chords.band_lower',
                  'Chords.asymptotic'],
    'FourierPhase': ['PhaseEuler.equation', 'Spectral.propagate', 'exterior_character',
                     'Spectral.rigidity', 'Spectral.inv_plancherel', 'Spectral.derivative_energy',
                     'Spectral.physical_score', 'Spectral.phase_rigidity', 'Spectral.fixed_magnitude']
}
deps = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
if not deps:
    raise SystemExit('Run under lake env in an existing Mathlib checkout, or set LEAN_PATH.')
version = subprocess.check_output(['lean', '--version'], text=True).strip()
print(version, flush=True)
if 'version 4.28.0,' not in version:
    raise SystemExit('Expected Lean 4.28.0')
with tempfile.TemporaryDirectory(prefix='round6-') as tmp:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps), LEAN_NUM_THREADS='1')
    for mod, decls in targets.items():
        name = mod + '.lean'
        src = Path(shutil.copyfile(root / name, Path(tmp) / name))
        print(hashlib.sha256(src.read_bytes()).hexdigest(), name, flush=True)
        cmd = ['lean', '-j1', '-DwarningAsError=true', '-o', mod + '.olean', name]
        run = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        print(run.stdout, end='', flush=True)
        run.check_returncode()
        for decl in decls:
            expected = "'" + decl + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in run.stdout.splitlines():
                raise SystemExit('Unexpected axiom report: ' + decl)
        subprocess.run(['leanchecker', '-v', mod], cwd=tmp, env=env, check=True)
        print(mod, 'PASS', flush=True)
