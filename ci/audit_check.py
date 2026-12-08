"""FramesLean: check the `#print axioms` output of the library's audit files against one expected table.
The audit files are Frames36/AxiomAudit.lean, FramesTau/AxiomAudit.lean and FramesTau/AxiomAudit2.lean, elaborated
with `lake env lean` into one log. Exit 0 only if every expected name is printed with the expected axioms (every time
it is printed), nothing unexpected is printed, and no ofReduceBool / trustCompiler appears.
  exact:  exactly the three standard axioms;
  has:    must include sorryAx (a pinned statement keeps its own `sorry`: the audit's built-in check).
  python3 -I ci/audit_check.py LOG
"""
import re
import sys

STD = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECT = {}
# Frames36: the 1/24 bound (both forms), the two-MUB attainment, the 3 x 6 Cauchy-Binet identity and M_C(3,6) = 1/24.
for _n in ('Frames36.Release.minor_bound', 'Frames36.Release.minor_bound_min', 'Frames36.Release.F0_parseval',
           'Frames36.Release.F0_ge', 'Frames36.Release.F0_sum', 'Frames36.Release.cauchyBinet',
           'Frames36.Release.MC36'):
    EXPECT[_n] = ('exact', STD)
EXPECT['Frames36.minor_bound'] = ('has', 'sorryAx')
EXPECT['Frames36.MC36'] = ('has', 'sorryAx')
# FramesTau: tau(F) <= 1/2 - 1/sqrt 6 for complex 3 x 6 Parseval frames, attained by F0.
for _n in ('FramesTau.Release.tau_bound', 'FramesTau.qf_eq', 'FramesTau.tau_star_spec', 'FramesTau.Release2.F0_tau'):
    EXPECT[_n] = ('exact', STD)
EXPECT['FramesTau.tau_bound'] = ('has', 'sorryAx')
EXPECT['FramesTau.F0_tau'] = ('has', 'sorryAx')


def main(path):
    text = open(path, encoding='utf-8', errors='replace').read()
    got = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        got.setdefault(m.group(1), []).append(
            {a.strip() for a in (m.group(2) or '').replace('\n', ' ').split(',') if a.strip()})
    bad = 0
    if re.search(r'ofReduceBool|trustCompiler', text):
        print('AUDIT FAIL: ofReduceBool / trustCompiler printed')
        bad = 1
    for name, (kind, want) in EXPECT.items():
        for s in got.get(name, [None]):
            if s is None:
                ok = False
            elif kind == 'exact':
                ok = s == want
            else:
                ok = want in s
            print('%-48s %-6s %-50s %s' % (name, kind, sorted(s) if s is not None else 'NOT PRINTED',
                                            'OK' if ok else 'FAIL'))
            bad |= not ok
    for name in sorted(set(got) - set(EXPECT)):
        print('AUDIT FAIL: unexpected print %s %s' % (name, got[name]))
        bad = 1
    print('AUDIT', 'FAIL' if bad else 'OK')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
