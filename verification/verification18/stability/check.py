"""Join the frozen annual domain and two-way bounds. All arithmetic is rational."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions required")

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "verification17"


def frozen():
    manifest = (ROOT / "results/manifest17.sha256").read_bytes()
    assert sha256(manifest).hexdigest() == "51a68f3e03cfffeb12f376124e9fb56432638c46842ae0a97993f47dc6349a3b"
    ids = {name: digest for digest, name in
           (line.split() for line in manifest.decode().splitlines())}
    for name in ("cohort/bounds.py", "pool/bounds.py", "pool/localize.py",
                 "domain/bounds.py", "domain/results.txt", "stability/bounds.py",
                 "stability/results.txt", "trace/bounds.py"):
        path = BASE / name
        assert path.resolve() == path and sha256(path.read_bytes()).hexdigest() == ids["verification17/" + name]
    dom = runpy.run_path(str(BASE / "domain/bounds.py"))
    stab = runpy.run_path(str(BASE / "stability/bounds.py"))
    trace = runpy.run_path(str(BASE / "trace/bounds.py"))
    out, both = StringIO(), StringIO()
    with redirect_stdout(out):
        dom["main"]()
    with redirect_stdout(both):
        stab["forward"]()
        stab["backward"]()
    with redirect_stdout(StringIO()):
        trace["main"]()
    assert (BASE / "domain/results.txt").read_text().startswith(out.getvalue())
    assert (BASE / "stability/results.txt").read_text() == both.getvalue()
    return dom, stab, out.getvalue(), both.getvalue()


def ceil(x, digits=6):
    unit = 10**digits
    return F(-((-x * unit) // 1), unit)


def row(report, label):
    fields, = [line[len(label)+1:] for line in report.splitlines() if line.startswith(label+" ")]
    return list(map(F, fields.split()))


def forward(dom, st, upstream, downstream):
    pool = dom["POOL"]
    for name in ("a", "b", "l", "h", "D", "B", "e", "u"):
        assert dom[name] == pool[name] == st[name]
    assert dom["K"] == pool["K"] == st["k"]
    assert dom["mass"] == pool["p"] == st["p"]
    assert dom["penalty"] >= F("1.5") and dom["a"] == pool["o"]
    A, B, D, L, p, k = (st[key] for key in ("a", "B", "D", "l", "p", "k"))
    P, Z, w = st["P"], st["K"], F(".65")
    V = F(".272") + F(".246")*P
    dc = V + p*A*A*Z/w
    da = F(".949")*V/A**2 + p*Z
    dm = 32*D/L**3 + F(".708")*pool["mh"]*D**2*P + 2*p*Z/(dom["s"]*w)
    dy = F("1.001")*dc + F(".59")*P
    dk = 3*k*(dy/pool["yl"] + da/pool["al"])
    df = (F("7.5")*k*pool["al"]/pool["yh"]-1)*dy + 5*k*da
    assert [ceil(x, 7) for x in (dc, da, dm, dy, dk, df)] == row(upstream, "C A mu Y k F")
    coeff = [ceil(x) for x in (dc, da, dm, P)]
    st["show"]("Lipschitz C A mu R", *coeff)

    # Rebuild the improved relaxed bound (poollean17), not the old .99.
    m = F("1.055") + k/A**2
    rem = (F(".334")+F(".55"))*P + F("1.055")*p*(A*A+k)*Z + F(".203")*dk
    raw = m*V + rem
    assert m <= F("1.9") and rem <= F(".6422") and raw <= B*raw <= F("1.25")
    lo, hi, shift = F(".3305"), F(".4721"), F(".01")
    assert lo < F(".249")*(1+pool["k"]/dom["b"]**2)
    assert F(".256")*(1+k/A**2) < hi
    s, g, h = F(".3735"), F(".247"), F("1.247")
    assert g+h == 4*s
    for indicator, endpoints in ((0, (0, F(".256"))), (1/dom["e"], (lo, hi))):
        for d in endpoints:
            assert (d+s*indicator)**2 <= (d+shift)*(g+h*indicator)
    assert m*F(".110") <= F(".210") and rem+m*F(".246")*P <= F(".661")
    radius = dom["root"](F(".210")**2+F(".661")**2)
    inner = B*(shift+radius) + F(".0022")*raw
    assert inner < F(".745")
    square = F(".75")**2+2*F(".75")*F(".25")*F(".745")+F(".25")**2*F("1.25")**2
    core = ceil(dom["root"](square), 2)
    rate = row(upstream, "spread low wealth, relative Lipschitz")[1]
    outside = [row(upstream, size+" I, relative bound")[1] for size in ("ordinary", "large")]
    contraction = max(core, rate, *outside)
    assert square < core**2 and contraction < 1
    residual = max(row(downstream, "normalized residual X R O-small O-large"))
    n = ceil(residual/(1-contraction), 0)
    assert n*(1-contraction) >= residual
    print("relaxed square, contraction, gap, correction factor", square, contraction, 1-contraction, n)

    rx = F("2.08")*B*(1+4*k)
    projected = [1+F(".272")*rx, 4+F(".949")*F(".272")*rx/A**2, 40+32*D*rx/L**3, 0]
    assert [ceil(x) for x in projected[:3]] == row(downstream, "projected input X C A mu Y k F")[1:4]
    final = [ceil(x+n*y) for x, y in zip(projected, coeff)]
    assert final == row(downstream, "public C A mu R")
    assert all(x <= y for x, y in zip(final, (69, 199, 1161, F("4.92"))))
    assert max(final[0], final[1]/4, final[2]/40, final[3]) <= 69
    st["show"]("forward C A mu R", *final)


def reverse(dom, st, downstream):
    pool = dom["POOL"]
    e, u, a, b, k, B, p = (st[key] for key in ("e", "u", "a", "b", "k", "B", "p"))
    assert e+u == 1 and F(".2")*e == F("1.8")*u
    # With equal C and A, opposite spreads R give equal k (Y depends on R^2).
    r = F(".001")
    def employment_gain(spread):
        y = F(".725")/(1-200*spread**2)
        return pool["psi"]*(y/F("1.44"))**3
    assert pool["k"] < employment_gain(r) == employment_gain(-r) < k
    assert 2*r*u/e < 2*r
    print("pointwise counterexample: employed envelope / unemployed term", u/e)
    dk = 3*k*((F("1.001")+F(".59"))/pool["yl"] + 4/pool["al"])
    va = max(1/a-pool["al"]/e, pool["ah"]/e-1/b)
    M = (1+u+4*k)/e + va*dk
    assert M > 1 and u + e*M**2 <= M**2
    gain = B*(1+k/a**2)*F(".272")
    assert 0 < gain < 1
    X = B*(M+F(".55")+(1+k/a**2)*F(".246"))/(1-gain)
    c = ceil(F(".272")*X+F(".246"))
    assert [ceil(z) for z in (dk, gain, X, c)] == row(downstream, "reverse k gain X G-consumption")
    st["show"]("reverse M X c", M, X, c)
    # The two O cases have already passed their positive-root tests. Use
    # the rounded c printed in the proof instead of the smaller exact value.
    z = F(60)
    w = F(".65")
    bounds = [1+c+p*a*a*z/w, 1+(c/a**2+p*z)/4,
              1+(2*c/a**3+2*p*z/(dom["s"]*w))/40]
    assert max(bounds) < 6
    st["show"]("reverse rounded C A/4 mu/40", *bounds)


def scope(dom):
    t = F(".01")
    h = F("1.5")
    assert 1/(4*(1-F(".051")*t))*(1+F(".76")*t/h)/(1-F(".001")*t) < F(".252") < 2
    assert F(".33") > F(".25")
    # If C_delta*y^(1/3) <= .13, the pathwise multiplier is uniformly positive.
    min_weight = 1 - (F("1.8")+F(".002"))*11*t
    assert min_weight*2*(F(".26")-F(".13"))/F(".338")**3 > 0
    tail = F(".005")
    assert F("2.5")*F(".001") < tail*dom["em"](-F(".42"))
    assert (1/h+dom["penalty"]*dom["B"])*tail < dom["mass"]
    assert 11**2*F("2.5") < 20**2
    print("fixed initial cap, trace coefficient margin, intersection at calendar zero checked")


if __name__ == "__main__":
    domain, stability, domain_output, stability_output = frozen()
    forward(domain, stability, domain_output, stability_output)
    reverse(domain, stability, stability_output)
    scope(domain)
