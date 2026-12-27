"""Rebuild the two short lifts by exact polynomial congruences and compare certificates."""

from argparse import ArgumentParser
from fractions import Fraction

from spacing import check, compare, HERE
from transfer import P, X, digest, interpolant, kernel, quotient, small_factor


def root_lift(F, k):
    # The reduction of each representative modulo F stays equal to X.
    g, inv, _ = F.derivative().xgcd(F)
    check(g == P([1]), "inverse")
    H = X
    for i in range(1, k):
        m = F**(i+1)
        r = P([])
        for v in reversed(F.coeffs()):
            r = (r*H+v) % m
        H = (H-r*inv) % m
    check((H-X) % F == 0, "root mod F")
    return H


def short(r, k):
    G, W = small_factor(r, k)
    outer = kernel(k, k//r-1)
    s, b = int(G.denom()), int(outer.denom())
    F = s*W
    check(F.denom() == 1, "integer leaf")
    H = root_lift(F, k)
    check(H == interpolant(F, k), "two lifts")
    D = int(H.denom())
    T = quotient(D*(H-X), F)
    R = quotient(D*H.derivative(), F**(k-1))
    check(T.denom() == R.denom() == 1, "derivative and residue certificates")
    U = D*H
    chain = s*G
    scale = quotient(chain.derivative(), (X**r-1)**(k-1))
    check(scale.degree() == 0 and scale.denom() == 1, "kernel derivative")
    # Solve by CRT for one integral specialization, then verify it at full precision.
    bad = r
    cofactor = D
    while cofactor % bad == 0:
        cofactor //= bad
    step = s*b**k
    period = D//cofactor*step
    seed = 0 if k == 7 else 7*3**10
    c = seed + period*((1-seed)*pow(period, -1, cofactor) % cofactor)
    u = H(c)
    check(u.denom() == 1 and int(F(u)) % step == 0, "integral class")
    w = int(u) % step
    g = G(u)
    check(g.denom() == 1 and int(g-1) % b**k == 0, "inner class")
    K = k*F.degree()-1
    J = r*(r*(k-1)+1)*(1+k*(k//r-1))
    e = (J-1)//(k-1)
    new_d = F.degree()*(K-k)
    beta = Fraction(k*(e*K+F.degree())+1, J*K)
    check(H.degree() == K, "short degree")
    return dict(r=r, k=k, s=s, b=b, D=D, c=c, w=w, h=K, scale=int(scale[0]),
                beta=str(beta), gap=str(Fraction(k,k-1)-beta), residual=new_d,
                F=F, T=T, R=R, U=U)


def array(name, poly):
    rows = []
    check(poly.denom() == 1, "fractional input")
    row = "  ["
    for v in poly.numer().coeffs():
        val = str(v)
        if len(row) + len(val) > 115 and len(row) > 4:
            rows.append(row.rstrip())
            row = "    "
        row += val+", "
    rows.append(row[:-2]+"]")
    return "def "+name+" : List ℤ :=\n"+"\n".join(rows)


def data(z):
    label = "Seven" if z["k"] == 7 else "Nine"
    lines = ["import Steps.ListPoly", "", "/-! Integer coefficients for the short lift at order "+
             str(z["k"])+". Rebuild using the independent coefficient audit. -/", "",
             "namespace Steps.Coeffs."+label, ""]
    for key in ("F", "T", "R", "U"):
        lines.extend([array(key, z[key]), ""])
    for j in range(2, z["k"], 2):
        lines.extend([array("P"+str(j), z["F"]**j), ""])
    for key in ("s", "b", "D", "c", "w", "scale"):
        ty = "ℕ" if key == "c" else "ℤ"
        lines.append(f"def {key} : {ty} := {z[key]}")
    lines.extend(["", "end Steps.Coeffs."+label, ""])
    return HERE.parent / "lean" / "Steps" / ("Short"+label+".lean"), "\n".join(lines)


def run(record):
    result = []
    for r, k in [(7, 7), (3, 9)]:
        z = short(r, k)
        path, text = data(z)
        if record:
            path.write_text(text, encoding="utf-8", newline="\n")
        check(path.read_text(encoding="utf-8") == text, path.name)
        for key in ("F", "T", "R", "U"):
            z[key] = digest(z[key])
        result.append(z)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    record = parser.parse_args().record
    compare(record, run(record), "short.json")
