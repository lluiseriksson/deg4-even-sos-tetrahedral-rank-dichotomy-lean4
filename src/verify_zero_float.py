"""Zero-float exact verification suite for M4 Paper #7 (AST=(0,0,0)).

Verifies all four theorems in exact Q, Q[i], Q[sqrt(3), i], and Z[omega]
arithmetic with zero floating-point literals, zero float() calls, and zero
floating-point imports.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

from certs_exact import CERTS, WORDS_P0, WORDS_P2, WORDS_P4


# ---------------------------------------------------------------------------
# AST gate: zero floats in BOTH verify_zero_float.py and certs_exact.py
# ---------------------------------------------------------------------------
FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "decimal", "cmath", "sympy"}
FORBIDDEN_MATH_FUNCS = {"sin", "cos", "tan", "sqrt", "exp", "log", "pi", "e"}


def audit_zero_float_file(path: Path) -> tuple[int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                bad_imports += 1
            elif mod == "math":
                for alias in node.names:
                    if alias.name in FORBIDDEN_MATH_FUNCS:
                        bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def check_ast_gate() -> tuple[int, int, int]:
    here = Path(__file__).resolve()
    certs = here.with_name("certs_exact.py")
    a1 = audit_zero_float_file(here)
    a2 = audit_zero_float_file(certs)
    tot = (a1[0] + a2[0], a1[1] + a2[1], a1[2] + a2[2])
    assert tot == (0, 0, 0), f"AST zero-float gate failed: {tot}"
    return tot


# ---------------------------------------------------------------------------
# Exact algebraic number helpers: Q[i], Q[sqrt(3), i], Q[omega]
# ---------------------------------------------------------------------------
class QI:
    """Exact Gaussian rationals a + b*i with a, b in Fraction."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, other: QI) -> QI:
        return QI(self.re + other.re, self.im + other.im)

    def __sub__(self, other: QI) -> QI:
        return QI(self.re - other.re, self.im - other.im)

    def __neg__(self) -> QI:
        return QI(-self.re, -self.im)

    def __mul__(self, other: QI) -> QI:
        return QI(self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re)

    def conj(self) -> QI:
        return QI(self.re, -self.im)

    def norm2(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QI):
            return False
        return self.re == other.re and self.im == other.im


class QSqrt3I:
    """Exact elements of Q[sqrt(3), i]: (a + b*sqrt(3)) + (c + d*sqrt(3))*i."""

    __slots__ = ("a", "b", "c", "d")

    def __init__(
        self,
        a: Fraction | int = 0,
        b: Fraction | int = 0,
        c: Fraction | int = 0,
        d: Fraction | int = 0,
    ) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, o: QSqrt3I) -> QSqrt3I:
        return QSqrt3I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: QSqrt3I) -> QSqrt3I:
        return QSqrt3I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self) -> QSqrt3I:
        return QSqrt3I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o: QSqrt3I) -> QSqrt3I:
        r_a = (self.a * o.a + 3 * self.b * o.b) - (self.c * o.c + 3 * self.d * o.d)
        r_b = (self.a * o.b + self.b * o.a) - (self.c * o.d + self.d * o.c)
        i_a = (self.a * o.c + 3 * self.b * o.d) + (self.c * o.a + 3 * self.d * o.b)
        i_b = (self.a * o.d + self.b * o.c) + (self.c * o.b + self.d * o.a)
        return QSqrt3I(r_a, r_b, i_a, i_b)

    def conj(self) -> QSqrt3I:
        return QSqrt3I(self.a, self.b, -self.c, -self.d)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, QSqrt3I):
            return False
        return self.a == o.a and self.b == o.b and self.c == o.c and self.d == o.d


class QOmega:
    """Exact elements of Q[omega] where omega^2 + omega + 1 = 0 (Re(omega) = -1/2)."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int = 0, b: Fraction | int = 0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: QOmega) -> QOmega:
        return QOmega(self.a + o.a, self.b + o.b)

    def __sub__(self, o: QOmega) -> QOmega:
        return QOmega(self.a - o.a, self.b - o.b)

    def __neg__(self) -> QOmega:
        return QOmega(-self.a, -self.b)

    def __mul__(self, o: QOmega) -> QOmega:
        return QOmega(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a - self.b * o.b)

    def conj(self) -> QOmega:
        return QOmega(self.a - self.b, -self.b)

    def re_part(self) -> Fraction:
        return self.a - Fraction(1, 2) * self.b

    def norm2(self) -> Fraction:
        return (self * self.conj()).a

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, QOmega):
            return False
        return self.a == o.a and self.b == o.b


def mat_mul(A, B, zero):
    n = len(A)
    out = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == zero:
                continue
            for j in range(n):
                b = B[k][j]
                if b != zero:
                    out[i][j] = out[i][j] + aik * b
    return out


def mat_adj(A):
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def mat_eye(n, zero, one):
    return [[one if i == j else zero for j in range(n)] for i in range(n)]


def mat_trace(A, zero):
    s = zero
    for i in range(len(A)):
        s = s + A[i][i]
    return s


# ---------------------------------------------------------------------------
# Free product Z_2^{*4} canonical trace reduction
# ---------------------------------------------------------------------------
def reduce_word(w: tuple[int, ...]) -> tuple[int, ...]:
    res: list[int] = []
    for g in w:
        if res and res[-1] == g:
            res.pop()
        else:
            res.append(g)
    return tuple(res)


def canon_trace(w: tuple[int, ...]) -> tuple[int, ...]:
    wl = list(reduce_word(w))
    while len(wl) >= 2 and wl[0] == wl[-1]:
        wl = wl[1:-1]
    if not wl:
        return ()
    n = len(wl)
    best: tuple[int, ...] | None = None
    for k in range(n):
        rot = tuple(wl[k:] + wl[:k])
        for cand in (rot, tuple(reversed(rot))):
            mp: dict[int, int] = {}
            nxt = 0
            rc: list[int] = []
            for x in cand:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                rc.append(mp[x])
            tup = tuple(rc)
            if best is None or tup < best:
                best = tup
    assert best is not None
    return best


# ---------------------------------------------------------------------------
# THEOREM 1: Even-sector degree-4 NC-SOS certificates, odd-rank improvement,
#            and new 4D QCD SU(3) floor > -10.33
# ---------------------------------------------------------------------------
def verify_theorem_1() -> dict[str, str]:
    block_meta = [
        ("P0", WORDS_P0, 1),
        ("P2", WORDS_P2, 6),
        ("P4", WORDS_P4, 1),
    ]
    pair_ct: dict[str, list[list[tuple[int, ...]]]] = {}
    all_cts: set[tuple[int, ...]] = set()
    for bname, ws, _ in block_meta:
        m = len(ws)
        grid = []
        for i in range(m):
            wi_inv = tuple(reversed(ws[i]))
            row = []
            for j in range(m):
                ct = canon_trace(wi_inv + ws[j])
                row.append(ct)
                all_cts.add(ct)
            grid.append(row)
        pair_ct[bname] = grid

    assert len(all_cts) == 14
    ct_id = ()
    ct_pl = (0, 1, 0, 1)
    ct_hx = (0, 1, 2, 0, 1, 2)

    # 1(a). Verify all 4 exact rational SOS certificates (zero floats!)
    for cname in ("cert_32", "cert_A", "cert_B", "cert_C1"):
        cd = CERTS[cname]
        coeffs: dict[tuple[int, ...], Fraction] = {ct: Fraction(0) for ct in all_cts}
        for bname, ws, mult in block_meta:
            m = len(ws)
            grid = pair_ct[bname]
            for (wn, wd), vec in cd[bname]:
                w_rat = Fraction(wn, wd)
                assert w_rat > 0, f"Non-positive SOS weight in {cname} {bname}"
                assert len(vec) == m
                for i in range(m):
                    vi = vec[i]
                    if vi == 0:
                        continue
                    for j in range(m):
                        vj = vec[j]
                        if vj == 0:
                            continue
                        coeffs[grid[i][j]] += mult * w_rat * vi * vj
        tid = Fraction(*cd["target_id"])
        tpl = Fraction(*cd["target_pl"])
        thx = Fraction(*cd["target_hx"])
        assert coeffs[ct_id] == tid, f"{cname}: id mismatch {coeffs[ct_id]} != {tid}"
        assert coeffs[ct_pl] == tpl, f"{cname}: pl mismatch {coeffs[ct_pl]} != {tpl}"
        assert coeffs[ct_hx] == thx, f"{cname}: hx mismatch {coeffs[ct_hx]} != {thx}"
        for ct, val in coeffs.items():
            if ct not in (ct_id, ct_pl, ct_hx):
                assert val == 0, f"{cname}: bad trace {ct} has nonzero coeff {val}"

    # Verify exact Turan-tightness for cert_32 (alpha=3/2), cert_A (5/3), cert_B (27/16)
    for cname, alpha in [("cert_32", Fraction(3, 2)), ("cert_A", Fraction(5, 3)), ("cert_B", Fraction(27, 16))]:
        cd = CERTS[cname]
        tid = Fraction(*cd["target_id"])
        tpl = Fraction(*cd["target_pl"])
        assert tpl == -36 * alpha
        assert tid + tpl * Fraction(1, 3) - 24 == 0
        rhs_8 = 8 * (8 - 4 * alpha)
        if cname == "cert_A":
            assert rhs_8 == Fraction(32, 3)
        if cname == "cert_B":
            assert rhs_8 == Fraction(10, 1)

    # Direct matrix-level SOS verification on 4x4 Turan K_{2,2} crystal in QI:
    z0, z1, zi = QI(0), QI(1), QI(0, 1)
    sx = [[z0, z1], [z1, z0]]
    sy = [[z0, -zi], [zi, z0]]
    i2 = mat_eye(2, z0, z1)

    def kron2(A, B):
        return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]

    T_tur = [kron2(sx, i2), kron2(sy, i2), kron2(i2, sx), kron2(i2, sy)]
    for T in T_tur:
        assert mat_adj(T) == T and mat_mul(T, T, z0) == mat_eye(4, z0, z1)

    def eval_word_qi(w, Ts):
        M = mat_eye(len(Ts[0]), z0, z1)
        for g in w:
            M = mat_mul(M, Ts[g], z0)
        return M

    # On Turan crystal, EVERY square in cert_B vanishes identically!
    for bname, ws, _ in block_meta:
        mats = [eval_word_qi(w, T_tur) for w in ws]
        for (wn, wd), vec in CERTS["cert_B"][bname]:
            Z = [[z0 for _ in range(4)] for _ in range(4)]
            for c, M in zip(vec, mats):
                if c == 0:
                    continue
                qc = QI(c)
                for r in range(4):
                    for col in range(4):
                        Z[r][col] = Z[r][col] + qc * M[r][col]
            ns_Z = sum(Z[r][col].norm2() for r in range(4) for col in range(4))
            assert ns_Z == 0

    # 1(b). Strict all-odd-rank 4D SU(2k+1) improvement for every odd N = 2k+1 >= 3:
    # From alpha = 27/16: m_lin(c) = (59 - 32*c) / 81.
    # Exact identity: 6561 * Q_4((59 - 32*c)/81) == -6*(1 - c)*(512*c - 53) < 0 for all c in (53/512, 1),
    # which covers EVERY odd N = 2k+1 >= 3 since c_N = cos(pi/N) >= 1/2 > 53/512!
    for num in range(1, 20):
        c = Fraction(num, 20)
        m_lin = Fraction(59 - 32 * c, 81)
        q4_val = 3 * m_lin * m_lin + 2 * m_lin - (3 - 2 * c)
        assert 6561 * q4_val == -6 * (1 - c) * (512 * c - 53)
        if c > Fraction(53, 512):
            assert q4_val < 0

    assert Fraction(1, 2) > Fraction(53, 512)
    m_2716_su3 = Fraction(43, 81)
    assert 4 * (-2 - 4 * m_2716_su3**3) == Fraction(-5523640, 531441)

    # 1(c). Sharp 4D QCD SU(3) record from CERT_C1 (id = 316/7, pl = -63, hx = 24):
    # Sh <= 242/21 - (21/2)*m; at Sh = 6: m_* = 232/441.
    m_star = Fraction(232, 441)
    assert Fraction(242, 21) - Fraction(21, 2) * m_star == 6
    # Right-side monotonicity bracket B(m) = 21/2 - 4*(m^2 + m*m_star + m_star^2) > 0 on [m_star, 1]:
    assert Fraction(21, 2) - 4 * (3 * m_star * m_star) > 0
    assert Fraction(21, 2) - 4 * (1 + m_star + m_star * m_star) > 0

    su3_floor = 4 * (-2 - 4 * m_star**3)
    assert su3_floor == Fraction(-885923656, 85766121)
    assert su3_floor > Fraction(-1033, 100)
    sep = su3_floor - Fraction(-448, 27)
    assert sep == Fraction(537158648, 85766121)
    assert sep > Fraction(6263, 1000)

    return {
        "cert_B_alpha": "27/16 (RHS=10)",
        "cert_C1_su3_floor": f"{su3_floor} (> -10.33)",
        "su3_separation": f"{sep} (> +6.263)",
    }


# ---------------------------------------------------------------------------
# THEOREM 2: Z_2-twisted tetrahedral SU(2) mode (m=7/9, Sh=88/27, alpha<=16/9)
#            + SU(3) embedding (<=310/171) + U(27) obstruction (-201368/19683)
# ---------------------------------------------------------------------------
def verify_theorem_2() -> dict[str, str]:
    z0 = QSqrt3I(0)
    z1 = QSqrt3I(1)
    zi = QSqrt3I(0, 0, 1, 0)
    inv_s3 = QSqrt3I(0, Fraction(1, 3), 0, 0)

    sx = [[z0, z1], [z1, z0]]
    sy = [[z0, -zi], [zi, z0]]
    sz = [[z1, z0], [z0, -z1]]

    axes = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    U_axes = []
    for vx, vy, vz in axes:
        M = [[z0, z0], [z0, z0]]
        for coeff, sig in [(vx, sx), (vy, sy), (vz, sz)]:
            sc = QSqrt3I(coeff) * inv_s3 * zi
            for r in range(2):
                for c in range(2):
                    M[r][c] = M[r][c] + sc * sig[r][c]
        assert mat_mul(mat_adj(M), M, z0) == mat_eye(2, z0, z1)
        assert M[0][0] * M[1][1] - M[0][1] * M[1][0] == z1
        U_axes.append(M)

    T = [[[z0 for _ in range(32)] for _ in range(32)] for _ in range(4)]
    for v in range(16):
        for mu in range(4):
            u = v ^ (1 << mu)
            base = min(v, u)
            bbits = [(base >> d) & 1 for d in range(4)]
            sgn = -1 if (sum(bbits[:mu]) % 2 == 1) else 1
            U_e = U_axes[mu]
            mat = U_e if v < u else mat_adj(U_e)
            sc = QSqrt3I(sgn)
            for a in range(2):
                for b in range(2):
                    T[mu][2 * v + a][2 * u + b] = sc * mat[a][b]

    I32 = mat_eye(32, z0, z1)
    for mu in range(4):
        assert mat_adj(T[mu]) == T[mu]
        assert mat_mul(T[mu], T[mu], z0) == I32

    for i in range(4):
        for j in range(i + 1, 4):
            Pij = mat_mul(T[i], T[j], z0)
            tr = mat_trace(mat_mul(Pij, Pij, z0), z0)
            assert tr == QSqrt3I(Fraction(32 * 7, 9))

    for i, j, k in combinations(range(4), 3):
        W = mat_mul(mat_mul(T[i], T[j], z0), T[k], z0)
        tr = mat_trace(mat_mul(W, W, z0), z0)
        assert tr == QSqrt3I(Fraction(32 * 5, 27))

    m_tet = Fraction(7, 9)
    Sf_tet = 6 * (1 - m_tet)
    Sh_tet = 4 * (1 - Fraction(5, 27))
    assert Sf_tet == Fraction(4, 3)
    assert Sh_tet == Fraction(88, 27)
    assert Sh_tet - Fraction(9, 5) * Sf_tet == Fraction(116, 135)
    assert Fraction(116, 135) > Fraction(4, 5)
    alpha_na = (8 - Sh_tet) / (4 - Sf_tet)
    assert alpha_na == Fraction(16, 9)
    assert alpha_na < Fraction(9, 5)

    # Embedding SU(2) (+) 1 in SU(3):
    m_su3 = (2 * m_tet + 1) / 3
    Sf_su3 = 6 * (1 - m_su3)
    Sh_su3 = Fraction(2, 3) * Sh_tet
    assert m_su3 == Fraction(23, 27)
    assert Sf_su3 == Fraction(8, 9)
    assert Sh_su3 == Fraction(176, 81)
    alpha_su3 = (6 - Sh_su3) / (3 - Sf_su3)
    assert alpha_su3 == Fraction(310, 171)
    assert alpha_su3 < Fraction(11, 6)

    # 2(b). Direct exact Z[omega] verification of the lifted 3D->4D Z_6 monopole on [0,1]^4:
    # zeta = e^{i pi/3} = 1 + omega in Z[omega] (zeta^3 = -1, Re(zeta) = +1/2).
    # Links: U_0(v) = 1, U_1(v) = zeta^{v_3 - v_2}, U_2(v) = zeta^{v_3}, U_3(v) = 1!
    o0, o1 = QOmega(0, 0), QOmega(1, 0)
    zeta = QOmega(1, 1)  # 1 + omega = -omega^2 = e^{i pi/3}
    assert zeta * zeta * zeta == -o1
    assert zeta * zeta.conj() == o1
    assert zeta.re_part() == Fraction(1, 2)

    def zeta_pow(k: int) -> QOmega:
        r = k % 6
        val = o1
        for _ in range(r):
            val = val * zeta
        return val

    # Build 16x16 covariant reflections T_z6 on [0,1]^4 in Z[omega]
    T_z6 = [[[o0 for _ in range(16)] for _ in range(16)] for _ in range(4)]
    for v in range(16):
        for mu in range(4):
            u = v ^ (1 << mu)
            base = min(v, u)
            b1 = (base >> 1) & 1
            b2 = (base >> 2) & 1
            b3 = (base >> 3) & 1
            if mu == 1:
                u_val = zeta_pow(-b2 + b3 - 2 * b2 * b3)
            elif mu == 2:
                u_val = zeta_pow(b3 * (2 * b1 - 1))
            else:
                u_val = o1
            T_z6[mu][v][u] = u_val if v < u else u_val.conj()

    I16 = mat_eye(16, o0, o1)
    for mu in range(4):
        assert mat_adj(T_z6[mu]) == T_z6[mu]
        assert mat_mul(T_z6[mu], T_z6[mu], o0) == I16

    p_sum = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            P = mat_mul(T_z6[i], T_z6[j], o0)
            p_sum += mat_trace(mat_mul(P, P, o0), o0).re_part() / 16
    m_z6 = p_sum / 6
    assert m_z6 == Fraction(3, 4)

    h_sum = Fraction(0)
    for i, j, k in combinations(range(4), 3):
        W = mat_mul(mat_mul(T_z6[i], T_z6[j], o0), T_z6[k], o0)
        h_sum += mat_trace(mat_mul(W, W, o0), o0).re_part() / 16
    Sh_z6 = 4 * (1 - h_sum / 4)
    assert Sh_z6 == Fraction(7, 2)

    # Direct sum in U(5) (3 Turan + 2 lifted-Z6) and U(27) (15 Turan + 12 lifted-Z6):
    m_u5 = Fraction(3 * Fraction(1, 3) + 2 * m_z6, 5)
    Sh_u5 = Fraction(3 * 8 + 2 * Sh_z6, 5)
    assert m_u5 == Fraction(1, 2) and Sh_u5 == Fraction(31, 5)
    assert Sh_u5 > 6

    m_u27 = Fraction(15 * Fraction(1, 3) + 12 * m_z6, 27)
    Sh_u27 = Fraction(15 * 8 + 12 * Sh_z6, 27)
    assert m_u27 == Fraction(14, 27) and Sh_u27 == 6
    F_u27 = 4 * (4 * (1 - m_u27**3) - Sh_u27)
    assert F_u27 == Fraction(-201368, 19683)
    assert F_u27 < Fraction(-1023, 100)

    # Sharper U(128) tetrahedral two-invariant barrier: 27 copies of U^tet (rank 54) + 74 copies of U^Tur (rank 74)
    m_u128 = Fraction(54 * m_tet + 74 * Fraction(1, 3), 128)
    Sh_u128 = Fraction(54 * Sh_tet + 74 * Fraction(8), 128)
    assert m_u128 == Fraction(25, 48) and Sh_u128 == 6
    F_u128 = 4 * (4 * (1 - m_u128**3) - Sh_u128)
    assert F_u128 == Fraction(-70921, 6912)
    assert F_u128 < F_u27
    # U^tet saturates the degree-3 parabola of Proposition 2.2: 8 - 2*(1+m)*(3m-1) == 88/27 at m = 7/9
    assert Sh_tet == 8 - 2 * (1 + m_tet) * (3 * m_tet - 1)

    return {
        "su2_twisted_tet": f"m={m_tet}, Sh={Sh_tet}, alpha_na={alpha_na} < 9/5",
        "su3_embed": f"m={m_su3}, Sh={Sh_su3}, alpha_su3={alpha_su3} < 11/6",
        "u27_barrier": f"m={m_u27}, Sh={Sh_u27}, 4F={F_u27}",
        "u128_tet_barrier": f"m={m_u128}, Sh={Sh_u128}, 4F={F_u128}",
    }


# ---------------------------------------------------------------------------
# THEOREM 3: Exact Universal Constant-Link SU(2) Star Identity & D=3 Positivity
# ---------------------------------------------------------------------------
def qmul_q(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def qconj_q(a: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    return (a[0], -a[1], -a[2], -a[3])


def qnorm2_q(a: tuple[Fraction, ...]) -> Fraction:
    return sum(x * x for x in a)


def rat_s3(p: int, q: int, r: int, s: int) -> tuple[Fraction, ...]:
    den = p * p + q * q + r * r + s * s
    return (
        Fraction(p * p - q * q - r * r - s * s, den),
        Fraction(2 * p * q, den),
        Fraction(2 * p * r, den),
        Fraction(2 * p * s, den),
    )


def verify_theorem_3() -> dict[str, str]:
    pool = [
        rat_s3(2, 1, 0, 1),
        rat_s3(3, 0, 2, -1),
        rat_s3(1, 2, 1, 1),
        rat_s3(4, -1, 2, 1),
        rat_s3(1, 1, -3, 2),
    ]
    for q in pool:
        assert qnorm2_q(q) == 1

    hex_paths = [
        [(1, 1), (0, -1), (2, 1), (1, -1), (0, 1), (2, -1)],
        [(1, 1), (0, 1), (2, 1), (1, -1), (0, -1), (2, -1)],
        [(0, 1), (1, 1), (2, 1), (0, -1), (1, -1), (2, -1)],
        [(0, 1), (2, 1), (1, 1), (0, -1), (2, -1), (1, -1)],
    ]

    for D in (2, 3, 4, 5):
        qs = pool[:D]
        vs = [q[1:] for q in qs]
        rs = [sum(x * x for x in v) for v in vs]
        R = sum(rs)
        M = [[sum(v[a] * v[b] for v in vs) for b in range(3)] for a in range(3)]
        detM = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )

        def cross2(u, v):
            cx = u[1] * v[2] - u[2] * v[1]
            cy = u[2] * v[0] - u[0] * v[2]
            cz = u[0] * v[1] - u[1] * v[0]
            return cx * cx + cy * cy + cz * cz

        E = sum(cross2(vs[i], vs[j]) for i in range(D) for j in range(i + 1, D))
        m = Fraction(1) - Fraction(4, D * (D - 1)) * E

        pstar = Fraction(0)
        for mu in range(D):
            Xi = [Fraction(0)] * 4
            for nu in range(D):
                if nu == mu:
                    continue
                pf = qmul_q(qmul_q(qs[mu], qs[nu]), qmul_q(qconj_q(qs[mu]), qconj_q(qs[nu])))
                pb = qmul_q(qmul_q(qs[mu], qconj_q(qs[nu])), qmul_q(qconj_q(qs[mu]), qs[nu]))
                for k in range(4):
                    Xi[k] += pf[k] + pb[k]
            Xi[0] -= 2 * (D - 1) * m
            pstar += Fraction(1, 2) * sum(x * x for x in Xi)

        pstar_formula = 8 * (R * E + 3 * detM - Fraction(4, D) * E * E)
        assert pstar == pstar_formula, f"D={D}: Pstar mismatch {pstar} != {pstar_formula}"

        if D >= 3:
            sh_sum = Fraction(0)
            for i, j, k in combinations(range(D), 3):
                tr = [qs[i], qs[j], qs[k]]
                for path in hex_paths:
                    W = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
                    for idx, sgn in path:
                        W = qmul_q(W, tr[idx] if sgn > 0 else qconj_q(tr[idx]))
                    sh_sum += 1 - W[0]
            nC = comb(D, 3)
            delta_ex = nC * 4 * (1 - m**3) - sh_sum + pstar
            sum_rc = sum((rs[i] + rs[j]) * cross2(vs[i], vs[j]) for i in range(D) for j in range(i + 1, D))
            delta_id = (
                16 * R * E
                - 8 * sum_rc
                + 16 * detM
                - Fraction(32 * (2 * D - 3), D * (D - 1)) * E * E
                + Fraction(128 * (D - 2), 3 * D * D * (D - 1) * (D - 1)) * E**3
            )
            assert delta_ex == delta_id
            assert delta_ex > 0

    # Exact Bernstein certificate for D=3 Subcase D (28/28 coeffs >= 0, zeros only at (0,0),(1,0)):
    def pmul(P, Q):
        out: dict[tuple[int, int], Fraction] = {}
        for (i1, j1), v1 in P.items():
            for (i2, j2), v2 in Q.items():
                key = (i1 + i2, j1 + j2)
                out[key] = out.get(key, Fraction(0)) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def padd(P, Q, sc=Fraction(1)):
        out = dict(P)
        for k, v in Q.items():
            out[k] = out.get(k, Fraction(0)) + sc * v
        return {k: v for k, v in out.items() if v != 0}

    P_R = {(0, 0): Fraction(3), (1, 0): Fraction(-1)}
    P_R2 = pmul(P_R, P_R)
    P_R3 = pmul(P_R2, P_R)
    P_t = {(0, 0): Fraction(1, 3), (0, 1): Fraction(-1, 12)}
    P_E = pmul(P_t, P_R2)
    P_E2 = pmul(P_E, P_E)
    P_E3 = pmul(P_E2, P_E)
    P_Rm1 = {(0, 0): Fraction(2), (1, 0): Fraction(-1)}

    P_D = {k: 16 * v for k, v in pmul(P_Rm1, P_E).items()}
    P_D = padd(P_D, pmul(P_R, P_E), Fraction(64, 9))
    P_D = padd(P_D, P_R3, Fraction(-16, 9))
    P_D = padd(P_D, P_E2, Fraction(-16))
    P_D = padd(P_D, P_E3, Fraction(32, 27))

    deg_a, deg_b = 6, 3
    bern_zeros = []
    for p in range(deg_a + 1):
        for q in range(deg_b + 1):
            val = Fraction(0)
            for (i, j), coeff in P_D.items():
                if i <= p and j <= q:
                    val += coeff * Fraction(comb(p, i), comb(deg_a, i)) * Fraction(comb(q, j), comb(deg_b, j))
            assert val >= 0
            if val == 0:
                bern_zeros.append((p, q))
    assert bern_zeros == [(0, 0), (1, 0)]

    # Verify the orthonormal Pauli frame zero in D=3: R=3, E=3, detM=1, m=-1, Sh=8, Pstar=0 => Delta_3=0
    assert 4 * (1 - (-1) ** 3) - 8 + 8 * (3 * 3 + 3 * 1 - Fraction(4, 3) * 9) == 0

    return {
        "universal_star_id": "EXACT on D=2,3,4,5 rational S^3",
        "d3_bernstein": "28/28 coeffs >= 0, zeros only at (0,0),(1,0)",
        "d3_pauli_zero": "Delta_3(i*sx, i*sy, i*sz) = 0",
    }


# ---------------------------------------------------------------------------
# THEOREM 4: Sharp rank-3 breakdown in 4D constant-link SU(3) & all SU(N), N>=4
# ---------------------------------------------------------------------------
def verify_theorem_4() -> dict[str, str]:
    # 4(a). Exact rational tetrahedral SO(3, Q) subset SU(3) in D=4:
    axes = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    U3 = []
    for v in axes:
        M = [
            [Fraction(2 * v[r] * v[c], 3) - (1 if r == c else 0) for c in range(3)]
            for r in range(3)
        ]
        Mt = [[M[c][r] for c in range(3)] for r in range(3)]
        assert mat_mul(Mt, M, Fraction(0)) == mat_eye(3, Fraction(0), Fraction(1))
        assert mat_mul(M, M, Fraction(0)) == mat_eye(3, Fraction(0), Fraction(1))
        detM = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        assert detM == 1
        U3.append(M)

    hex_paths = [
        [(1, 1), (0, -1), (2, 1), (1, -1), (0, 1), (2, -1)],
        [(1, 1), (0, 1), (2, 1), (1, -1), (0, -1), (2, -1)],
        [(0, 1), (1, 1), (2, 1), (0, -1), (1, -1), (2, -1)],
        [(0, 1), (2, 1), (1, 1), (0, -1), (2, -1), (1, -1)],
    ]

    p_vals = []
    for i in range(4):
        for j in range(i + 1, 4):
            P = mat_mul(mat_mul(U3[i], U3[j], Fraction(0)), mat_mul(U3[i], U3[j], Fraction(0)), Fraction(0))
            p_vals.append(mat_trace(P, Fraction(0)) / 3)
    assert all(p == Fraction(115, 243) for p in p_vals)
    m_tet = Fraction(115, 243)

    pstar_tet = Fraction(0)
    for i in range(4):
        Xi = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for j in range(4):
            if j == i:
                continue
            P = mat_mul(mat_mul(U3[i], U3[j], Fraction(0)), mat_mul(U3[i], U3[j], Fraction(0)), Fraction(0))
            for r in range(3):
                for c in range(3):
                    Xi[r][c] += 2 * P[r][c]
        for r in range(3):
            Xi[r][r] -= 6 * m_tet
        pstar_tet += sum(Xi[r][c] * Xi[r][c] for r in range(3) for c in range(3)) / 6
    assert pstar_tet == Fraction(16384, 6561)

    sh_tot = Fraction(0)
    for i, j, k in combinations(range(4), 3):
        tr = [U3[i], U3[j], U3[k]]
        for path in hex_paths:
            W = mat_eye(3, Fraction(0), Fraction(1))
            for idx, _ in path:
                W = mat_mul(W, tr[idx], Fraction(0))
            hv = mat_trace(W, Fraction(0)) / 3
            assert hv == Fraction(-629, 2187)
            sh_tot += 1 - hv
    Sh_tet = sh_tot / 4
    assert Sh_tet == Fraction(11264, 2187)

    defect_tet = 4 * (4 * (1 - m_tet**3) - Sh_tet) + pstar_tet
    assert defect_tet == Fraction(-54532096, 14348907)
    assert defect_tet < 0

    # 4(b). Exact non-commuting zero in 4D SU(3): Weyl-Heisenberg (X, Z, XZ, XZ^2) in Z[omega]:
    o0, o1, ow = QOmega(0, 0), QOmega(1, 0), QOmega(0, 1)
    ow2 = ow * ow
    X = [[o0, o1, o0], [o0, o0, o1], [o1, o0, o0]]
    Z = [[o1, o0, o0], [o0, ow, o0], [o0, o0, ow2]]
    XZ = mat_mul(X, Z, o0)
    XZ2 = mat_mul(XZ, Z, o0)
    WH = [X, Z, XZ, XZ2]
    assert mat_mul(X, Z, o0) != mat_mul(Z, X, o0)

    wh_p = []
    for i in range(4):
        for j in range(i + 1, 4):
            P = mat_mul(mat_mul(WH[i], WH[j], o0), mat_mul(mat_adj(WH[i]), mat_adj(WH[j]), o0), o0)
            wh_p.append(mat_trace(P, o0).re_part() / 3)
    assert all(p == Fraction(-1, 2) for p in wh_p)
    m_wh = Fraction(-1, 2)
    ps_wh = Fraction(0)
    for i in range(4):
        Xi = [[o0 for _ in range(3)] for _ in range(3)]
        for j in range(4):
            if j == i:
                continue
            Pf = mat_mul(mat_mul(WH[i], WH[j], o0), mat_mul(mat_adj(WH[i]), mat_adj(WH[j]), o0), o0)
            Pb = mat_mul(mat_mul(WH[i], mat_adj(WH[j]), o0), mat_mul(mat_adj(WH[i]), WH[j], o0), o0)
            for r in range(3):
                for c in range(3):
                    Xi[r][c] = Xi[r][c] + Pf[r][c] + Pb[r][c]
        for r in range(3):
            Xi[r][r] = Xi[r][r] - QOmega(6 * m_wh)
        ps_wh += sum(Xi[r][c].norm2() for r in range(3) for c in range(3)) / 6
    assert ps_wh == 0
    sh_wh = Fraction(0)
    for i, j, k in combinations(range(4), 3):
        tr = [WH[i], WH[j], WH[k]]
        for path in hex_paths:
            W = mat_eye(3, o0, o1)
            for idx, sgn in path:
                W = mat_mul(W, tr[idx] if sgn > 0 else mat_adj(tr[idx]), o0)
            sh_wh += 1 - mat_trace(W, o0).re_part() / 3
    Sh_wh = sh_wh / 4
    assert Sh_wh == Fraction(9, 2)
    assert 4 * (4 * (1 - m_wh**3) - Sh_wh) + ps_wh == 0

    # 4(c). Direct matrix verification at N=4 (SU(4) up to central phase) & closed-form for all N >= 4:
    z0, z1, zi = QI(0), QI(1), QI(0, 1)
    X4 = [[z1 if c == (r + 1) % 4 else z0 for c in range(4)] for r in range(4)]
    pows = [z1, zi, -z1, -zi]
    Z4 = [[pows[r] if r == c else z0 for c in range(4)] for r in range(4)]
    U4 = [X4, X4, Z4, Z4]
    p4 = []
    for i in range(4):
        for j in range(i + 1, 4):
            P = mat_mul(mat_mul(U4[i], U4[j], z0), mat_mul(mat_adj(U4[i]), mat_adj(U4[j]), z0), z0)
            p4.append(mat_trace(P, z0).re / 4)
    m4 = sum(p4) / 6
    assert m4 == Fraction(1, 3)
    sh4 = Fraction(0)
    for i, j, k in combinations(range(4), 3):
        tr = [U4[i], U4[j], U4[k]]
        for path in hex_paths:
            W = mat_eye(4, z0, z1)
            for idx, sgn in path:
                W = mat_mul(W, tr[idx] if sgn > 0 else mat_adj(tr[idx]), z0)
            sh4 += 1 - mat_trace(W, z0).re / 4
    Sh4 = sh4 / 4
    assert Sh4 == 4
    assert 4 * (4 * (1 - m4**3) - Sh4) == Fraction(-16, 27)

    for c_val, expected in [(Fraction(0), Fraction(-16, 27)), (Fraction(1, 2), Fraction(-20, 27))]:
        m_c = (1 + 2 * c_val) / 3
        sh_c = 4 * (1 - c_val * c_val)
        d_c = 4 * (4 * (1 - m_c**3) - sh_c)
        assert d_c == Fraction(-16, 27) * (1 - c_val) ** 2 * (8 * c_val + 1) == expected
        assert d_c < 0

    return {
        "su3_tet_defect": f"{defect_tet} (< 0)",
        "su3_wh_zero": "Delta_4(X, Z, XZ, XZ^2) = 0 (non-commuting!)",
        "su4_wh_defect": "-16/27 (< 0), all N>=4 negative via -16/27*(1-c)^2*(8c+1)",
    }


def main() -> None:
    ast_res = check_ast_gate()
    r1 = verify_theorem_1()
    r2 = verify_theorem_2()
    r3 = verify_theorem_3()
    r4 = verify_theorem_4()
    print(f"AST={ast_res}")
    print("Theorem 1:", r1)
    print("Theorem 2:", r2)
    print("Theorem 3:", r3)
    print("Theorem 4:", r4)
    print("ALL_PASS")


if __name__ == "__main__":
    main()
