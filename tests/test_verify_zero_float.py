import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import verify_zero_float as vzf


def test_ast_zero_float_gate():
    assert vzf.check_ast_gate() == (0, 0, 0)


def test_theorem_1_deg4_ncsos_and_su3_record():
    res = vzf.verify_theorem_1()
    assert "-885923656/85766121" in res["cert_C1_su3_floor"]


def test_theorem_2_tetrahedral_separation_and_u27_barrier():
    res = vzf.verify_theorem_2()
    assert "16/9" in res["su2_twisted_tet"]
    assert "-201368/19683" in res["u27_barrier"]
    assert "-70921/6912" in res["u128_tet_barrier"]


def test_theorem_3_universal_star_and_d3_su2():
    res = vzf.verify_theorem_3()
    assert "28/28" in res["d3_bernstein"]


def test_theorem_4_rank3_breakdown():
    res = vzf.verify_theorem_4()
    assert "-54532096/14348907" in res["su3_tet_defect"]
