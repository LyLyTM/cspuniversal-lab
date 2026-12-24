import unittest
from itertools import combinations, product

from cspuniversallab.core import (
    Instance, affine_constraints, affine_solutions, arc_consistency,
    census_instances, diff_rel, eq_rel, generic_ac, generic_sac,
    generic_verdict, has_polymorphism, le_rel, lt_rel, majority_ops,
    maltsev_ops, minority_ops, neq_rel, oracle_sat, oracle_solutions,
    path_consistency, polymorphism_census, preserved_relations,
    relation_has_polymorphism, run_algorithm, semilattice_ops, singleton_ac,
    sum_rel, verdict,
)


def complete(d, n, mask):
    return Instance(d, n, {e: mask for e in combinations(range(n), 2)})


class TestRelations(unittest.TestCase):
    def test_named_relations(self):
        self.assertEqual(bin(neq_rel(3)).count("1"), 6)
        self.assertEqual(bin(le_rel(3)).count("1"), 6)
        self.assertEqual(bin(lt_rel(3)).count("1"), 3)
        self.assertEqual(bin(eq_rel(3)).count("1"), 3)
        self.assertEqual(bin(diff_rel(3, 1)).count("1"), 3)
        self.assertEqual(bin(sum_rel(3, 0)).count("1"), 3)

    def test_polymorphism_named(self):
        # <= có majority (trung vị) và semilattice (min/max)
        self.assertTrue(relation_has_polymorphism(3, le_rel(3), 3, majority_ops(3)))
        self.assertTrue(relation_has_polymorphism(3, le_rel(3), 2, semilattice_ops(3)))
        # diff/sum affine có minority x-y+z
        self.assertTrue(relation_has_polymorphism(3, diff_rel(3, 1), 3, minority_ops(3)))
        self.assertTrue(relation_has_polymorphism(3, sum_rel(3, 0), 3, minority_ops(3)))
        # != miền 3 (tô màu đồ thị) không có majority/minority/semilattice
        self.assertFalse(relation_has_polymorphism(3, neq_rel(3), 3, majority_ops(3)))
        self.assertFalse(relation_has_polymorphism(3, neq_rel(3), 3, minority_ops(3)))
        self.assertFalse(relation_has_polymorphism(3, neq_rel(3), 2, semilattice_ops(3)))
        # != miền 2 có minority (xor)
        self.assertTrue(relation_has_polymorphism(2, neq_rel(2), 3, minority_ops(2)))

    def test_polymorphism_census_d3_counts(self):
        maj = polymorphism_census(3, "majority")
        cmaj = polymorphism_census(3, "conservative_majority")
        mino = polymorphism_census(3, "minority")
        malt = polymorphism_census(3, "maltsev")
        semi = polymorphism_census(3, "semilattice")
        self.assertEqual(bin(maj).count("1"), 452)
        self.assertEqual(bin(mino).count("1"), 116)
        self.assertEqual(bin(semi).count("1"), 458)
        self.assertEqual(maj, cmaj)
        self.assertEqual(mino, malt)
        self.assertEqual(mino & ~maj, 0)
        self.assertEqual(512 - bin(maj | semi).count("1"), 30)
        # fast backtracking khớp kiểm tra trực tiếp trên mẫu xác định
        for r in range(0, 512, 37):
            self.assertEqual(has_polymorphism(3, r, "majority"),
                             relation_has_polymorphism(3, r, 3, majority_ops(3)))

    def test_bitset_census_matches_direct_d2(self):
        maj = preserved_relations(2, 3, majority_ops(2))
        for r in range(16):
            self.assertEqual(bool(maj >> r & 1),
                             relation_has_polymorphism(2, r, 3, majority_ops(2)))


class TestAlgorithms(unittest.TestCase):
    def test_triangle_neq_d2_ac_fails_sac_decides(self):
        inst = complete(2, 3, neq_rel(2))
        self.assertEqual(oracle_solutions(inst), [])
        self.assertEqual(run_algorithm(inst, "ac")[0], "undecided")
        self.assertEqual(run_algorithm(inst, "sac")[0], "unsat")
        self.assertEqual(run_algorithm(inst, "pc")[0], "unsat")

    def test_k4_neq_d3_sac_and_pc_fail_spc_decides(self):
        # PC mở rộng một cặp tới từng biến thứ ba riêng lẻ được (giá trị còn
        # lại duy nhất) nên không thấy mâu thuẫn; Singl(PC) mới quyết được.
        inst = complete(3, 4, neq_rel(3))
        self.assertEqual(oracle_solutions(inst), [])
        self.assertEqual(run_algorithm(inst, "ac")[0], "undecided")
        self.assertEqual(run_algorithm(inst, "sac")[0], "undecided")
        self.assertEqual(run_algorithm(inst, "pc")[0], "undecided")
        self.assertEqual(run_algorithm(inst, "spc")[0], "unsat")

    def test_sat_singleton_verdict(self):
        inst = complete(3, 3, eq_rel(3))
        # AC không tỉa được gì: mọi giá trị đều có support, chưa quyết
        self.assertEqual(run_algorithm(inst, "ac")[0], "undecided")
        self.assertEqual(len(oracle_solutions(inst)), 3)

    def test_soundness_small_census(self):
        edges = list(combinations(range(3), 2))
        insts = [Instance(2, 3, dict(zip(edges, masks)))
                 for masks in product(range(16), repeat=3)]
        stats = census_instances(insts, ["ac", "sac", "pc", "spc"])
        self.assertEqual(stats["_total"], 4096)
        for name in ("ac", "sac", "pc", "spc"):
            self.assertEqual(stats[name]["false_verdict"], 0)
            self.assertEqual(stats[name]["pruned_solution_values"], 0)
        # SAC/PC quyết định ít nhất bằng AC
        for name in ("sac", "pc", "spc"):
            decided = stats[name]["decided_sat"] + stats[name]["decided_unsat"]
            ac_decided = stats["ac"]["decided_sat"] + stats["ac"]["decided_unsat"]
            self.assertGreaterEqual(decided, ac_decided)
        # số census ghim: AC trượt 4 unsat, SAC/PC/SPC trượt 0
        self.assertEqual(stats["_unsat"], 1699)
        self.assertEqual(stats["ac"]["undecided_unsat"], 4)
        for name in ("sac", "pc", "spc"):
            self.assertEqual(stats[name]["undecided_unsat"], 0)
        # SAC và PC trùng verdict từng instance trong census này
        for inst in insts:
            self.assertEqual(run_algorithm(inst, "sac")[0],
                             run_algorithm(inst, "pc")[0])

    def test_oracle_sat_matches_brute(self):
        edges = list(combinations(range(4), 2))
        for g in range(64):
            inst = Instance(3, 4, {e: neq_rel(3) for k, e in enumerate(edges)
                                   if g >> k & 1})
            self.assertEqual(oracle_sat(inst), bool(oracle_solutions(inst)))


class TestAffine(unittest.TestCase):
    def test_gauss_matches_brute(self):
        for p, n in [(2, 4), (3, 4)]:
            eqs = [((1, 1, 1, 0), 1), ((1, 0, 1, 1), 0), ((0, 1, 1, 1), 1)]
            sols = affine_solutions(p, n, eqs)
            brute = [a for a in product(range(p), repeat=n)
                     if all(sum(c * v for c, v in zip(coeffs, a)) % p == rhs
                            for coeffs, rhs in eqs)]
            self.assertEqual(sorted(sols), sorted(brute))

    def test_affine_unsat_ac_misses(self):
        # x+y+z=0, x+y+w=1, z-w=... hệ vô nghiệm mà AC từng ràng buộc không thấy
        p, n = 3, 4
        eqs = [((1, 1, 1, 0), 0), ((1, 1, 0, 1), 1), ((0, 0, 1, 2), 0)]
        # z + 2w = 0 tức z = w; hai phương trình đầu cho z - w = -1: vô nghiệm
        self.assertEqual(affine_solutions(p, n, eqs), [])
        cons = affine_constraints(p, n, eqs)
        doms, wipe = generic_ac(p, n, cons)
        self.assertFalse(wipe)
        self.assertEqual(generic_verdict(doms, wipe), "undecided")

    def test_affine_census_z3_m3_counts(self):
        p, n, m = 3, 4, 3
        eqs = [(c, rhs) for c in product(range(2), repeat=n)
               if sum(c) >= 2 for rhs in range(p)]
        total = unsat = sac_missed = 0
        for system in combinations(eqs, m):
            sols = affine_solutions(p, n, list(system))
            cons = affine_constraints(p, n, list(system))
            doms, wipe, _ = generic_sac(p, n, cons)
            total += 1
            unsat += not sols
            sac_missed += generic_verdict(doms, wipe) == "undecided" and not sols
        self.assertEqual((total, unsat, sac_missed), (5456, 1055, 401))


if __name__ == "__main__":
    unittest.main()
