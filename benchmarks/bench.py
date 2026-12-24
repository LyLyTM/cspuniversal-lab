"""Benchmark cspuniversal-lab: 10 bảng census exact.

Chạy: python3 -m benchmarks.bench
Mọi tỉ lệ in kèm phân số exact; chỉ thư viện chuẩn.
"""

import random
import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from cspuniversallab.core import (
    Instance, affine_constraints, affine_solutions, census_instances,
    diff_rel, eq_rel, frac, generic_ac, generic_sac, generic_verdict,
    le_rel, lt_rel, majority_ops, maltsev_ops, minority_ops, neq_rel,
    oracle_sat, oracle_solutions, polymorphism_census,
    preserved_relations,
    run_algorithm, semilattice_ops,
    sum_rel,
)


def pct(fr):
    return f"{float(fr) * 100:.2f}%"


def table1_polymorphisms():
    print("== Bảng 1: census đa hình mọi quan hệ nhị nguyên ==")
    classes = {}
    for d in (2, 3):
        maj = polymorphism_census(d, "majority")
        cmaj = polymorphism_census(d, "conservative_majority")
        mino = polymorphism_census(d, "minority")
        malt = polymorphism_census(d, "maltsev")
        semi = polymorphism_census(d, "semilattice")
        nrel = 1 << (d * d)
        any_wnu = maj | mino | semi
        classes[d] = (maj, mino, semi)
        print(f"d={d}: {nrel} quan hệ | majority {bin(maj).count('1')} "
              f"(conservative {bin(cmaj).count('1')}) | minority "
              f"{bin(mino).count('1')} | Maltsev {bin(malt).count('1')} | "
              f"semilattice {bin(semi).count('1')} | có ít nhất một "
              f"{bin(any_wnu).count('1')} | không có gì "
              f"{nrel - bin(any_wnu).count('1')}")
    # Schaefer d=2
    horn = preserved_relations(2, 2, [(0, 0, 0, 1)])
    dual = preserved_relations(2, 2, [(0, 1, 1, 1)])
    maj2, min2, _ = classes[2]
    valid0 = sum(1 << r for r in range(16) if r & 1)
    valid1 = sum(1 << r for r in range(16) if r >> 3 & 1)
    union = horn | dual | maj2 | min2 | valid0 | valid1
    print(f"Schaefer d=2: Horn(AND) {bin(horn).count('1')}, dual-Horn(OR) "
          f"{bin(dual).count('1')}, bijunctive(majority) {bin(maj2).count('1')}, "
          f"affine(minority) {bin(min2).count('1')}, 0-valid "
          f"{bin(valid0).count('1')}, 1-valid {bin(valid1).count('1')}, "
          f"hợp {bin(union).count('1')}/16")
    maj3, min3, semi3 = classes[3]
    none_by_size = Counter()
    for r in range(512):
        if not ((maj3 | min3 | semi3) >> r) & 1:
            none_by_size[bin(r).count("1")] += 1
    print("d=3 quan hệ không đa hình theo |R|:",
          dict(sorted(none_by_size.items())))
    cmaj3 = polymorphism_census(3, "conservative_majority")
    malt3 = polymorphism_census(3, "maltsev")
    print(f"d=3: tập majority == tập conservative-majority: {maj3 == cmaj3}; "
          f"tập minority == tập Maltsev: {min3 == malt3}; "
          f"minority subset majority: {min3 & ~maj3 == 0}")
    for label, bitset in [("majority", maj3), ("semilattice-only",
                           semi3 & ~maj3), ("none", ((1 << 512) - 1)
                           & ~(maj3 | semi3))]:
        rels = [r for r in range(512) if bitset >> r & 1]
        reflexive = sum(1 for r in rels
                        if any(r >> (a * 3 + a) & 1 for a in range(3)))
        print(f"  lớp {label}: {len(rels)} quan hệ, có cặp phản xạ (a,a): "
              f"{reflexive}")
    for name, mask in [("!=", neq_rel(3)), ("<=", le_rel(3)), ("<", lt_rel(3)),
                       ("=", eq_rel(3)), ("diff1", diff_rel(3, 1)),
                       ("sum0", sum_rel(3, 0))]:
        print(f"  {name}: majority={bool(maj3 >> mask & 1)} "
              f"minority={bool(min3 >> mask & 1)} "
              f"semilattice={bool(semi3 >> mask & 1)}")
    return classes


def report_census(label, stats, algorithms):
    total, sat, unsat = stats["_total"], stats["_sat"], stats["_unsat"]
    print(f"{label}: {total} instance, sat {sat}, unsat {unsat}")
    for name in algorithms:
        s = stats[name]
        decided = s["decided_sat"] + s["decided_unsat"]
        print(f"  {name}: quyết {decided}/{total} ({pct(frac(decided, total))}), "
              f"chưa quyết unsat {s['undecided_unsat']}/{unsat}, "
              f"chưa quyết sat {s['undecided_sat']}/{sat}, "
              f"verdict sai {s['false_verdict']}, tỉa nhầm giá trị nghiệm "
              f"{s['pruned_solution_values']}, giá trị thừa còn lại "
              f"{s['leftover_values']}, chi phí tổng {s['cost']}")


def table2_d2_mixed():
    print("\n== Bảng 2: census trọn d=2, n=3, đồ thị đầy đủ, quan hệ trộn ==")
    edges = list(combinations(range(3), 2))
    insts = [Instance(2, 3, dict(zip(edges, masks)))
             for masks in product(range(16), repeat=3)]
    stats = census_instances(insts, ["ac", "sac", "pc", "spc"])
    report_census("d=2 n=3 trộn", stats, ["ac", "sac", "pc", "spc"])
    agree = sum(1 for inst in insts
                if run_algorithm(inst, "sac")[0] == run_algorithm(inst, "pc")[0])
    print(f"  SAC và PC trùng verdict: {agree}/{len(insts)}")
    return stats


def table3_d3_single_relation(classes):
    print("\n== Bảng 3: census d=3, n=4, một quan hệ cho mọi cạnh, mọi đồ thị ==")
    maj3, min3, semi3 = classes[3]

    def class_of(r):
        if (maj3 >> r) & 1:
            return "majority"
        if (semi3 >> r) & 1:
            return "semilattice-only"
        return "none"

    edges4 = list(combinations(range(4), 2))
    agg = defaultdict(Counter)
    for r in range(512):
        cls = class_of(r)
        agg[cls]["relations"] += 1
        for g in range(1 << 6):
            edges = {e: r for k, e in enumerate(edges4) if g >> k & 1}
            inst = Instance(3, 4, edges)
            sols = oracle_solutions(inst)
            agg[cls]["total"] += 1
            agg[cls]["sat"] += bool(sols)
            for name in ("ac", "sac", "pc"):
                v, doms, cost = run_algorithm(inst, name)
                agg[cls][name + "_decided"] += v != "undecided"
                agg[cls][name + "_undec_unsat"] += v == "undecided" and not sols
                agg[cls][name + "_false"] += \
                    v != "undecided" and (v == "sat") != bool(sols)
    for cls in ("majority", "semilattice-only", "none"):
        a = agg[cls]
        unsat = a["total"] - a["sat"]
        print(f"{cls}: {a['relations']} quan hệ, {a['total']} instance, "
              f"unsat {unsat}")
        for name in ("ac", "sac", "pc"):
            print(f"  {name}: quyết {a[name + '_decided']}/{a['total']} "
                  f"({pct(frac(a[name + '_decided'], a['total']))}), "
                  f"chưa quyết unsat {a[name + '_undec_unsat']}/{unsat}, "
                  f"sai {a[name + '_false']}")
    return agg


def table4_d3_families_n5():
    print("\n== Bảng 4: d=3, n=5, họ quan hệ đặt tên, mọi đồ thị ==")
    families = [("!=", neq_rel(3)), ("<=", le_rel(3)), ("<", lt_rel(3)),
                ("=", eq_rel(3)), ("diff1", diff_rel(3, 1)),
                ("sum0", sum_rel(3, 0))]
    edges5 = list(combinations(range(5), 2))
    for name, mask in families:
        insts = []
        for g in range(1 << 10):
            edges = {e: mask for k, e in enumerate(edges5) if g >> k & 1}
            insts.append(Instance(3, 5, edges))
        stats = census_instances(insts, ["ac", "sac", "pc", "spc"])
        report_census(f"n=5 quan hệ {name}", stats, ["ac", "sac", "pc", "spc"])


def table5_counterexamples():
    print("\n== Bảng 5: thang phản ví dụ đặt tên ==")

    def complete(d, n, mask):
        return Instance(d, n, {e: mask for e in combinations(range(n), 2)})

    cases = [("K3 != d=2", complete(2, 3, neq_rel(2))),
             ("C5 != d=2", Instance(2, 5, {tuple(sorted((i, (i + 1) % 5))):
                                           neq_rel(2) for i in range(5)})),
             ("K4 != d=3", complete(3, 4, neq_rel(3))),
             ("K5 != d=3", complete(3, 5, neq_rel(3)))]
    wheel = {}
    for i in range(5):
        wheel[tuple(sorted((i, (i + 1) % 5)))] = neq_rel(3)
        wheel[tuple(sorted((i, 5)))] = neq_rel(3)
    cases.append(("bánh xe W5 != d=3 (vành C5 + trục)", Instance(3, 6, wheel)))
    for label, inst in cases:
        truth = "sat" if oracle_solutions(inst) else "unsat"
        verdicts = {name: run_algorithm(inst, name)[0]
                    for name in ("ac", "sac", "pc", "spc")}
        print(f"{label}: thật {truth} | " +
              " ".join(f"{k}={v}" for k, v in verdicts.items()))


def table6_affine():
    print("\n== Bảng 6: census hệ affine (proxy phía affine) ==")
    for p, n, m in [(3, 4, 3), (2, 5, 3), (3, 4, 4)]:
        eqs = []
        for coeffs in product(range(2), repeat=n):
            if sum(coeffs) >= 2:
                for rhs in range(p):
                    eqs.append((coeffs, rhs))
        cnt = Counter()
        for system in combinations(eqs, m):
            sols = affine_solutions(p, n, list(system))
            cons = affine_constraints(p, n, list(system))
            d_ac, w_ac = generic_ac(p, n, cons)
            d_sac, w_sac, _ = generic_sac(p, n, cons)
            cnt["total"] += 1
            cnt["sat"] += bool(sols)
            cnt["ac_decided"] += generic_verdict(d_ac, w_ac) != "undecided"
            cnt["sac_decided"] += generic_verdict(d_sac, w_sac) != "undecided"
            cnt["ac_undec_unsat"] += \
                generic_verdict(d_ac, w_ac) == "undecided" and not sols
            cnt["sac_undec_unsat"] += \
                generic_verdict(d_sac, w_sac) == "undecided" and not sols
        unsat = cnt["total"] - cnt["sat"]
        print(f"Z{p} n={n} m={m} phương trình (hệ số 0/1, support>=2): "
              f"{cnt['total']} hệ, unsat {unsat} | AC quyết "
              f"{cnt['ac_decided']} (chưa quyết unsat {cnt['ac_undec_unsat']}), "
              f"SAC quyết {cnt['sac_decided']} (chưa quyết unsat "
              f"{cnt['sac_undec_unsat']}), khử Gauss quyết {cnt['total']}")


def table7_scaling():
    print("\n== Bảng 7: thang quy mô đồ thị ngẫu nhiên xác định (seed cố định) ==")
    rng = random.Random(20261224)
    for name, mask in [("!=", neq_rel(3)), ("<=", le_rel(3)), ("diff1", diff_rel(3, 1))]:
        for n in (4, 6, 8, 10, 12):
            for density in (Fraction(1, 4), Fraction(1, 2)):
                cnt = Counter()
                for _ in range(200):
                    edges = {e: mask for e in combinations(range(n), 2)
                             if rng.random() < float(density)}
                    inst = Instance(3, n, edges)
                    is_sat = oracle_sat(inst)
                    cnt["total"] += 1
                    cnt["unsat"] += not is_sat
                    for alg in ("ac", "sac", "pc"):
                        v, doms, cost = run_algorithm(inst, alg)
                        cnt[alg + "_decided"] += v != "undecided"
                        cnt[alg + "_undec_unsat"] += v == "undecided" and not is_sat
                        cnt[alg + "_cost"] += cost
                line = (f"{name} n={n} mật độ {density}: "
                        f"unsat {cnt['unsat']}/{cnt['total']}")
                for alg in ("ac", "sac", "pc"):
                    line += (f" | {alg} quyết {cnt[alg + '_decided']} "
                             f"(chưa quyết unsat {cnt[alg + '_undec_unsat']}, "
                             f"chi phí TB {frac(cnt[alg + '_cost'], cnt['total'])})")
                print(line)


def main():
    t0 = time.time()
    classes = table1_polymorphisms()
    print(f"[{time.time() - t0:.1f}s]")
    table2_d2_mixed()
    print(f"[{time.time() - t0:.1f}s]")
    table3_d3_single_relation(classes)
    print(f"[{time.time() - t0:.1f}s]")
    table4_d3_families_n5()
    print(f"[{time.time() - t0:.1f}s]")
    table5_counterexamples()
    table6_affine()
    print(f"[{time.time() - t0:.1f}s]")
    table7_scaling()
    print(f"[{time.time() - t0:.1f}s] xong")


if __name__ == "__main__":
    main()
