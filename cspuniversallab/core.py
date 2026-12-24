"""Lõi cspuniversal-lab: CSP miền nhỏ, thuật toán phổ quát, census exact.

Mô hình tự định nghĩa tường minh (chỉ lấy cảm hứng từ abstract của Zhuk,
arXiv:2612.39321 — không tái lập chứng minh hay thuật toán AIP của tác giả):

- Quan hệ nhị nguyên trên miền {0..d-1} là bitmask trên d*d cặp (a, b),
  bit a*d+b. Instance CSP nhị nguyên: n biến, miền từng biến là bitmask,
  ràng buộc từng cặp (i, j), i < j, là một quan hệ; cặp không có ràng buộc
  hiểu là quan hệ đầy đủ.
- AC: arc consistency (mọi giá trị còn lại phải có support ở mọi biến kề).
- SAC = Singl(AC): singleton strengthening — thử gán từng giá trị, chạy AC,
  wipeout thì loại giá trị đó, lặp tới điểm cố định.
- PC: path consistency mạnh ((1,2) + (2,3)-consistency trên mọi bộ ba).
- Singl(PC): singleton strengthening của PC.
- Hệ affine: ràng buộc là phương trình tuyến tính trên Z_p (p nguyên tố),
  đối chiếu AC/SAC tổng quát với khử Gauss exact — đây là proxy tự định
  nghĩa cho phía "affine" của thuật toán phổ quát, không phải AIP của tác giả.
- Đa hình (polymorphism) của quan hệ: phép toán bảo toàn quan hệ. Census
  majority/minority/Maltsev/semilattice trên mọi quan hệ miền 2 và 3 bằng
  bitset song song trên toàn bộ không gian quan hệ.

Mọi số đo là số nguyên hoặc Fraction; chỉ thư viện chuẩn.
"""

from fractions import Fraction
from itertools import combinations, product

# ---------------------------------------------------------------- quan hệ


def rel_from_pairs(d, pairs):
    mask = 0
    for a, b in pairs:
        mask |= 1 << (a * d + b)
    return mask


def rel_pairs(d, mask):
    return [(a, b) for a in range(d) for b in range(d) if mask >> (a * d + b) & 1]


def full_rel(d):
    return (1 << (d * d)) - 1


def eq_rel(d):
    return rel_from_pairs(d, [(a, a) for a in range(d)])


def neq_rel(d):
    return rel_from_pairs(d, [(a, b) for a in range(d) for b in range(d) if a != b])


def le_rel(d):
    return rel_from_pairs(d, [(a, b) for a in range(d) for b in range(d) if a <= b])


def lt_rel(d):
    return rel_from_pairs(d, [(a, b) for a in range(d) for b in range(d) if a < b])


def diff_rel(d, c):
    """b - a = c (mod d)."""
    return rel_from_pairs(d, [(a, (a + c) % d) for a in range(d)])


def sum_rel(d, c):
    """a + b = c (mod d)."""
    return rel_from_pairs(d, [(a, (c - a) % d) for a in range(d)])


_transpose_cache = {}


def transpose(d, mask):
    key = (d, mask)
    got = _transpose_cache.get(key)
    if got is None:
        got = rel_from_pairs(d, [(b, a) for a, b in rel_pairs(d, mask)])
        _transpose_cache[key] = got
    return got


_support_cache = {}


def support_mask(d, mask, domain_j):
    """Tập giá trị a sao cho tồn tại b trong domain_j với (a, b) thuộc quan hệ."""
    key = (d, mask, domain_j)
    got = _support_cache.get(key)
    if got is None:
        got = 0
        for a in range(d):
            row = (mask >> (a * d)) & ((1 << d) - 1)
            if row & domain_j:
                got |= 1 << a
        _support_cache[key] = got
    return got


# ---------------------------------------------------------------- instance


class Instance:
    """CSP nhị nguyên: n biến, miền bitmask, ràng buộc dict (i, j) -> mask."""

    def __init__(self, d, n, edges=None, domains=None):
        self.d = d
        self.n = n
        self.edges = dict(edges or {})
        full = (1 << d) - 1
        self.domains = tuple(domains) if domains is not None else (full,) * n
        self._directed = [[full_rel(d)] * n for _ in range(n)]
        for (i, j), mask in self.edges.items():
            self._directed[i][j] = mask
            self._directed[j][i] = transpose(d, mask)
        # cung có ràng buộc thật (quan hệ đầy đủ không tỉa được gì khi miền
        # đối tác khác rỗng, mà wipeout đã kiểm riêng)
        self.arcs = [(i, j) for (i, j) in self.edges for i, j in ((i, j), (j, i))]

    def rel(self, i, j):
        return self._directed[i][j]


def oracle_solutions(inst):
    """Mọi nghiệm (tuple giá trị) bằng liệt kê trọn."""
    d, n = inst.d, inst.n
    doms = [[a for a in range(d) if inst.domains[i] >> a & 1] for i in range(n)]
    sols = []
    for assign in product(*doms):
        ok = True
        for (i, j), mask in inst.edges.items():
            if not (mask >> (assign[i] * d + assign[j])) & 1:
                ok = False
                break
        if ok:
            sols.append(assign)
    return sols


def oracle_sat(inst):
    """Kiểm tra thỏa được bằng backtracking MRV (cho instance lớn hơn)."""
    d, n = inst.d, inst.n
    doms = [set(a for a in range(d) if inst.domains[i] >> a & 1)
            for i in range(n)]
    neighbors = [[] for _ in range(n)]
    for (i, j) in inst.edges:
        neighbors[i].append(j)
        neighbors[j].append(i)

    def search(doms):
        if any(not x for x in doms):
            return False
        if all(len(x) == 1 for x in doms):
            assign = [next(iter(x)) for x in doms]
            return all((mask >> (assign[i] * d + assign[j])) & 1
                       for (i, j), mask in inst.edges.items())
        i = min((k for k in range(n) if len(doms[k]) > 1),
                key=lambda k: len(doms[k]))
        for a in sorted(doms[i]):
            trial = [set(x) for x in doms]
            trial[i] = {a}
            ok = True
            for j in neighbors[i]:
                keep = support_mask(d, inst.rel(j, i), 1 << a)
                trial[j] &= {v for v in range(d) if keep >> v & 1}
                if not trial[j]:
                    ok = False
                    break
            if ok and search(trial):
                return True
        return False

    return search(doms)


def oracle_value_sets(inst, sols=None):
    if sols is None:
        sols = oracle_solutions(inst)
    sets = [0] * inst.n
    for s in sols:
        for i, a in enumerate(s):
            sets[i] |= 1 << a
    return tuple(sets)


# ---------------------------------------------------------------- AC / SAC


def arc_consistency(inst, domains=None):
    """Trả (domains, wipeout, số lần revise cung)."""
    d, n = inst.d, inst.n
    doms = list(inst.domains if domains is None else domains)
    if any(x == 0 for x in doms):
        return tuple(doms), True, 0
    revisions = 0
    changed = True
    while changed:
        changed = False
        for i, j in inst.arcs:
            revisions += 1
            keep = support_mask(d, inst.rel(i, j), doms[j])
            new = doms[i] & keep
            if new != doms[i]:
                doms[i] = new
                changed = True
                if new == 0:
                    return tuple(doms), True, revisions
    return tuple(doms), False, revisions


def singleton_ac(inst, domains=None):
    """Singl(AC). Trả (domains, wipeout, số lần thử singleton, tổng revise)."""
    doms, wipe, rev = arc_consistency(inst, domains)
    checks = 0
    if wipe:
        return doms, True, checks, rev
    doms = list(doms)
    progress = True
    while progress:
        progress = False
        for i in range(inst.n):
            for a in range(inst.d):
                if not (doms[i] >> a & 1) or doms[i] == (1 << a):
                    continue
                trial = list(doms)
                trial[i] = 1 << a
                checks += 1
                _, wipe, r = arc_consistency(inst, trial)
                rev += r
                if wipe:
                    doms[i] &= ~(1 << a)
                    progress = True
                    if doms[i] == 0:
                        return tuple(doms), True, checks, rev
                    doms2, wipe2, r2 = arc_consistency(inst, doms)
                    rev += r2
                    if wipe2:
                        return doms2, True, checks, rev
                    doms = list(doms2)
    return tuple(doms), False, checks, rev


# ---------------------------------------------------------------- PC


def path_consistency(inst, domains=None):
    """(1,2)+(2,3)-consistency. Trả (domains, pair_masks, wipeout, vòng lặp).

    pair_masks[(i, j)] với i < j là quan hệ đã tỉa giữa i và j.
    """
    d, n = inst.d, inst.n
    doms = list(inst.domains if domains is None else domains)
    pairs = {}
    for i, j in combinations(range(n), 2):
        pairs[(i, j)] = inst.rel(i, j)
    rounds = 0

    def pair_mask(i, j):
        if i < j:
            return pairs[(i, j)]
        return transpose(d, pairs[(j, i)])

    changed = True
    while changed:
        changed = False
        rounds += 1
        # (1,2): miền theo từng cặp
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                keep = support_mask(d, pair_mask(i, j), doms[j])
                new = doms[i] & keep
                if new != doms[i]:
                    doms[i] = new
                    changed = True
                    if new == 0:
                        return tuple(doms), pairs, True, rounds
        # tỉa cặp theo miền
        for (i, j) in list(pairs):
            m = pairs[(i, j)]
            new = 0
            for a, b in rel_pairs(d, m):
                if (doms[i] >> a & 1) and (doms[j] >> b & 1):
                    new |= 1 << (a * d + b)
            if new != m:
                pairs[(i, j)] = new
                changed = True
                if new == 0:
                    return tuple(doms), pairs, True, rounds
        # (2,3): cặp (i, j) phải mở rộng được tới mọi k
        for i, j in combinations(range(n), 2):
            m = pairs[(i, j)]
            keep = m
            for k in range(n):
                if k in (i, j):
                    continue
                mik = pair_mask(i, k)
                mkj = pair_mask(k, j)
                new = 0
                for a, b in rel_pairs(d, keep):
                    for c in range(d):
                        if not (doms[k] >> c & 1):
                            continue
                        if (mik >> (a * d + c)) & 1 and (mkj >> (c * d + b)) & 1:
                            new |= 1 << (a * d + b)
                            break
                keep = new
                if keep == 0:
                    break
            if keep != m:
                pairs[(i, j)] = keep
                changed = True
                if keep == 0:
                    return tuple(doms), pairs, True, rounds
    return tuple(doms), pairs, False, rounds


def singleton_pc(inst, domains=None):
    """Singl(PC). Trả (domains, wipeout, số lần thử singleton)."""
    doms, _, wipe, _ = path_consistency(inst, domains)
    checks = 0
    if wipe:
        return doms, True, checks
    doms = list(doms)
    progress = True
    while progress:
        progress = False
        for i in range(inst.n):
            for a in range(inst.d):
                if not (doms[i] >> a & 1) or doms[i] == (1 << a):
                    continue
                trial = list(doms)
                trial[i] = 1 << a
                checks += 1
                _, _, wipe, _ = path_consistency(inst, trial)
                if wipe:
                    doms[i] &= ~(1 << a)
                    progress = True
                    if doms[i] == 0:
                        return tuple(doms), True, checks
                    doms2, _, wipe2, _ = path_consistency(inst, doms)
                    if wipe2:
                        return doms2, True, checks
                    doms = list(doms2)
    return tuple(doms), False, checks


def verdict(domains, wipeout):
    """'unsat' nếu wipeout, 'sat' nếu mọi miền singleton, else 'undecided'."""
    if wipeout:
        return "unsat"
    if all(x & (x - 1) == 0 and x != 0 for x in domains):
        return "sat"
    return "undecided"


def run_algorithm(inst, name):
    """Chạy một thuật toán, trả (verdict, domains, chi phí đếm được)."""
    if name == "ac":
        doms, wipe, rev = arc_consistency(inst)
        return verdict(doms, wipe), doms, rev
    if name == "sac":
        doms, wipe, checks, rev = singleton_ac(inst)
        return verdict(doms, wipe), doms, checks
    if name == "pc":
        doms, _, wipe, rounds = path_consistency(inst)
        return verdict(doms, wipe), doms, rounds
    if name == "spc":
        doms, wipe, checks = singleton_pc(inst)
        return verdict(doms, wipe), doms, checks
    raise ValueError(name)


# ---------------------------------------------------------------- đa hình


def _op_table(d, arity, fixed):
    """Sinh mọi phép toán thỏa các ràng buộc fixed: dict input tuple -> output.

    Input không bị cố định chạy khắp miền. Trả list tuple output theo thứ tự
    product(range(d), repeat=arity).
    """
    inputs = list(product(range(d), repeat=arity))
    free = [x for x in inputs if x not in fixed]
    ops = []
    for choices in product(range(d), repeat=len(free)):
        table = dict(fixed)
        table.update(zip(free, choices))
        ops.append(tuple(table[x] for x in inputs))
    return ops


def majority_ops(d, conservative=False):
    fixed = {}
    for x in range(d):
        for y in range(d):
            fixed[(x, x, y)] = x
            fixed[(x, y, x)] = x
            fixed[(y, x, x)] = x
    ops = _op_table(d, 3, fixed)
    if conservative:
        inputs = list(product(range(d), repeat=3))
        ops = [op for op in ops
               if all(op[k] in inputs[k] for k in range(len(inputs)))]
    return ops


def minority_ops(d):
    fixed = {}
    for x in range(d):
        for y in range(d):
            fixed[(x, x, y)] = y
            fixed[(x, y, x)] = y
            fixed[(y, x, x)] = y
    return _op_table(d, 3, fixed)


def maltsev_ops(d):
    fixed = {}
    for x in range(d):
        for y in range(d):
            fixed[(x, x, y)] = y
            fixed[(x, y, y)] = x
    return _op_table(d, 3, fixed)


def semilattice_ops(d):
    fixed = {(x, x): x for x in range(d)}
    inputs = list(product(range(d), repeat=2))
    free_pairs = [(x, y) for x, y in inputs if x < y]
    ops = []
    for choices in product(range(d), repeat=len(free_pairs)):
        table = dict(fixed)
        for (x, y), v in zip(free_pairs, choices):
            table[(x, y)] = v
            table[(y, x)] = v
        ops.append(tuple(table[x] for x in inputs))
    return ops


def preserved_relations(d, arity, ops):
    """Bitset trên không gian 2^(d*d) quan hệ: quan hệ được ít nhất một op bảo toàn.

    Song song bit: B[p] = tập quan hệ chứa cặp p. Quan hệ bị op phá nếu tồn
    tại bộ cặp đầu vào đều thuộc quan hệ mà cặp đầu ra không thuộc.
    """
    npairs = d * d
    nrel = 1 << npairs
    contains = []
    for p in range(npairs):
        bits = 0
        for r in range(nrel):
            if r >> p & 1:
                bits |= 1 << r
        contains.append(bits)
    all_rel = (1 << nrel) - 1
    pairs = [(a, b) for a in range(d) for b in range(d)]
    index = {x: k for k, x in enumerate(product(range(d), repeat=arity))}
    good = 0
    for op in ops:
        bad = 0
        for combo in product(range(npairs), repeat=arity):
            a_in = tuple(pairs[p][0] for p in combo)
            b_in = tuple(pairs[p][1] for p in combo)
            q = op[index[a_in]] * d + op[index[b_in]]
            inter = contains[combo[0]]
            for p in combo[1:]:
                inter &= contains[p]
            bad |= inter & ~contains[q]
            if bad == all_rel:
                break
        good |= all_rel & ~bad
        if good == all_rel:
            break
    return good


def _op_spec(d, kind):
    """(arity, fixed dict, conservative?) cho từng loại đa hình."""
    if kind in ("majority", "conservative_majority"):
        fixed = {}
        for x in range(d):
            for y in range(d):
                fixed[(x, x, y)] = x
                fixed[(x, y, x)] = x
                fixed[(y, x, x)] = x
        return 3, fixed, kind == "conservative_majority"
    if kind == "minority":
        fixed = {}
        for x in range(d):
            for y in range(d):
                fixed[(x, x, y)] = y
                fixed[(x, y, x)] = y
                fixed[(y, x, x)] = y
        return 3, fixed, False
    if kind == "maltsev":
        fixed = {}
        for x in range(d):
            for y in range(d):
                fixed[(x, x, y)] = y
                fixed[(x, y, y)] = x
        return 3, fixed, False
    if kind == "semilattice":
        fixed = {(x, x): x for x in range(d)}
        return 2, fixed, False
    raise ValueError(kind)


def has_polymorphism(d, mask, kind):
    """Quan hệ có đa hình loại `kind` không — tìm phép toán bằng backtracking.

    Biến là giá trị phép toán tại các đầu vào tự do; mỗi bộ cặp đầu vào thuộc
    quan hệ cho một ràng buộc trên cặp đầu ra. Semilattice thêm tính giao hoán
    bằng cách đồng nhất biến (x, y) và (y, x).
    """
    arity, fixed, conservative = _op_spec(d, kind)
    pairs = rel_pairs(d, mask)
    pair_set = set(pairs)
    inputs = list(product(range(d), repeat=arity))

    def var_key(x):
        if kind == "semilattice":
            return tuple(sorted(x))
        return x

    free_vars = []
    for x in inputs:
        if x not in fixed and var_key(x) not in free_vars:
            free_vars.append(var_key(x))
    domains = {}
    for v in free_vars:
        domains[v] = set(v) if conservative else set(range(d))
    # ràng buộc: (var_a hoặc hằng, var_b hoặc hằng) với tập cặp giá trị cho phép
    constraints = []
    for combo in product(pairs, repeat=arity):
        a_in = tuple(p[0] for p in combo)
        b_in = tuple(p[1] for p in combo)
        a_fixed = fixed.get(a_in)
        b_fixed = fixed.get(b_in)
        if a_fixed is not None and b_fixed is not None:
            if (a_fixed, b_fixed) not in pair_set:
                return False
        elif a_fixed is not None:
            allowed = {v for v in range(d) if (a_fixed, v) in pair_set}
            domains[var_key(b_in)] &= allowed
            if not domains[var_key(b_in)]:
                return False
        elif b_fixed is not None:
            allowed = {v for v in range(d) if (v, b_fixed) in pair_set}
            domains[var_key(a_in)] &= allowed
            if not domains[var_key(a_in)]:
                return False
        else:
            va, vb = var_key(a_in), var_key(b_in)
            if va == vb:
                allowed = {v for v in range(d) if (v, v) in pair_set}
                domains[va] &= allowed
                if not domains[va]:
                    return False
            else:
                constraints.append((va, vb))
    # gộp ràng buộc trùng
    constraints = list(set(constraints))

    def consistent(assign):
        for va, vb in constraints:
            if va in assign and vb in assign:
                if (assign[va], assign[vb]) not in pair_set:
                    return False
        return True

    def search(idx, assign):
        if idx == len(free_vars):
            return consistent(assign)
        var = free_vars[idx]
        for v in sorted(domains[var]):
            assign[var] = v
            if consistent(assign) and search(idx + 1, assign):
                return True
            del assign[var]
        return False

    return search(0, {})


def polymorphism_census(d, kind):
    """Bitset trên không gian quan hệ: quan hệ có đa hình loại `kind`."""
    good = 0
    for mask in range(1 << (d * d)):
        if has_polymorphism(d, mask, kind):
            good |= 1 << mask
    return good


def relation_has_polymorphism(d, mask, arity, ops):
    """Kiểm tra trực tiếp một quan hệ (dùng cho test/đối chiếu census bitset)."""
    pairs = rel_pairs(d, mask)
    pair_set = set(pairs)
    index = {x: k for k, x in enumerate(product(range(d), repeat=arity))}
    for op in ops:
        ok = True
        for combo in product(pairs, repeat=arity):
            a_in = tuple(p[0] for p in combo)
            b_in = tuple(p[1] for p in combo)
            if (op[index[a_in]], op[index[b_in]]) not in pair_set:
                ok = False
                break
        if ok:
            return True
    return False


# ---------------------------------------------------------------- affine


def affine_solutions(p, n, equations):
    """Nghiệm hệ tuyến tính trên Z_p bằng khử Gauss exact.

    equations: list (coeffs tuple độ dài n, rhs). Trả list nghiệm tuple.
    """
    rows = [list(c) + [rhs % p] for c, rhs in equations]
    pivots = []
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col] % p, -1, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] % p != 0:
                factor = rows[i][col] % p
                rows[i] = [(rows[i][k] - factor * rows[r][k]) % p
                           for k in range(n + 1)]
        pivots.append(col)
        r += 1
    for row in rows:
        if all(row[c] % p == 0 for c in range(n)) and row[n] % p != 0:
            return []
    free = [c for c in range(n) if c not in pivots]
    sols = []
    for choice in product(range(p), repeat=len(free)):
        assign = [0] * n
        for c, v in zip(free, choice):
            assign[c] = v
        for i, col in enumerate(pivots):
            val = rows[i][n]
            for c in free:
                val = (val - rows[i][c] * assign[c]) % p
            assign[col] = val
        sols.append(tuple(assign))
    return sols


def affine_constraints(p, n, equations):
    """Chuyển hệ affine thành ràng buộc tổng quát (vars, tập tuple cho phép)."""
    cons = []
    for coeffs, rhs in equations:
        vars_ = tuple(i for i in range(n) if coeffs[i] % p != 0)
        allowed = set()
        for vals in product(range(p), repeat=len(vars_)):
            if sum(coeffs[i] * v for i, v in zip(vars_, vals)) % p == rhs % p:
                allowed.add(vals)
        cons.append((vars_, allowed))
    return cons


def generic_ac(p, n, constraints, domains=None):
    """AC cho ràng buộc arity bất kỳ. Trả (domains, wipeout)."""
    doms = [set(range(p)) for _ in range(n)] if domains is None \
        else [set(x) for x in domains]
    changed = True
    while changed:
        changed = False
        for vars_, allowed in constraints:
            supported = [set() for _ in vars_]
            for t in allowed:
                if all(t[q] in doms[vars_[q]] for q in range(len(vars_))):
                    for pos in range(len(vars_)):
                        supported[pos].add(t[pos])
            for pos, var in enumerate(vars_):
                new = doms[var] & supported[pos]
                if new != doms[var]:
                    doms[var] = new
                    changed = True
                    if not new:
                        return doms, True
    return doms, any(not x for x in doms)


def generic_sac(p, n, constraints):
    """Singl(AC) cho ràng buộc tổng quát. Trả (domains, wipeout, số thử)."""
    doms, wipe = generic_ac(p, n, constraints)
    checks = 0
    if wipe:
        return doms, True, checks
    progress = True
    while progress:
        progress = False
        for i in range(n):
            for a in sorted(doms[i]):
                if len(doms[i]) == 1:
                    continue
                trial = [set(x) for x in doms]
                trial[i] = {a}
                checks += 1
                _, wipe = generic_ac(p, n, constraints, trial)
                if wipe:
                    doms[i].discard(a)
                    progress = True
                    if not doms[i]:
                        return doms, True, checks
                    doms, wipe = generic_ac(p, n, constraints, doms)
                    if wipe:
                        return doms, True, checks
    return doms, False, checks


def generic_verdict(domains, wipeout):
    if wipeout:
        return "unsat"
    if all(len(x) == 1 for x in domains):
        return "sat"
    return "undecided"


# ---------------------------------------------------------------- census


def census_instances(instances, algorithms):
    """Chạy census: đối chiếu từng thuật toán với oracle.

    Trả dict thuật toán -> Counter-like dict: decided_sat, decided_unsat,
    undecided_sat, undecided_unsat, false_verdict, pruned_solution_values
    (giá trị thuộc nghiệm nào đó bị tỉa — phải bằng 0 với thuật toán sound),
    leftover_values (giá trị còn lại không thuộc nghiệm nào), cost tổng.
    Kèm '_total', '_sat', '_unsat'.
    """
    stats = {name: {"decided_sat": 0, "decided_unsat": 0,
                    "undecided_sat": 0, "undecided_unsat": 0,
                    "false_verdict": 0, "pruned_solution_values": 0,
                    "leftover_values": 0, "cost": 0}
              for name in algorithms}
    total = sat = 0
    for inst in instances:
        sols = oracle_solutions(inst)
        is_sat = bool(sols)
        total += 1
        sat += is_sat
        value_sets = oracle_value_sets(inst, sols)
        for name in algorithms:
            v, doms, cost = run_algorithm(inst, name)
            s = stats[name]
            s["cost"] += cost
            if v == "undecided":
                s["undecided_sat" if is_sat else "undecided_unsat"] += 1
            elif (v == "sat") == is_sat:
                s["decided_sat" if is_sat else "decided_unsat"] += 1
            else:
                s["false_verdict"] += 1
            for i in range(inst.n):
                s["pruned_solution_values"] += bin(value_sets[i] & ~doms[i]).count("1")
                s["leftover_values"] += bin(doms[i] & ~value_sets[i]).count("1")
    stats["_total"] = total
    stats["_sat"] = sat
    stats["_unsat"] = total - sat
    return stats


def frac(num, den):
    return Fraction(num, den) if den else Fraction(0)
