"""Finite diagnostics for the three nine-vertex examples and optional JSON graphs.

No outputs of this program are imported by Lean. Vertices are 0..n-1.
Each edge must occur once. Uses only the Python standard library.
"""
import argparse
import itertools
import json
from pathlib import Path


def pieces(N, T):
    left = set(T)
    while left:
        todo = [left.pop()]
        part = set(todo)
        while todo:
            new = left.intersection(N[todo.pop()])
            todo.extend(sorted(new))
            part.update(new)
            left.difference_update(new)
        yield part


def forest(N, T):
    return all(sum(len(N[x] & C) for x in C) == 2 * (len(C) - 1)
               for C in pieces(N, T))


def fixed_order(N):
    """Search both the type assignment and its elimination order for Slot."""
    for bits in range(1 << len(N)):
        A = {i for i in N if bits >> i & 1}
        left, order = set(N), []
        while left:
            for i in sorted(left):
                R = N[i] & left
                if len(R) <= 1 or (i not in A and len(R & A) == len(R - A) == 1):
                    left.remove(i)
                    order.append(i)
                    break
            else:
                break
        if not left:
            return {"marked": sorted(A), "order": order}
    return None


def inspect(n, edges, slot=True):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer n")
    N = {x: set() for x in range(n)}
    for a, b in edges:
        if (type(a) is not int or type(b) is not int or a not in N or b not in N
                or a == b or a in N[b]):
            raise ValueError(f"invalid or repeated edge {(a, b)}")
        N[a].add(b)
        N[b].add(a)
    X = set(N)
    apex = [a for a in N if forest(N, X - {a})]
    pairs, clearing, cuts = [], [], []
    no_separation = True
    for a, b in itertools.combinations(N, 2):
        T = X - {a, b}
        if not forest(N, T):
            continue
        C = N[a] & N[b]
        if not C:
            pairs.append([a, b])
        if a not in N[b]:
            continue
        clearing.append([a, b])
        parts = list(pieces(N, T))
        if C and len(parts) != 1:
            no_separation = False
        if T - (N[a] | N[b]):
            continue
        U = set().union(*(P for P in parts if P & C))
        for i, j in ((a, b), (b, a)):
            if U < T and U <= N[i] and forest(N, U | {j}):
                cuts.append({"roots": [i, j], "common": sorted(C), "U": sorted(U)})
    e = sum(map(len, N.values())) // 2
    dense = n >= 4 and e >= 2*n - 4
    slots = fixed_order(N) if slot else "not tested"
    positive = (apex or pairs) and not forest(N, X)
    blocked = dense and not (apex or cuts)
    if positive and (blocked or slots is None):
        raise AssertionError("conflicting certificates")
    if positive:
        outcome = "superlinear"
    elif blocked:
        outcome = "linear (2k)"
    elif slots is None:
        outcome = "linear (8k)"
    else:
        outcome = "undecided by these tests"
    return dict(vertices=n, edges=e, apex=apex, disjoint_pairs=pairs, clearing=clearing,
                oriented_cuts=cuts, no_separation=no_separation, slot=slots, result=outcome)


def examples():
    left = [(0, 1), (1, 2), (2, 8)] + [(6, i) for i in (0, 1, 2, 8)]
    right = [(3, 4), (4, 5), (5, 8)] + [(7, i) for i in (3, 4, 5, 8)]
    centre = [(8, i) for i in (3, 4, 5, 7)]
    return {"two_paths": left + right,
            "second_centre": left + centre + [(3, 4), (4, 5), (5, 7)],
            "second_star": left + centre + [(3, 7), (4, 7), (5, 7)]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("graph", type=Path, nargs="?", help='JSON with keys "n", "edges"')
    p.add_argument("--skip-slot", action="store_true", help="skip exponential type search")
    a = p.parse_args()
    if a.graph:
        data = json.loads(a.graph.read_text(encoding="utf8"))
        report = inspect(data["n"], data["edges"], not a.skip_slot)
    else:
        report = {name: inspect(9, edges, not a.skip_slot) for name, edges in examples().items()}
        if not a.skip_slot:
            assert [x["result"] for x in report.values()] == [
                "linear (2k)", "linear (8k)", "undecided by these tests"]
    print(json.dumps(report, indent=2))
