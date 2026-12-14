"""Recompute the finite tables for the small-theta paper with Python 3.

Run as a script. No third-party packages or files are needed. This is a
separate check of the tables. The Lean proofs do not import its output.
"""

from itertools import combinations, combinations_with_replacement, product


def require(test, *details):
    if not test:
        raise AssertionError(details)


def graph(arms, offset=0):
    """Number the poles 0,1 and then the internal vertices in arm order."""
    n = sum(arms) - 1
    adj = {i: set() for i in range(offset, offset + n)}
    vertex = offset + 2
    for length in arms:
        path = [offset, *range(vertex, vertex + length - 1), offset + 1]
        vertex += length - 1
        for u, v in zip(path, path[1:]):
            join(adj, u, v)
    return adj


def join(adj, u, v):
    require(u != v and u not in adj[v] and v not in adj[u], u, v)
    adj[u].add(v)
    adj[v].add(u)


def turns(adj, ports):
    """Lengths of simple paths plus one, indexed by unordered port pairs."""
    def lengths(u, v, visited):
        if u == v:
            yield len(visited)
            return
        for w in adj[u] - visited:
            yield from lengths(w, v, visited | {w})

    return {(a, b): frozenset(lengths(a, b, {a}))
            for a, b in combinations(sorted(ports), 2)}


def digits(text):
    return tuple(frozenset(map(int, word)) for word in text.split())


def total(terms):
    sums = {0}
    for term in terms:
        sums = {s + t for s in sums for t in term}
    return sums


def hit(sums):
    return any(n >= 4 and n & (n - 1) == 0 for n in sums)


A, B, C, D = digits("3456 45 256 345")
P = frozenset(range(6, 13))
L = frozenset({3, 4, 5, 7, 8, 10, 11, 12})
R = frozenset({3, 4, 5, 6, 9, 10, 11})
allowed = digits("3456 256 3467 267")
closing = allowed + digits("45 345 456 356 457 4567 34567")
pure = (A, B, C, D, P, L, R)
ordinary = {
    (1, 2, 4): digits("3456 45 3456 256 345 256"),
    (1, 2, 5): digits("3467 456 456 3467 267 356 45 267 356 267"),
    (2, 3, 3): digits("3467 3467 3467 3467 256 356 457 457 356 256"),
}


def small_pieces():
    shapes = {a for a in combinations_with_replacement(range(1, 7), 3)
              if sum(a) <= 8 and a[1] != 1
              and all(x + y != 4 for x, y in combinations(a, 2))}
    require(shapes == set(ordinary), shapes)
    for shape, row in ordinary.items():
        adj = graph(shape)
        ports = set(adj) - {0, 1}
        table = turns(adj, ports)
        require(tuple(table.values()) == row, shape, table)
        bad_ends = digits("45 345 457")
        for v in ports:
            incident = [s for pair, s in table.items() if v in pair]
            require(sum(s in allowed for s in incident) >= 2, shape, v)
            require(sum(s in bad_ends for s in incident) <= 1, shape, v)
        chords = {(u, v) for (u, v), s in table.items()
                  if v not in adj[u] and 4 not in s}
        require(chords == (set() if len(ports) == 4 else {(3, 5), (4, 6)}))
        for x, y in sorted(chords):
            enlarged = graph(shape)
            join(enlarged, x, y)
            remaining = ports - {x, y}
            new = turns(enlarged, remaining)
            require(all(s in digits("4567 34567") for s in new.values()), new)
            slow = [p for p, s in new.items() if not A <= s]
            require(len(slow) == int(shape == (1, 2, 5)), shape, (x, y), slow)
            for v in remaining:
                require(any(v in p and A <= s for p, s in new.items()), new)
            if (x, y) == (3, 5):
                expected = "4567 34567 34567" if shape[0] == 1 else "34567 34567 34567"
                require(tuple(new.values()) == digits(expected), new)
    print("Ordinary port pairs 26. Chord cases 4, with 12 residual pairs.")


def returns():
    misses = []
    counts = [0, 0]
    for h in range(1, 13):
        for terms in combinations_with_replacement(allowed, h):
            sums = total(terms)
            if h == 12:
                require(set(range(36, 73)) <= sums, terms)
                counts[1] += 1
                continue
            counts[0] += 1
            for end in closing:
                if not hit(total([sums, end])):
                    misses.append((*terms, end))
    expected = [digits(s) for s in ("256 45", "256 457", "267 45",
                                    "267 345", "267 457")]
    require(misses == expected, misses)
    require(counts == [1364, 455], counts)
    print("Short returns 1364 x 11, with exactly five misses. Long bases 455.")


def hand_calculations():
    # In the small table a pair (r,s) lists possible closing contributions
    # for target 16 and target 32 respectively. Empty strings mean none.
    rows = {
        2: [("46", ""), ("57", ""), ("234", "")],
        3: [("46", ""), ("46", ""), ("56", ""), ("56", "")],
        4: [("245", ""), ("5", "7"), ("4", "6"), ("4", "6"), ("4", "6")],
    }
    for h, row in rows.items():
        for j, (r, s) in enumerate(row):
            sums = total([allowed[1]] * (h - j) + [allowed[3]] * j)
            for target, choices in [(16, r), (32, s)]:
                require(all(target - int(d) in sums for d in choices), h, j)
            require(all(set(map(int, r + s)) & t for t in closing), h, j)
    for x, y, z in product((allowed[0], allowed[2]), allowed, closing):
        require(set(range(10, 18)) <= total([x, y, z]))
    for z in closing:
        require(any(pair <= z for pair in digits("45 56 67")))
    require(total([C, L]) == set(range(5, 19)))
    require(total([C, R]) == set(range(5, 18)))
    for z in (B, C):
        require(set(range(12, 18)) <= total([C, C, z]))
    print("Short witness table and interval starts verified.")


def doubled_pairs():
    misses = [(x, y) for x, y in combinations_with_replacement(pure[:4], 2)
              if 8 not in total([x, y])]
    require(misses == [(B, C)] and not hit(total([B, C])), misses)
    for other, reverse in product(((9, 10), (10, 11)), (False, True)):
        adj = graph((1, 2, 4))
        adj.update(graph((1, 2, 4), 6))
        for u, v in zip((2, 4), other[::-1] if reverse else other):
            join(adj, u, v)
        left = {3, 5}
        right = {8, 9, 10, 11} - set(other)
        for pair, values in turns(adj, left | right).items():
            required = L if set(pair) == left else R if set(pair) == right else P
            require(required <= values, other, reverse, pair, values)
    for x, y in product((P, L, R), pure):
        require(total([x, y]) & {8, 16}, x, y)
    print("Paired blocks 4 gluings x 6 port pairs. Residual doubles 3 x 7.")


def two_turns():
    require(P == total([A, A]))
    count = 0
    for h in range(1, 7):
        for c in range(h + 1):
            sums = total([A] * (h - c) + [C] * c)
            for x, y in combinations_with_replacement(pure, 2):
                if not c and x == y == B:
                    continue
                require(total([sums, x, y]) & {8, 16, 32}, h, c, x, y)
                count += 1
    require(count == 750, count)
    print("Two unrestricted turns 750 admissible cases.")


if __name__ == "__main__":
    small_pieces()
    returns()
    hand_calculations()
    doubled_pairs()
    two_turns()
