#!/usr/bin/env python3
"""Unequal rates and small rings: checks for the paper "On a conjecture of Aas and Sjostrand about the TASEP on a ring".

The letters 1..n stand on the n sites of a ring. A letter i < n exchanges places with its left neighbor at rate 1/t_i if that
neighbor is larger. The conjecture: in the long run, given the places of the letters 1..k, the most probable order of the other
letters is cyclically ascending, and the least probable one is cyclically descending.

The program computes the weight of every word as a polynomial in t_1..t_(n-1) with whole coefficients, from the rows of the
multi-line queues, and checks

  1. that these weights satisfy the balance equations of the process, as identities between polynomials (n <= 6),
  2. Lemmas 2.3, 2.4 and 2.5 of the paper for all words (n <= 6),
  3. that the conjecture is true for all rates if n <= 5, or n = 6 and k is not 2, or n = 7 and k is not 2 or 3: every word has a
     cyclically ascending filling of the same places above it and a cyclically descending one below it, coefficient by coefficient;
     and the statement in the third open question of the paper (n <= 7),
  4. Table 3 and the other examples of Section 5,
  5. Theorem 1.3 for n = 6, 7, 8 and all k with 2 <= k <= n-4, with explicit rates of the kind that is used in the proof.

Everything is done with whole numbers and fractions. Python 3.8 or later, no other packages, less than a minute.
The last line has to be CONFIRMED.
"""
import json
import os
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd

START = time.time()
SHIFT = 6                                             # a monomial t_1^e_1 t_2^e_2 ... is the number e_1 + 64 e_2 + 64^2 e_3 + ...


def check(condition, text):
    print(("  ok: " if condition else "  WRONG: ") + text + "  [%.0f s]" % (time.time() - START), flush=True)
    if not condition:
        sys.exit("NOT CONFIRMED")


def name(w):
    return "".join("E" if x == 0 else str(x) for x in w)


def turned(w):
    """The rotation of w that begins with the letter 1."""
    s = w.index(1)
    return tuple(w[s:]) + tuple(w[:s])


# Words and rows. The empty site E is written 0.

def walk(u, sites, m):
    """The letters 1..m-1 of u walk to the right, one after the other, to the first free site of the given set. The letter m gets
    the last one. Returns the new word and, for every letter, the number of empty sites that it is the first to visit."""
    n = len(u)
    w, free, visitor = [0] * n, set(sites), {}
    for a in range(1, m):
        i = u.index(a)
        while i not in free:
            if i not in sites and i not in visitor:
                visitor[i] = a
            i = (i + 1) % n
        free.remove(i)
        w[i] = a
    w[free.pop()] = m
    first = [0] * n
    for i in range(n):
        if i not in sites:
            first[visitor.get(i, m)] += 1
    return tuple(w), first


ROWS = {}


def rows(n):
    """The rows 2..n-1, up to rotation: lists of (number of u, number of w, first), and the words of every row with their numbers."""
    if n not in ROWS:
        words, steps = [None, {(1,) + (0,) * (n - 1): 0}], [None, None]
        for m in range(2, n):
            new, l = {}, []
            for u, iu in words[m - 1].items():
                for sites in combinations(range(n), m):
                    w, first = walk(u, set(sites), m)
                    l.append((iu, new.setdefault(turned(w), len(new)), first))
            words.append(new)
            steps.append(l)
        ROWS[n] = words, steps
    return ROWS[n]


def polynomials(n):
    """For every row m the weights [w] of its words as dictionaries {monomial: coefficient}."""
    words, steps = rows(n)
    out = [None, [{n - 1: 1}]]
    for m in range(2, n):
        new = [{} for _ in words[m]]
        for iu, iw, first in steps[m]:
            e = sum(c << SHIFT * (a - 1) for a, c in enumerate(first) if a)
            d = new[iw]
            for x, c in out[-1][iu].items():
                d[x + e] = d.get(x + e, 0) + c
        out.append(new)
    return out


def values(n, t):
    """The weights of the permutations of 1..n for whole numbers t = [t_1, ..., t_(n-1)], only up to rotation."""
    words, steps = rows(n)
    power = [None] + [[x ** e for e in range(n + 1)] for x in t]
    cur = [t[0] ** (n - 1)]
    for m in range(2, n):
        new = [0] * len(words[m])
        for iu, iw, first in steps[m]:
            x = cur[iu]
            for a, c in enumerate(first):
                if c:
                    x *= power[a][c]
            new[iw] += x
        cur = new
    return {tuple(x or n for x in w): cur[i] for w, i in words[n - 1].items()}


# Orders

def ascending(order):
    i = order.index(min(order))
    order = order[i:] + order[:i]
    return order == sorted(order)


def descending(order):
    return ascending(order[::-1])


def placements(n, k):
    """The permutations that begin with 1, sorted by the places of the letters 1..k."""
    out = {}
    for rest in permutations(range(2, n + 1)):
        w = (1,) + rest
        out.setdefault(tuple(x if x <= k else 0 for x in w), []).append(w)
    return out


def at_least(p, q):
    return all(p.get(e, 0) >= c for e, c in q.items())


# 1. The balance equations

def test_balance(n):
    words, _ = rows(n)
    weight = {tuple(x or n for x in w): p for w, p in zip(words[n - 1], polynomials(n)[n - 1])}
    every = sum(1 << SHIFT * i for i in range(n - 1))          # all equations are multiplied by t_1 t_2 ... t_(n-1)
    for w, p in weight.items():
        total = {}
        for i in range(n):
            left = i - 1
            if w[left] > w[i]:                                 # w is left: the letter w[i] jumps
                source, letter, sign = p, w[i], -1
            else:                                              # w is entered: the letter w[left] has jumped from the site i
                v = list(w)
                v[left], v[i] = v[i], v[left]
                source, letter, sign = weight[turned(v)], w[left], 1
            e = every - (1 << SHIFT * (letter - 1))
            for x, c in source.items():
                total[x + e] = total.get(x + e, 0) + sign * c
        if any(total.values()):
            return False
    return True


# 2. The lemmas of Section 2

def test_lemmas(n):
    words, _ = rows(n)
    poly = polynomials(n)
    weight = [None] + [{w: poly[m][i] for w, i in words[m].items()} for m in range(1, n)]

    def times(p, e):
        return {x + e: c for x, c in p.items()}

    def t(a, power):
        return power << SHIFT * (a - 1)

    def degree(x, a):
        return x >> SHIFT * (a - 1) & 63

    def part(p, a, d):
        return {x - t(a, d): c for x, c in p.items() if degree(x, a) == d}

    def run(w, i):
        """The number of empty sites directly to the left of the site i."""
        l = 0
        while w[(i - l - 1) % n] == 0:
            l += 1
        return l

    good = True
    for m in range(2, n):
        for w, p in weight[m].items():
            site = w.index(m)
            below = tuple(0 if x == m else x for x in w)
            q = weight[m - 1][turned(below)]
            top = max(degree(x, m) for x in p)
            good &= top == n - m and part(p, m, top) == q                                         # Lemma 2.3 (a)
            l = run(w, site)
            good &= all(degree(x, m) >= l for x in p) and (l < n - m or p == times(q, t(m, l)))    # Lemma 2.3 (b)
            runs = [(i, run(w, i)) for i in range(n) if 0 < w[i] < m and w[i - 1] == 0]
            for r in range(1, len(runs) + 1):                                                     # Lemma 2.3 (c)
                for chosen in combinations(runs, r):
                    u, e, rest = list(below), 0, n - m
                    for i, l in chosen:
                        u[i] = 0
                    for i, l in chosen:
                        u[(i - l) % n] = w[i]
                        e += t(w[i], l)
                        rest -= l
                    good &= at_least(p, times(weight[m - 1][turned(u)], e + t(m, rest)))
        for z in weight[m - 1]:                                                                   # Lemma 2.4
            empty = [i for i in range(n) if z[i] == 0]
            here = []
            for f in empty:
                w = list(z)
                w[f] = m
                here.append(part(weight[m][turned(w)], m, n - m - 1))
            # the coefficients for the places f are (sum of all T_e) - T_f, and (number of places - 1) times this sum is their sum
            total = {}
            for p in here:
                for x, c in p.items():
                    total[x] = total.get(x, 0) + c
            for f, p in zip(empty, here):
                if len(empty) > 1:
                    big = {x: Fraction(c, len(empty) - 1) - p.get(x, 0) for x, c in total.items()}
                    a = z[(f + 1) % n]
                    if a == 0:
                        good &= not any(big.values())
                    else:
                        u = list(z)
                        u[f], u[(f + 1) % n] = a, 0
                        good &= at_least(big, times(weight[m - 1][turned(u)], t(a, 1)))
    small_words, _ = rows(n - 1)                                                                  # Lemma 2.5
    small = dict(zip(small_words[n - 2], polynomials(n - 1)[n - 2]))
    for w, p in weight[n - 1].items():
        rest = [x - 1 if x else n - 1 for x in w[1:]]
        shorter = turned([0 if x == n - 1 else x for x in rest])
        good &= min(degree(x, 1) for x in p) == n - 1
        good &= {x >> SHIFT: c for x, c in p.items() if degree(x, 1) == n - 1} == small[shorter]
    two = weight[2]                                                                               # equation (3.1)
    for w, p in two.items():
        g = n - 1 - w.index(2)
        good &= p == {t(1, n - 1 + h) + t(2, n - 2 - h): 1 for h in range(g + 1)}
    return good


# 3. Small rings

def test_small(n, k):
    words, _ = rows(n)
    weight = {tuple(x or n for x in w): p for w, p in zip(words[n - 1], polynomials(n)[n - 1])}
    for group in placements(n, k).values():
        order = {w: [x for x in w if x > k] for w in group}
        up = [weight[w] for w in group if ascending(order[w])]
        down = [weight[w] for w in group if descending(order[w])]
        for w in group:
            if not any(at_least(a, weight[w]) for a in up) or not any(at_least(weight[w], d) for d in down):
                return False
    return True


def test_first_place(n):
    """Exchange n-1 and n in every word in which n-1 comes before n if one goes from n-2 to the right."""
    words, _ = rows(n)
    weight = {tuple(x or n for x in w): p for w, p in zip(words[n - 1], polynomials(n)[n - 1])}
    for w in weight:
        start = w.index(n - 2)
        if (w.index(n - 1) - start) % n < (w.index(n) - start) % n:
            v = tuple({n - 1: n, n: n - 1}.get(x, x) for x in w)
            if not at_least(weight[w], weight[v]):
                return False
    return True


# 4 and 5. Examples

def inverse(rates):
    """Whole numbers t_i proportional to 1/rate."""
    common = 1
    for r in rates:
        common = common * r // gcd(common, r)
    return [common // r for r in rates]


def compare(n, k, half, word, weight):
    """The factor by which the word beats the most probable ascending filling (half 1), or by which the least probable descending
    filling beats the word (half 2). The word itself must not be ascending (descending)."""
    place = tuple(x if x <= k else 0 for x in word)
    group = [w for w in weight if tuple(x if x <= k else 0 for x in w) == place]
    kind = ascending if half == 1 else descending
    marked = [w for w in group if kind([x for x in w if x > k])]
    if len(marked) != n - k or kind([x for x in word if x > k]):
        return Fraction(0)
    if half == 1:
        return Fraction(weight[word], max(weight[w] for w in marked))
    return Fraction(min(weight[w] for w in marked), weight[word])


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "examples.json"), encoding="utf-8") as f:
        data = json.load(f)

    print("1. The weights solve the balance equations, for all rates")
    for n in (3, 4, 5, 6):
        check(test_balance(n), "n = %d" % n)

    print("2. Lemmas 2.3, 2.4, 2.5 and equation (3.1), for all words")
    for n in (4, 5, 6):
        check(test_lemmas(n), "n = %d" % n)

    print("3. The conjecture is true for all rates")
    for n, k in ((3, 0), (4, 0), (4, 1), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 3), (7, 0), (7, 1), (7, 4)):
        check(test_small(n, k), "n = %d, k = %d" % (n, k))
    for n in (4, 5, 6, 7):
        check(test_first_place(n), "n = %d: the letter n-1 is at least as probable in the first free place after n-2" % n)

    print("4. Examples with given rates")
    for example in data["given rates"]:
        n, k, half, word = example["n"], example["k"], example["half"], tuple(example["word"])
        weight = values(n, inverse(example["rates"]))
        total = n * sum(weight.values())
        factor = compare(n, k, half, word, weight)
        text = "rates %s, word %s, half %d: factor %.5f" % (example["rates"], name(word), half, factor)
        check(factor > 1, text)
        if "probabilities" in example:
            place = tuple(x if x <= k else 0 for x in word)
            group = {name(w): str(Fraction(weight[w], total)) for w in weight if tuple(x if x <= k else 0 for x in w) == place}
            check(all(group[w] == p for w, p in example["probabilities"].items()), "the probabilities in the table are right")
        if "sums over rotations" in example:
            sums = {}
            for w in group:
                order = [int(x) for x in w if int(x) > k]
                i = order.index(k + 1)
                cyclic = "".join(map(str, order[i:] + order[:i]))
                sums[cyclic] = sums.get(cyclic, 0) + Fraction(group[w])
            check(all(str(sums[c]) == s for c, s in example["sums over rotations"].items()) and max(sums, key=sums.get) == "3645",
                  "sums over the rotations: %.4g for 3,6,4,5 and %.4g for 3,4,5,6" % (sums["3645"], sums["3456"]))

    print("5. Theorem 1.3 with explicit rates")
    for example in data["theorem"]:
        n, k, half, word = example["n"], example["k"], example["half"], tuple(example["word"])
        weight = values(n, [10 ** e for e in example["exponents"]])
        factor = compare(n, k, half, word, weight)
        check(factor > (1 if half == 1 else 2), "n = %d, k = %d, half %d, word %s, t = 10^%s: factor %.6g"
              % (n, k, half, name(word), example["exponents"], factor))
    pairs = {(e["n"], e["k"], e["half"]) for e in data["theorem"]}
    check(pairs == {(n, k, h) for n in (6, 7, 8) for k in range(2, n - 3) for h in (1, 2)}, "all pairs n, k with n <= 8 are there")
    print("CONFIRMED")


if __name__ == "__main__":
    main()
