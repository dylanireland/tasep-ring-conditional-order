#!/usr/bin/env python3
"""Equal rates: checks both examples with 13 letters of the paper "On a conjecture of Aas and Sjostrand about the TASEP on a ring".

The letters 1..n stand on the n sites of a ring. A letter exchanges places with its left neighbor, at rate 1, if that neighbor
is larger. In the long run a word w has the probability N(w) / (C(n,1) C(n,2) ... C(n,n-1)), where N(w) is the number of
multi-line queues with bottom row w (Ferrari and Martin 2007).

Claims (Theorem 1.2 of the paper): if the letters 1..5 are at the places 2 4 1 * * * * * * 5 3 * *, the most probable word is not
one of the eight words in which the letters 6..13 stand in cyclically ascending order, because 2 4 1 7 8 9 10 11 12 5 3 6 13 is
more probable than each of them. The same holds for the letters 1..6 at the places 1 2 5 3 * * * * * 6 4 * * and the word
1 2 5 3 8 9 10 11 12 6 4 7 13.

How N(w) is counted. A word may have several equal smallest letters (written 0 here) and several equal largest letters (E, the
empty sites), and the letters 1..j between them once each. Let w be such a word, and let u run through the words with letters
1..j-1 in which the letter j is replaced by an E. One row of a multi-line queue turns u into w: first the zeros, then 1, 2, ...,
j-1 leave their sites and walk to the right to the first free site that is not an E in w, and j gets the site that is left.
So N(w) is the sum of N(u) over all u that are turned into w. This happens exactly if
  - each letter a = 1..j-1 stands in u at its site in w or further to the left, but no letter larger than a stands in w between;
  - between two neighboring letters of w, read from left to right, there are never more zeros of w than zeros of u.
With equal rates the process stays the same if the order of the letters and the direction of the ring are both reversed. So we may
also remove the smallest letter in the same way. We remove the smallest letters until there are 5 zeros, and then the largest ones.

Python 3.8 or later, no other packages, a little more than a minute and 500 MB. The last line has to be CONFIRMED.
"""
import json
import os
import sys
import time
from itertools import combinations, permutations

START = time.time()


def check(condition, text):
    print(("  ok: " if condition else "  WRONG: ") + text + "  [%.0f s]" % (time.time() - START), flush=True)
    if not condition:
        sys.exit("NOT CONFIRMED")


class Ring:
    """A set of sites is a number with n binary digits. The code of a word that is turned so that the letter 1 is at site 0:
    the set of its zeros, followed by the sites of the letters 2, 3, ..., four binary digits for each of them."""

    def __init__(self, n):
        self.n = n
        self.full = (1 << n) - 1
        self.sites = [[(1 << i, i) for i in range(n) if z >> i & 1] for z in range(1 << n)]
        self.turn = [[((z >> s) | (z << (n - s))) & self.full for z in range(1 << n)] for s in range(n)]
        self.arcs = {}

    def code(self, zeros, pos):
        s = pos[0]
        k = self.turn[s][zeros]
        for p in pos[1:]:
            k = k << 4 | (p - s) % self.n
        return k

    def decode(self, k, j):
        pos = [0] * j
        for a in range(j - 1, 0, -1):
            pos[a] = k & 15
            k >>= 4
        return k, pos

    def mirror(self, zeros, pos):
        empty = self.full & ~zeros & ~sum(1 << p for p in pos)
        return sum(1 << (self.n - 1 - i) for _, i in self.sites[empty]), [self.n - 1 - p for p in reversed(pos)]

    def zero_starts(self, letters, zeros):
        """All sets of sites in u from which the zeros come to the sites that they have in w."""
        done, part = [0], [(0, 0)]                   # part: (sites chosen since the last letter, zeros of u minus zeros of w)
        first = self.sites[letters][0][1]
        for i in range(first + 1, first + self.n + 1):
            b = 1 << i % self.n
            if letters & b:
                done = [x | m for x in done for m, d in part if d == 0]
                part = [(0, 0)]
            elif zeros & b:
                part = [(m | b, d) for m, d in part] + [(m, d - 1) for m, d in part if d]
            else:
                part = [(m | b, d + 1) for m, d in part] + part
        return done

    def arc(self, p, larger):
        """The site p and the sites to the left of it up to the first one with a larger letter."""
        g = self.arcs.get((p, larger))
        if g is None:
            g, q = 1 << p, (p - 1) % self.n
            while not larger >> q & 1:
                g |= 1 << q
                q = (q - 1) % self.n
            self.arcs[p, larger] = g
        return g

    # The states below describe the choices for u: for every site s of the letter 1 a list of pairs (sites used so far, code)

    def begin(self, letters, zeros, p):
        z_sets = self.zero_starts(letters, zeros)
        out = {}
        for b, s in self.sites[self.arc(p, letters & ~(1 << p))]:
            out[s] = [(z | b, self.turn[s][z]) for z in z_sets if not z & b]
        return out

    def step(self, states, arc):
        n, sites = self.n, self.sites
        return {s: [(u | b, k << 4 | (i - s) % n) for u, k in l for b, i in sites[arc & ~u]] for s, l in states.items()}

    def rows(self, states, arc, table):
        """The last letter but one: the lines of the table that belong to the choices."""
        n, sites = self.n, self.sites
        return {s: [table[k << 4 | (i - s) % n] for u, k in l for b, i in sites[arc & ~u]] for s, l in states.items()}

    def two_values(self, rows, x, y):
        """The two numbers N(w) for the letters j-1, j at the sites x, y and at the sites y, x. In the first case the letter j-1
        of u stands at one of the sites y+1, ..., x, in the second case at one of the others."""
        n = self.n
        v = total = 0
        for s, l in rows.items():
            xs, ys = (x - s) % n, (y - s) % n
            t = sum([c[n] for c in l])
            v += sum([c[xs + 1] for c in l]) - sum([c[ys + 1] for c in l]) + (t if xs < ys else 0)
            total += t
        return v, total - v

    def table(self, a, j, below):
        """N(w) for all words with a zeros, the letters 1..j and empty sites. The key is the code without the letter j. The entry c
        has the sums c[i] of N(w) over the words in which j stands at one of the sites 0..i-1."""
        n, tab = self.n, {}

        def put(k, last, v):
            if k not in tab:
                tab[k] = [0] * (n + 1)
            tab[k][last + 1] = v

        def place(letter, states, left, k):           # choose the site p of this letter in w among the sites left
            for b, p in self.sites[left]:
                rest = left & ~b
                arc = self.arc(p, rest)
                if letter < j - 2:
                    place(letter + 1, self.step(states, arc), rest, k << 4 | p)
                else:
                    finish(self.rows(states, arc, below), rest, k << 4 | p)

        def finish(rows, rest, k):
            (_, x), (_, y) = self.sites[rest]
            v, w = self.two_values(rows, x, y)
            put(k << 4 | x, y, v)
            put(k << 4 | y, x, w)

        for others in combinations(range(1, n), j - 1):
            left = sum(1 << i for i in others)
            for z in combinations([i for i in range(1, n) if not left >> i & 1], a):
                zeros = sum(1 << i for i in z)
                states = self.begin(left | 1, zeros, 0)
                if j == 2:
                    put(zeros, others[0], sum(below[k] for l in states.values() for _, k in l))
                elif j == 3:
                    finish({s: [below[k] for _, k in l] for s, l in states.items()}, left, zeros)
                else:
                    place(2, states, left, zeros)
        for c in tab.values():
            t = 0
            for i in range(n + 1):
                if c[i]:
                    t += c[i]
                c[i] = t
        return tab

    def choices(self, zeros, pos, last):
        """The states after the letters 1..last."""
        letters = sum(1 << p for p in pos)
        states, larger = self.begin(letters, zeros, pos[0]), letters & ~(1 << pos[0])
        for p in pos[1:last]:
            larger &= ~(1 << p)
            states = self.step(states, self.arc(p, larger))
        return states, larger

    def value(self, zeros, pos, table):
        """N(w) for a single word with at least three letters."""
        p, x, y = pos[-3:]
        if len(pos) == 3:
            rows = {s: [table[k] for _, k in l] for s, l in self.choices(zeros, pos, 1)[0].items()}
        else:
            states, larger = self.choices(zeros, pos, len(pos) - 3)
            rows = self.rows(states, self.arc(p, larger & ~(1 << p)), table)
        return self.two_values(rows, x, y)[0]

    def above(self, zeros, pos):
        """The codes of all words u that are turned into the given word."""
        return [k for l in self.choices(zeros, pos, len(pos) - 1)[0].values() for _, k in l]

    def count(self, words, a):
        """N(w) for permutations w. The letters 2..a are removed from below (the letter 1 is the first zero), the others from above."""
        n = self.n
        top = [self.code(1 << w.index(1), [w.index(x) for x in range(2, n)]) for w in words]
        level, layers, j = list(dict.fromkeys(top)), [], n - 2
        for _ in range(a - 1):
            up = {}
            for k in level:
                up[k] = [self.code(*self.mirror(*self.decode(q, j - 1))) for q in self.above(*self.mirror(*self.decode(k, j)))]
            layers.append(up)
            level = list(dict.fromkeys(q for v in up.values() for q in v))
            j -= 1
        z_sets = [sum(1 << i for i in z) for z in combinations(range(1, n), a)]
        tab = {z: len(self.zero_starts(1, z)) for z in z_sets}
        for i in range(2, j):
            tab = self.table(a, i, tab)
        val = {k: self.value(*self.decode(k, j), tab) for k in level}
        for up in reversed(layers):
            val = {k: sum(map(val.__getitem__, v)) for k, v in up.items()}
        return [val[k] for k in top]


def queues_from_the_definition(n):
    """The number of multi-line queues for every bottom row, by carrying out the walk for all sets of sites in all rows."""
    row = {(0,) * n: 1}                              # 0 is an empty site here
    for m in range(1, n):
        new = {}
        for u, number in row.items():
            for sites in combinations(range(n), m):
                w, free = [0] * n, set(sites)
                for a in range(1, m):
                    i = u.index(a)
                    while i not in free:
                        i = (i + 1) % n
                    w[i] = a
                    free.remove(i)
                w[free.pop()] = m
                new[tuple(w)] = new.get(tuple(w), 0) + number
        row = new
    return {tuple(x or n for x in w): number for w, number in row.items()}


def is_ascending(word):
    """Up to a rotation."""
    i = word.index(min(word))
    turned = word[i:] + word[:i]
    return turned == sorted(turned)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "examples.json"), encoding="utf-8") as f:
        examples = json.load(f)["equal rates"]

    print("The way of counting, tested for n = 6 and n = 7")
    for n, a in ((6, 2), (7, 2), (7, 3)):
        small = queues_from_the_definition(n)
        perms = list(permutations(range(1, n + 1)))[:720]
        check(Ring(n).count(perms, a) == [small[p] for p in perms], "n = %d, %d zeros: the same numbers for %d words" % (n, a, len(perms)))

    print("The examples with n = 13")
    words, n = [], 13
    for example in examples:
        word, k = example["word"], example["k"]
        check(sorted(word) == list(range(1, n + 1)), "k = %d: the word is a permutation of 1..13" % k)
        sites = [i for i in range(n) if word[i] > k]
        fillings = []
        for shift in range(n - k):
            w = list(word)
            for i, site in enumerate(sites):
                w[site] = k + 1 + (i + shift) % (n - k)
            fillings.append(w)
        check(sorted(fillings) == sorted(example["ascending"]) and all(is_ascending([x for x in w if x > k]) for w in fillings),
              "the other %d words are the cyclically ascending fillings of the same places" % len(fillings))
        check(not is_ascending([x for x in word if x > k]), "the word itself is not cyclically ascending")
        words += [word] + example["ascending"]
    got = Ring(n).count(words, 5)
    for example in examples:
        some, got = got[:len(example["queues"])], got[len(example["queues"]):]
        for w, number in zip([example["word"]] + example["ascending"], some):
            print("  %-32s %d" % (" ".join(map(str, w)), number))
        check(some == example["queues"], "k = %d: the numbers of queues are those of the paper" % example["k"])
        check(some[0] > max(some[1:]), "the word is more probable than every cyclically ascending one, factor %.6f" % (some[0] / max(some[1:])))
    print("CONFIRMED")


if __name__ == "__main__":
    main()
