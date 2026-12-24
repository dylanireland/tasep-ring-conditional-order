#!/usr/bin/env python3
"""Second check for the paper "On a conjecture of Aas and Sjostrand about the TASEP on a ring". No code is shared with the other programs.

A. For the examples with six letters the balance equations of the process are solved directly, by elimination with fractions. No
   multi-line queues are used here. The table of the paper and the claims about the examples are read off from the solution.
B. The weights of single words are computed from the bottom row upwards: by Lemma 2.2 the words that are turned into a given word w
   are found by moving the letters of w to the left, each one at most to the next larger letter. The result is compared with A, and
   then used for the example with eight letters and for the rates that belong to the proof of Theorem 1.3.
C. Equal rates: the conjecture for 4 <= n <= 8, all k <= n-3 and all places of the letters 1..k, with the smallest quotients of Table 2.

Python 3.8 or later, no other packages, less than a minute. The last line has to be CONFIRMED.
"""
import json
import os
import sys
from fractions import Fraction as F
from itertools import permutations


def claim(ok, text):
    print("%s %s" % ("right:" if ok else "WRONG:", text))
    sys.stdout.flush()
    if not ok:
        print("NOT CONFIRMED")
        raise SystemExit(1)


# A. The process itself. A state is a word, as a string of digits, turned so that it begins with 1.

def turn(s):
    i = s.index("1")
    return s[i:] + s[:i]


def solve(n, rate):
    """The stationary law on the words up to rotation. rate[a] is the rate of the letter a."""
    states = ["1" + "".join(p) for p in permutations("23456789"[:n - 1])]
    number = {s: i for i, s in enumerate(states)}
    size = len(states)
    jumps = [[F(0)] * size for _ in states]
    for s, i in number.items():
        for q in range(n):
            left, me = s[q - 1], s[q]
            if left > me:
                letters = list(s)
                letters[q - 1], letters[q] = me, left
                jumps[i][number[turn("".join(letters))]] += rate[int(me)]
    original = [row[:] for row in jumps]
    # remove the states one by one, the last one first. Only sums and quotients of positive numbers occur.
    leave = [None] * size
    for k in range(size - 1, 0, -1):
        leave[k] = sum(jumps[k][:k])
        row = [(j, x) for j, x in enumerate(jumps[k][:k]) if x]
        for i in range(k):
            if jumps[i][k]:
                f = jumps[i][k] / leave[k]
                for j, x in row:
                    if j != i:
                        jumps[i][j] += f * x
    law = [F(1)] + [F(0)] * (size - 1)
    for k in range(1, size):
        law[k] = sum(law[i] * jumps[i][k] for i in range(k) if jumps[i][k]) / leave[k]
    # check: every state is left as often as it is entered, and every state can be reached from every other one
    inflow = [F(0)] * size
    for i, row in enumerate(original):
        for j, x in enumerate(row):
            if x:
                inflow[j] += law[i] * x
    claim(all(inflow[i] == law[i] * sum(original[i]) for i in range(size)) and min(law) > 0,
          "rates %s: the law solves all %d balance equations" % ([str(rate[a]) for a in range(1, n)], size))
    for direction in (0, 1):
        seen, stack = {0}, [0]
        while stack:
            i = stack.pop()
            for j in range(size):
                if j not in seen and (original[i][j] if direction == 0 else original[j][i]):
                    seen.add(j)
                    stack.append(j)
        if len(seen) != size:
            claim(False, "the process is irreducible")
    total = sum(law) * n
    return {s: law[i] / total for s, i in number.items()}


def shifts(order):
    return {order[i:] + order[:i] for i in range(len(order))}


def fillings(word, k):
    """All words with the letters 1..k at the same places, split into ascending, descending and other ones. For k = 0 all
    permutations that begin with 1, that is, all permutations up to rotation."""
    n = len(word)
    if k == 0:
        words = ["1" + "".join(p) for p in permutations("23456789"[:n - 1])]
        return {w: "up" if w == min(words) else "down" if w == max(words) else "" for w in words}
    up = "".join(str(a) for a in range(k + 1, n + 1))
    kinds = {}
    for order in permutations(up):
        letters = iter(order)
        w = "".join(c if int(c) <= k else next(letters) for c in word)
        o = "".join(order)
        kinds[w] = "up" if o in shifts(up) else "down" if o in shifts(up[::-1]) else ""
    return kinds


def excess(word, k, half, weight):
    kinds = fillings(word, k)
    if half == 1:
        return F(weight(word)) / max(weight(w) for w, kind in kinds.items() if kind == "up") if kinds[word] != "up" else F(0)
    return min(weight(w) for w, kind in kinds.items() if kind == "down") / F(weight(word)) if kinds[word] != "down" else F(0)


# B. From the bottom row upwards. t[a] is the inverse rate of the letter a, "." an empty site.

class Upwards:
    def __init__(self, n, t):
        self.n, self.t, self.known = n, t, {}

    def weight(self, w):
        """w has the letters 1..m once each and empty sites."""
        m = sum(c != "." for c in w)
        if m == 1:
            return self.t[1] ** (self.n - 1)
        w = turn(w)
        if w not in self.known:
            self.known[w] = self.sum_over_starts(w, m)
        return self.known[w]

    def sum_over_starts(self, w, m):
        n, t = self.n, self.t
        site = {int(c): i for i, c in enumerate(w) if c != "."}
        paths = []                                                  # for a = 1..m-1: the possible starting sites with the empty sites visited
        for a in range(1, m):
            here, visited, options = site[a], [], []
            options.append((here, ()))
            i = (here - 1) % n
            while w[i] == "." or int(w[i]) < a:
                if w[i] == ".":
                    visited.append(i)
                options.append((i, tuple(visited)))
                i = (i - 1) % n
                if i == here:
                    break
            paths.append(options)
        total = 0
        new = ["."] * n
        first = {}

        def place(a, factor):
            nonlocal total
            if a == m:
                total += factor * t[m] ** (n - m - len(first)) * self.weight("".join(new))
                return
            for start, visited in paths[a - 1]:
                if new[start] == ".":
                    new[start] = str(a)
                    mine = [i for i in visited if i not in first]
                    for i in mine:
                        first[i] = a
                    place(a + 1, factor * t[a] ** len(mine))
                    for i in mine:
                        del first[i]
                    new[start] = "."

        place(1, 1)
        return total

    def permutation(self, w):
        return self.weight(w.replace(str(self.n), "."))


def inverse(rates):
    """Whole numbers t[1], t[2], ... that are proportional to 1/rate."""
    product = 1
    for r in rates:
        product *= r
    return [None] + [product // r for r in rates]


def main():
    folder = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(folder, "examples.json"), encoding="utf-8"))
    print("A. Six letters, the balance equations solved directly")
    for e in data["given rates"]:
        if e["n"] != 6:
            continue
        word = "".join(map(str, e["word"]))
        law = solve(6, [None] + [F(r) for r in e["rates"]])
        x = excess(word, e["k"], e["half"], lambda w: law[turn(w)])
        claim(x > 1, "half %d fails: factor %.5f for the word %s" % (e["half"], x, word))
        for w, p in e.get("probabilities", {}).items():
            claim(law[w] == F(p), "the probability of %s is %s = %.6g" % (w, p, law[w]))
        up = Upwards(6, inverse(e["rates"]))
        z = 6 * sum(up.permutation(w) for w in law)
        claim(all(F(up.permutation(w), z) == p for w, p in law.items()), "the weights from the multi-line queues give the same law")

    print("B. Other examples, from the bottom row upwards")
    for e in data["given rates"]:
        if e["n"] == 8:
            word = "".join(map(str, e["word"]))
            x = excess(word, e["k"], e["half"], Upwards(8, inverse(e["rates"])).permutation)
            claim(x > 1, "rates %s: half %d fails, factor %.7f for the word %s" % (e["rates"], e["half"], x, word))
    for e in data["theorem"]:
        word = "".join(map(str, e["word"]))
        x = excess(word, e["k"], e["half"], Upwards(e["n"], [None] + [10 ** a for a in e["exponents"]]).permutation)
        claim(x > 1, "n = %d, k = %d, half %d: factor %.6g for the word %s" % (e["n"], e["k"], e["half"], x, word))

    print("C. Equal rates")
    for n in range(4, 9):
        up = Upwards(n, [None] + [1] * (n - 1))
        smallest = [None, None]
        for k in range(0, n - 2):
            done = set()
            for p in permutations("23456789"[:n - 1]):
                word = "1" + "".join(p)
                place = "".join(c if int(c) <= k else "." for c in word)
                if place in done:
                    continue
                done.add(place)
                kinds = fillings(word, k)
                asc = max(up.permutation(w) for w, kind in kinds.items() if kind == "up")
                desc = min(up.permutation(w) for w, kind in kinds.items() if kind == "down")
                a = F(asc, max(up.permutation(w) for w, kind in kinds.items() if kind != "up"))
                b = F(min(up.permutation(w) for w, kind in kinds.items() if kind != "down"), desc)
                smallest = [a if smallest[0] is None else min(a, smallest[0]), b if smallest[1] is None else min(b, smallest[1])]
        claim(min(smallest) > 1 and [str(x) for x in smallest] == data["equal rates, smallest quotients"][str(n)],
              "n = %d: the conjecture is true, smallest quotients %s = %.4f and %s = %.4f" % (n, smallest[0], smallest[0], smallest[1], smallest[1]))
    print("CONFIRMED")


if __name__ == "__main__":
    main()
