# On a conjecture of Aas and Sjöstrand about the TASEP on a ring

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07611](https://hexagonmath.org/2612.07611).

In 2013 E. Aas and J. Sjöstrand made a conjecture about a random sorting process on a ring [1]. The paper in this
repository, [paper.tex](paper.tex), shows that it is false, for one of its two halves even in the case that they had
tested with a computer.

## The process

The numbers 1, 2, ..., n stand on a ring, one on every site. Every number has a clock that rings at random times.
When the clock of a number rings, the number changes places with its left neighbor if that neighbor is larger. So
small numbers keep moving to the left through the larger ones. The clocks may run at different speeds. The speed of
a clock is called the rate of its number.

After a long time every arrangement of the numbers has a fixed probability. In the literature this is the totally
asymmetric simple exclusion process (TASEP) with many species on a ring.

## The question and the answer

Somebody tells you where the numbers 1 to k are. What is the best guess for the order of the others, and what is
the worst one? The conjecture says: the best guess is always an ascending order, where on a ring 8 9 6 7 also counts
as ascending, and the worst guess is always a descending order. Aas and Sjöstrand had checked this for equal rates
and up to 10 numbers.

| | equal rates | rates of your choice |
| --- | --- | --- |
| the best guess is ascending | true for up to 12 numbers, false for 13 | false from 6 numbers on |
| the worst guess is descending | true for up to 12 numbers, open beyond | false from 6 numbers on |

An example with equal rates and 13 numbers. The numbers 1 to 5 are at these places:

    2 4 1 * * * * * * 5 3 * *

There are eight ascending ways to fill in 6 to 13. The best of them and a better one that is not ascending are

    2 4 1  8 9 10 11 12 13  5 3  6 7
    2 4 1  7 8 9 10 11 12   5 3  6 13

The second one is more probable by 0.28 percent. The probabilities are known exactly: they are proportional to
254926593475353676800 and 255645104512645164240.

An example with 6 numbers. The numbers 1 to 5 have the rates 10, 10, 100, 1, 1000 (the largest number needs no
clock), and the places are 1 * * * 2 *. Then 1 6 5 3 2 4 is a worse guess than all four descending ones, and even
the worst of these, 1 5 4 3 2 6, is seven times as probable.

For different rates the paper proves this for every n and k with k at least 2 and n - k at least 4: for suitable
rates both halves of the conjecture fail. In the second half the factor can be as large as one likes.

## Why it fails

For different rates there is a simple reason. A very fast number is almost never found directly behind a larger
one, because it passes it at once. So an order in which many fast numbers stand behind larger ones is very
improbable, and with one slow number among them the descending orders are not the extreme case any more. The other
half fails because very slow numbers can hardly be told apart from the largest one, which never moves by itself,
and then small effects decide. The proof does this with the leading terms of polynomials. It needs no computer.

For equal rates the examples were found by a search, and the proof is an exact count with a computer.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes a few seconds. It checks the examples with
different rates, the statements of the paper about small rings, and the lemmas in the proofs for up to 6 numbers.

    python3 second_check.py

This also takes a few seconds and shares no code with the first program. For 6 numbers it solves the equations of
the process directly.

    python3 equal_rates.py

This takes a little more than a minute and 500 MB of memory. It counts the "multi-line queues" that belong to the
examples with 13 numbers. These counts are proportional to the probabilities.

    c++ -O3 -std=c++17 -o all_words all_words.cpp && ./all_words 12
    c++ -O3 -std=c++17 -o thirteen thirteen.cpp && ./thirteen

These need gcc or clang, 1 GB of memory and a few minutes each. The first one checks equal rates for up to 12
numbers, for every arrangement. The second one counts the examples with 13 numbers in two other ways.

The last line of every program has to be CONFIRMED. All of them use whole numbers and fractions, without rounding.

## Earlier work

- Aas and Sjöstrand [1] stated the conjecture. They proved that the order of the large numbers does not depend on
  the order of the small ones if the small ones stand side by side.
- If no places are given, the best guess for equal rates should be 1 2 ... n. This is part of a conjecture of
  Lam [2]. Aas [3] extended it to different rates, tested it for up to 10 numbers, and noted that the other half is
  easy in this case. The results here say nothing against this conjecture.
- The formula for the probabilities comes from Ferrari and Martin [4], for different rates from Ayyer and
  Linusson [5] and from Arita and Mallick [6].
- Later work: on 28 December 2026 S. Senge gave [a proof](https://github.com/ssenge/LAIF/tree/HEAD/laif/tasep-ring-three-largest)
  that the conjecture is true for all rates if n - k = 3, which answers a question of the paper.

How the work was made is stated in the Acknowledgments of the paper.

1. E. Aas and J. Sjöstrand, [A product formula for the TASEP on a ring](https://arxiv.org/abs/1312.2493), *Random
   Structures & Algorithms* 48 (2016), 247-259.
2. T. Lam, [The shape of a random affine Weyl group element and random core
   partitions](https://arxiv.org/abs/1102.4405), *Annals of Probability* 43 (2015), 1643-1662.
3. E. Aas, [A Markov process on cyclic words](https://urn.kb.se/resolve?urn=urn:nbn:se:kth:diva-156862), Ph.D.
   thesis, KTH Stockholm, 2014.
4. P. A. Ferrari and J. B. Martin, [Stationary distributions of multi-type totally asymmetric exclusion
   processes](https://arxiv.org/abs/math/0501291), *Annals of Probability* 35 (2007), 807-832.
5. A. Ayyer and S. Linusson, [An inhomogeneous multispecies TASEP on a ring](https://arxiv.org/abs/1206.0316),
   *Advances in Applied Mathematics* 57 (2014), 21-43.
6. C. Arita and K. Mallick, [Matrix product solution to an inhomogeneous multi-species
   TASEP](https://arxiv.org/abs/1209.1913), *Journal of Physics A* 46 (2013), 085002.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and [LICENSE-TEXT.md](LICENSE-TEXT.md). To
cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this repository" button on GitHub.
