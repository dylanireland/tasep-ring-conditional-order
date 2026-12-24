// Equal rates, every word: checks the conjecture of Aas and Sjostrand for 4 <= n <= N, all k <= n-3 and all places of the letters 1..k.
// (For k >= n-2 there is nothing to check: every order of at most two letters is cyclically ascending and cyclically descending.)
//
// N(w) is the number of multi-line queues with bottom row w. The program computes N(w) for all words, in whole numbers with 128
// bits, by carrying out every row of the queues. Then it checks the balance equation of every word, (number of letters with a larger
// left neighbor) * N(w) = sum of N(v) over the words v from which w is entered. So the numbers are proportional to the stationary
// probabilities, whatever one thinks of the way in which they were found.
//
// Words are taken up to rotation, with the letter 1 at site 0. They are numbered in a mixed radix system: the first digit is the place
// of the letter 2 among the free sites, the next one the place of the letter 3, and so on. For given k the fillings of one placement of
// the letters 1..k are therefore (n-k)! consecutive numbers.
//
// c++ -O3 -std=c++17 -o all_words all_words.cpp && ./all_words 12      (a few minutes and 1 GB, needs gcc or clang)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using std::string;
using std::vector;
typedef unsigned __int128 big;
typedef uint64_t u64;

static int n;
static unsigned all_sites;

static string text(big x) {
    string s;
    do s += char('0' + int(x % 10)); while (x /= 10);
    std::reverse(s.begin(), s.end());
    return s;
}

// site[a] is the site of the letter a, for a = 1..m, and site[1] = 0
static u64 number_of(const int *site, int m) {
    unsigned free = all_sites & ~1u;
    u64 r = 0;
    for (int a = 2; a <= m; a++) {
        unsigned here = 1u << site[a];
        r = r * (n - a + 1) + __builtin_popcount(free & (here - 1));
        free &= ~here;
    }
    return r;
}

static void word_of(u64 r, int m, int *site) {
    int digit[32];
    for (int a = m; a >= 2; a--) digit[a] = r % (n - a + 1), r /= n - a + 1;
    unsigned free = all_sites & ~1u;
    site[1] = 0;
    for (int a = 2; a <= m; a++) {
        unsigned f = free;
        for (int i = 0; i < digit[a]; i++) f &= f - 1;
        site[a] = __builtin_ctz(f);
        free &= ~(1u << site[a]);
    }
}

static void turn(int *site, int m) {
    int s = site[1];
    for (int a = 1; a <= m; a++) site[a] = site[a] >= s ? site[a] - s : site[a] - s + n;
}

static vector<big> count_queues() {
    vector<big> row(1, 1);
    for (int m = 2; m < n; m++) {
        u64 size = 1;
        for (int a = 2; a <= m; a++) size *= n - a + 1;
        vector<big> next(size, 0);
        vector<unsigned> sets;
        for (unsigned s = 0; s <= all_sites; s++) if (__builtin_popcount(s) == m) sets.push_back(s);
        int from[32], to[32];
        for (u64 r = 0; r < row.size(); r++) {
            word_of(r, m - 1, from);
            for (unsigned s : sets) {
                unsigned free = s;
                for (int a = 1; a < m; a++) {                       // to the first free site at from[a] or to the right of it
                    u64 twice = (u64(free) | u64(free) << n) >> from[a];
                    int p = from[a] + __builtin_ctzll(twice);
                    if (p >= n) p -= n;
                    to[a] = p;
                    free &= ~(1u << p);
                }
                to[m] = __builtin_ctz(free);
                turn(to, m);
                next[number_of(to, m)] += row[r];
            }
        }
        row.swap(next);
    }
    return row;
}

static u64 broken_balance(const vector<big> &N) {
    u64 bad = 0;
    int site[32], letter[32], other[32];
    for (u64 r = 0; r < N.size(); r++) {
        word_of(r, n - 1, site);
        for (int i = 0; i < n; i++) letter[i] = n;
        for (int a = 1; a < n; a++) letter[site[a]] = a;
        for (int i = 0; i < n; i++) site[letter[i]] = i;
        big out = 0, in = 0;
        for (int i = 0; i < n; i++) {
            int left = i ? i - 1 : n - 1;
            if (letter[left] > letter[i]) { out += N[r]; continue; }
            std::copy(site, site + n + 1, other);
            std::swap(other[letter[left]], other[letter[i]]);
            turn(other, n - 1);
            in += N[number_of(other, n - 1)];
        }
        bad += in != out;
    }
    return bad;
}

struct Quotient { double value = 1e99; big above = 0, below = 1; void lower(big a, big b) { double v = double(a) / double(b); if (v < value) value = v, above = a, below = b; } };

int main(int argc, char **argv) {
    int last = argc > 1 ? atoi(argv[1]) : 12;
    bool good = true;
    for (n = 4; n <= last; n++) {
        all_sites = (1u << n) - 1;
        vector<big> N = count_queues();
        u64 bad = broken_balance(N), failures = 0;
        Quotient first, second;
        // k = 0: up to rotation 1 2 ... n (number 0) has to be the most probable word and 1 n ... 3 2 (the last number) the least probable
        big most = 0, least = ~big(0);
        for (u64 r = 1; r < N.size(); r++) most = std::max(most, N[r]);
        for (u64 r = 0; r + 1 < N.size(); r++) least = std::min(least, N[r]);
        failures += (most >= N[0]) + (least <= N.back());
        first.lower(N[0], most);
        second.lower(least, N.back());
        for (int k = 1; k <= n - 3; k++) {
            int g = n - k;
            u64 block = 1;
            for (int i = 2; i <= g; i++) block *= i;
            vector<char> up(block, 0), down(block, 0);              // the ascending and the descending fillings of a block
            for (int shift = 0; shift < g; shift++) for (int d = 0; d < 2; d++) {
                vector<int> place(g), free(g);
                for (int i = 0; i < g; i++) place[d ? (shift + g - i) % g : (shift + i) % g] = i, free[i] = i;
                u64 r = 0;
                for (int l = 0; l < g - 1; l++) {
                    auto it = std::find(free.begin(), free.end(), place[l]);
                    r = r * (g - l) + (it - free.begin());
                    free.erase(it);
                }
                (d ? down : up)[r] = 1;
            }
            for (u64 b = 0; b < N.size(); b += block) {
                big best_up = 0, best_other = 0, least_down = ~big(0), least_other = ~big(0);
                for (u64 r = 0; r < block; r++) {
                    big x = N[b + r];
                    if (up[r]) best_up = std::max(best_up, x); else best_other = std::max(best_other, x);
                    if (down[r]) least_down = std::min(least_down, x); else least_other = std::min(least_other, x);
                }
                if (best_other >= best_up) failures++;
                if (least_other <= least_down) failures++;
                first.lower(best_up, best_other);
                second.lower(least_other, least_down);
            }
        }
        printf("n = %d: %llu words up to rotation, broken balance equations %llu, failures of the conjecture %llu\n", n, (unsigned long long)N.size(), (unsigned long long)bad, (unsigned long long)failures);
        printf("   smallest quotient best ascending / best other       %.6f = %s / %s\n", first.value, text(first.above).c_str(), text(first.below).c_str());
        printf("   smallest quotient least other / least descending    %.6f = %s / %s\n", second.value, text(second.above).c_str(), text(second.below).c_str());
        fflush(stdout);
        good = good && !bad && !failures;
    }
    puts(good ? "CONFIRMED" : "NOT CONFIRMED");
    return good ? 0 : 1;
}
