// Equal rates, n = 13: exact numbers of multi-line queues for the two examples of the paper, in two ways.
//
// By Lemma 2.2 of the paper the words of row m-1 that are turned into a given word w of row m are found by moving every letter
// a < m of w to the left, at most to the site after the next larger letter, to different sites. The program goes up from the bottom
// row, keeps the words that are needed in every row, and then adds up from the top. It does the same for the mirror images of the
// words (i -> 14-i, and the ring read backwards). With equal rates the process is symmetric, so both numbers have to agree, although
// the two calculations have different words in their rows.
//
// c++ -O3 -std=c++17 -o thirteen thirteen.cpp && ./thirteen      (a few minutes and 1 GB, needs gcc or clang)
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>
using std::string;
using std::vector;
typedef unsigned __int128 big;
typedef uint64_t u64;
typedef vector<int> Word;

static const int n = 13;

static string text(big x) {
    string s;
    do s += char('0' + int(x % 10)); while (x /= 10);
    std::reverse(s.begin(), s.end());
    return s;
}

// the code of a word with letters 1..m: four binary digits for the site of every letter a = 2..m, relative to the letter 1
static u64 code(const int *site, int m) {
    u64 c = 0;
    for (int a = 2; a <= m; a++) c = c << 4 | u64((site[a] - site[1] + n) % n);
    return c;
}

template <class F> static void place(const unsigned *arc, int a, int m, unsigned used, int *site, F &f) {
    if (a == m) { f(code(site, m - 1)); return; }
    for (unsigned c = arc[a] & ~used; c; c &= c - 1) {
        site[a] = __builtin_ctz(c);
        place(arc, a + 1, m, used | 1u << site[a], site, f);
    }
}

template <class F> static void words_above(u64 c, int m, F f) {
    int site[16];
    site[1] = 0;
    for (int a = m; a >= 2; a--) site[a] = c & 15, c >>= 4;
    unsigned larger = 1u << site[m], arc[16];
    for (int a = m - 1; a >= 1; a--) {
        arc[a] = 0;
        for (int p = site[a]; !(larger >> p & 1); p = p ? p - 1 : n - 1) arc[a] |= 1u << p;
        larger |= 1u << site[a];
    }
    int from[16];
    place(arc, 1, m, 0, from, f);
}

static void unique(vector<u64> &v) { std::sort(v.begin(), v.end()); v.erase(std::unique(v.begin(), v.end()), v.end()); }
static size_t find(const vector<u64> &v, u64 x) { return std::lower_bound(v.begin(), v.end(), x) - v.begin(); }

static vector<big> count(const vector<Word> &words) {
    vector<u64> bottom;
    for (const Word &w : words) {
        int site[16];
        for (int i = 0; i < n; i++) site[w[i]] = i;
        bottom.push_back(code(site, n - 1));
    }
    vector<vector<u64>> need(n);
    need[n - 1] = bottom;
    unique(need[n - 1]);
    for (int m = n - 1; m >= 2; m--) {
        vector<u64> &v = need[m - 1];
        size_t limit = 50000000;
        for (u64 c : need[m]) {
            words_above(c, m, [&](u64 x) { v.push_back(x); });
            if (v.size() > limit) unique(v), limit = std::max(limit, 2 * v.size());
        }
        unique(v);
    }
    vector<big> number(1, 1);
    for (int m = 2; m < n; m++) {
        vector<big> next(need[m].size(), 0);
        for (size_t i = 0; i < next.size(); i++) words_above(need[m][i], m, [&](u64 x) { next[i] += number[find(need[m - 1], x)]; });
        number.swap(next);
    }
    vector<big> out;
    for (u64 c : bottom) out.push_back(number[find(need[n - 1], c)]);
    return out;
}

static bool example(const Word &word, int k, const char *known) {
    vector<Word> words(1, word), mirror;
    vector<int> free;
    for (int i = 0; i < n; i++) if (word[i] > k) free.push_back(i);
    for (int shift = 0; shift < n - k; shift++) {                   // the cyclically ascending fillings
        Word w = word;
        for (int i = 0; i < n - k; i++) w[free[i]] = k + 1 + (i + shift) % (n - k);
        words.push_back(w);
    }
    for (const Word &w : words) {
        Word v(w.rbegin(), w.rend());
        for (int &x : v) x = n + 1 - x;
        mirror.push_back(v);
    }
    vector<big> a = count(words), b = count(mirror);
    big best = *std::max_element(a.begin() + 1, a.end());
    bool good = a == b && a[0] > best && text(a[0]) == known;
    printf("k = %d: the first word against the %d cyclically ascending ones\n", k, n - k);
    for (size_t i = 0; i < words.size(); i++) {
        printf("  ");
        for (int x : words[i]) printf(" %d", x);
        printf(" : %s, mirror image %s\n", text(a[i]).c_str(), text(b[i]).c_str());
    }
    printf("  factor %.6f, %s\n", double(a[0]) / double(best), good ? "ok" : "WRONG");
    fflush(stdout);
    return good;
}

int main() {
    bool good = example({2, 4, 1, 7, 8, 9, 10, 11, 12, 5, 3, 6, 13}, 5, "255645104512645164240");
    good = example({1, 2, 5, 3, 8, 9, 10, 11, 12, 6, 4, 7, 13}, 6, "537123090555936561600") && good;
    puts(good ? "CONFIRMED" : "NOT CONFIRMED");
    return good ? 0 : 1;
}
