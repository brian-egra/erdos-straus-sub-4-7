#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <algorithm>
#include <thread>
#include <atomic>
#include <iomanip>
#include <unordered_set>

using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static inline u64 mod_pow(u64 a, u64 e, u64 m) {
    u64 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = (u128)r * a % m;
        a = (u128)a * a % m;
        e >>= 1;
    }
    return r;
}

static inline int legendre(u64 a, u64 p) {
    u64 r = mod_pow(a % p, (p - 1) / 2, p);
    if (r == 0) return 0;
    return (r == 1) ? 1 : -1;
}

static std::vector<int> sieve_primes(int N) {
    std::vector<bool> is_p(N + 1, true);
    is_p[0] = is_p[1] = false;
    for (int i = 2; (i64)i * i <= N; ++i)
        if (is_p[i])
            for (int j = i * i; j <= N; j += i) is_p[j] = false;
    std::vector<int> ps;
    for (int i = 2; i <= N; ++i) if (is_p[i]) ps.push_back(i);
    return ps;
}

static bool is_squarefree(int n) {
    for (int d = 2; d * d <= n; ++d)
        if (n % (d * d) == 0) return false;
    return true;
}

static double dedekind_psi(int k) {
    double res = 1.0;
    int t = k;
    for (int d = 2; d * d <= t; ++d) {
        if (t % d == 0) {
            res *= (d + 1);
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) res *= (t + 1);
    return res;
}

static void get_divisors(u64 n, std::vector<u64>& divs) {
    divs.clear();
    divs.push_back(1);
    u64 t = n;
    for (u64 d = 2; d * d <= t; ++d) {
        if (t % d == 0) {
            int cnt = 0;
            while (t % d == 0) { t /= d; ++cnt; }
            size_t sz = divs.size();
            u64 pw = 1;
            for (int c = 1; c <= cnt; ++c) {
                pw *= d;
                for (size_t i = 0; i < sz; ++i) divs.push_back(divs[i] * pw);
            }
        }
    }
    if (t > 1) {
        size_t sz = divs.size();
        for (size_t i = 0; i < sz; ++i) divs.push_back(divs[i] * t);
    }
}

int main() {
    const unsigned hw = std::thread::hardware_concurrency();
    const int NUM_THREADS = std::max(1, std::min(12, hw ? (int)hw : 4));
    const int Q_MIN = 2000;
    const int Q_MAX = 150000;
    auto all_primes = sieve_primes(Q_MAX);
    std::vector<int> qs;
    for (int p : all_primes) if (p >= Q_MIN) qs.push_back(p);

    std::cout << "=== M-SPLITTING LARGE-SIEVE WITNESS & ZERO-COLLISION BENCHMARK ===\n";
    std::cout << "Prime range q in [" << Q_MIN << ", " << Q_MAX << "], count = " << qs.size() << "\n\n";

    // Part 1: Measure A_{r0}(Y; Z) = sum_{q} omega_{r0}(q) / q as a function of Z for m = 4 and m = 5.
    // Exact injectivity box: b^2 < q, d^2 < q, d >= 3, gcd(b, d) = 1, m*b*d > Z, m*b*d < q, (r0*d + b) % k == 0.
    std::vector<int> Z_list = {1, 5, 11, 19, 31, 53, 89, 149};

    for (int m_num : {4, 5}) {
        std::cout << "--- m = " << m_num << " (r0 = 1, reduced square residue mod M) ---\n";
        std::cout << std::setw(5) << "Z"
                  << std::setw(14) << "A(r0=1)"
                  << std::setw(14) << "Ratio vs Z=1"
                  << std::setw(17) << "Theory sum1/psi"
                  << std::setw(13) << "TotalHits"
                  << std::setw(12) << "Collisions"
                  << std::setw(13) << "QR_Obst_OK" << "\n";

        double base_A1 = 0.0;
        for (int Z : Z_list) {
            std::vector<int> ks;
            double theory_sum = 0.0;
            for (int k = 1; k <= Z; ++k) {
                if (is_squarefree(k) && std::gcd(k, m_num) == 1) {
                    ks.push_back(k);
                    theory_sum += 1.0 / dedekind_psi(k);
                }
            }
            std::vector<double> thr_A(NUM_THREADS, 0.0);
            std::vector<u64> thr_hits(NUM_THREADS, 0);
            std::vector<u64> thr_coll(NUM_THREADS, 0);
            std::vector<u64> thr_qr_checked(NUM_THREADS, 0);
            std::vector<u64> thr_qr_ok(NUM_THREADS, 0);

            auto worker = [&](int tid) {
                std::vector<u64> divs;
                std::unordered_set<u64> seen;
                seen.reserve(256);
                size_t start = (qs.size() * tid) / NUM_THREADS;
                size_t end = (qs.size() * (tid + 1)) / NUM_THREADS;
                for (size_t idx = start; idx < end; ++idx) {
                    u64 q = qs[idx];
                    u64 lim = (u64)std::sqrt((double)(q - 1));
                    while ((lim + 1) * (lim + 1) < q) ++lim;
                    while (lim * lim >= q) --lim;
                    seen.clear();
                    u64 omega_q = 0;
                    for (int k : ks) {
                        u64 N0 = (u64)k * q + 1;
                        if (N0 % m_num != 0) continue;
                        u64 t = N0 / m_num;
                        get_divisors(t, divs);
                        for (u64 d : divs) {
                            if (d < 3 || d > lim) continue;
                            u64 rem = t / d;
                            for (u64 b : divs) {
                                if (b > lim) continue;
                                if (rem % b != 0) continue;
                                u64 mbd = (u64)m_num * b * d;
                                if (mbd <= (u64)Z || mbd >= q) continue;
                                if (std::gcd(b, d) != 1) continue;
                                if ((d + b) % k != 0) continue;
                                u64 inv_d = mod_pow(d, q - 2, q);
                                u64 res = (q - (u64)((u128)b * inv_d % q)) % q;
                                if (!seen.insert(res).second) {
                                    thr_coll[tid]++;
                                } else {
                                    omega_q++;
                                    if (m_num == 4) {
                                        thr_qr_checked[tid]++;
                                        if (legendre(res, q) == -1) thr_qr_ok[tid]++;
                                    }
                                }
                            }
                        }
                    }
                    thr_A[tid] += (double)omega_q / (double)q;
                    thr_hits[tid] += omega_q;
                }
            };

            std::vector<std::thread> threads;
            for (int t = 0; t < NUM_THREADS; ++t) threads.emplace_back(worker, t);
            for (auto& th : threads) th.join();

            double A_tot = 0.0; u64 hits = 0, coll = 0, qrc = 0, qro = 0;
            for (int t = 0; t < NUM_THREADS; ++t) {
                A_tot += thr_A[t]; hits += thr_hits[t]; coll += thr_coll[t];
                qrc += thr_qr_checked[t]; qro += thr_qr_ok[t];
            }
            if (Z == 1) base_A1 = A_tot;
            std::cout << std::setw(5) << Z
                      << std::setw(14) << std::fixed << std::setprecision(5) << A_tot
                      << std::setw(14) << std::setprecision(4) << (A_tot / base_A1)
                      << std::setw(17) << std::setprecision(4) << theory_sum
                      << std::setw(13) << hits
                      << std::setw(12) << coll;
            if (m_num == 4 && qrc > 0)
                std::cout << std::setw(12) << std::setprecision(2) << (100.0 * qro / qrc) << "%";
            else
                std::cout << std::setw(13) << "N/A";
            std::cout << "\n";
        }
        std::cout << "\n";
    }

    // Part 2: Uniformity across reduced square and non-square residues r0 mod M (m = 4, Z = 53)
    std::cout << "--- Uniformity across r0 mod M (m = 4, Z = 53, q in [2000, 150000]) ---\n";
    int Z_u = 53;
    std::vector<int> ks_u;
    for (int k = 1; k <= Z_u; ++k) if (is_squarefree(k) && std::gcd(k, 4) == 1) ks_u.push_back(k);
    std::vector<std::pair<std::string, u64>> r0_tests = {
        {"1 (1^2)", 1}, {"3481 (59^2)", 3481}, {"3721 (61^2)", 3721},
        {"4489 (67^2)", 4489}, {"59 (nonsq)", 59}, {"61 (nonsq)", 61}, {"67 (nonsq)", 67}
    };
    for (auto& [label, r0] : r0_tests) {
        std::vector<double> thr_A(NUM_THREADS, 0.0);
        std::vector<u64> thr_coll(NUM_THREADS, 0);
        auto worker = [&](int tid) {
            std::vector<u64> divs;
            std::unordered_set<u64> seen;
            size_t start = (qs.size() * tid) / NUM_THREADS;
            size_t end = (qs.size() * (tid + 1)) / NUM_THREADS;
            for (size_t idx = start; idx < end; ++idx) {
                u64 q = qs[idx];
                u64 lim = (u64)std::sqrt((double)(q - 1));
                while ((lim + 1) * (lim + 1) < q) ++lim;
                while (lim * lim >= q) --lim;
                seen.clear();
                u64 omega_q = 0;
                for (int k : ks_u) {
                    u64 N0 = (u64)k * q + 1;
                    if (N0 % 4 != 0) continue;
                    u64 t = N0 / 4;
                    get_divisors(t, divs);
                    for (u64 d : divs) {
                        if (d < 3 || d > lim) continue;
                        u64 rem = t / d;
                        for (u64 b : divs) {
                            if (b > lim) continue;
                            if (rem % b != 0) continue;
                            u64 mbd = 4 * b * d;
                            if (mbd <= (u64)Z_u || mbd >= q) continue;
                            if (std::gcd(b, d) != 1) continue;
                            if (((r0 % k) * (d % k) + b) % k != 0) continue;
                            u64 inv_d = mod_pow(d, q - 2, q);
                            u64 res = (q - (u64)((u128)b * inv_d % q)) % q;
                            if (!seen.insert(res).second) thr_coll[tid]++;
                            else omega_q++;
                        }
                    }
                }
                thr_A[tid] += (double)omega_q / (double)q;
            }
        };
        std::vector<std::thread> threads;
        for (int t = 0; t < NUM_THREADS; ++t) threads.emplace_back(worker, t);
        for (auto& th : threads) th.join();
        double A_tot = 0.0; u64 coll = 0;
        for (int t = 0; t < NUM_THREADS; ++t) { A_tot += thr_A[t]; coll += thr_coll[t]; }
        std::cout << "  r0 = " << std::setw(14) << label << " : A_{r0} = "
                  << std::fixed << std::setprecision(5) << A_tot
                  << ", collisions = " << coll << "\n";
    }
    return 0;
}
