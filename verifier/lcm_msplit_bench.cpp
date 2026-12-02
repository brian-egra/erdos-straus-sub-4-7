#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <vector>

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
    return (r == 0) ? 0 : ((r == 1) ? 1 : -1);
}

static std::vector<int> sieve_primes(int N) {
    std::vector<bool> is_p(N + 1, true);
    is_p[0] = is_p[1] = false;
    for (int i = 2; (i64)i * i <= N; ++i)
        if (is_p[i])
            for (int j = i * i; j <= N; j += i) is_p[j] = false;
    std::vector<int> ps;
    for (int i = 2; i <= N; ++i)
        if (is_p[i]) ps.push_back(i);
    return ps;
}

static bool is_squarefree(int n) {
    for (int d = 2; d * d <= n; ++d)
        if (n % (d * d) == 0) return false;
    return true;
}

static double dedekind_psi_all(int k) {
    double res = (double)k;
    int t = k;
    for (int d = 2; d * d <= t; ++d) {
        if (t % d == 0) {
            res *= (1.0 + 1.0 / d);
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) res *= (1.0 + 1.0 / t);
    return res;
}

static void get_divisors(u64 n, std::vector<u64>& divs) {
    divs.clear();
    divs.push_back(1);
    u64 t = n;
    for (u64 d = 2; d * d <= t; ++d) {
        if (t % d == 0) {
            int cnt = 0;
            while (t % d == 0) {
                t /= d;
                ++cnt;
            }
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
    const int hw = (int)std::thread::hardware_concurrency();
    const int NUM_THREADS = std::max(1, std::min(12, hw > 0 ? hw : 4));
    const int Q_MIN = 2000;
    const int Q_MAX = 150000;
    auto all_primes = sieve_primes(Q_MAX);
    std::vector<int> qs;
    for (int p : all_primes)
        if (p >= Q_MIN) qs.push_back(p);

    std::cout << "=== FULL-LCM M-SPLITTING BENCHMARK (ALL k <= Z, INCLUDING PRIME POWERS) ===\n";
    std::cout << "Prime range q in [" << Q_MIN << ", " << Q_MAX << "], count = " << qs.size() << "\n\n";

    std::vector<int> Z_list = {1, 9, 19, 31, 53};
    for (int m_num : {4, 5}) {
        std::cout << "--- m = " << m_num
                  << " (r0 = 1, comparing squarefree k vs all k <= Z via M = lcm(1..Z)) ---\n";
        std::cout << std::setw(5) << "Z"
                  << std::setw(13) << "A_sf"
                  << std::setw(13) << "A_all"
                  << std::setw(12) << "All/Sf Gain"
                  << std::setw(13) << "Theory Gain"
                  << std::setw(12) << "Hits_all"
                  << std::setw(12) << "Collisions"
                  << std::setw(12) << "QR_Obst" << "\n";

        for (int Z : Z_list) {
            std::vector<int> ks_sf, ks_all;
            double th_sf = 0.0, th_all = 0.0;
            for (int k = 1; k <= Z; ++k) {
                if (std::gcd(k, m_num) == 1) {
                    ks_all.push_back(k);
                    th_all += 1.0 / dedekind_psi_all(k);
                    if (is_squarefree(k)) {
                        ks_sf.push_back(k);
                        th_sf += 1.0 / dedekind_psi_all(k);
                    }
                }
            }
            auto run_mode = [&](const std::vector<int>& ks) {
                std::vector<double> thr_A(NUM_THREADS, 0.0);
                std::vector<u64> thr_hits(NUM_THREADS, 0), thr_coll(NUM_THREADS, 0);
                std::vector<u64> thr_qrc(NUM_THREADS, 0), thr_qro(NUM_THREADS, 0);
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
                                    if (b > lim || rem % b != 0) continue;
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
                                            thr_qrc[tid]++;
                                            if (legendre(res, q) == -1) thr_qro[tid]++;
                                        }
                                    }
                                }
                            }
                        }
                        thr_A[tid] += (double)omega_q / (double)q;
                        thr_hits[tid] += omega_q;
                    }
                };
                std::vector<std::thread> ths;
                for (int t = 0; t < NUM_THREADS; ++t) ths.emplace_back(worker, t);
                for (auto& th : ths) th.join();
                double A = 0;
                u64 hits = 0, coll = 0, qrc = 0, qro = 0;
                for (int t = 0; t < NUM_THREADS; ++t) {
                    A += thr_A[t];
                    hits += thr_hits[t];
                    coll += thr_coll[t];
                    qrc += thr_qrc[t];
                    qro += thr_qro[t];
                }
                return std::tuple<double, u64, u64, u64, u64>{A, hits, coll, qrc, qro};
            };
            auto [A_sf, h_sf, c_sf, qrc_sf, qro_sf] = run_mode(ks_sf);
            auto [A_all, h_all, c_all, qrc_all, qro_all] = run_mode(ks_all);
            std::cout << std::setw(5) << Z
                      << std::setw(13) << std::fixed << std::setprecision(5) << A_sf
                      << std::setw(13) << A_all
                      << std::setw(11) << std::setprecision(4) << (A_all / A_sf) << "x"
                      << std::setw(12) << (th_all / th_sf) << "x"
                      << std::setw(12) << h_all
                      << std::setw(12) << c_all;
            if (m_num == 4 && qrc_all > 0)
                std::cout << std::setw(11) << std::setprecision(2) << (100.0 * qro_all / qrc_all) << "%";
            else
                std::cout << std::setw(12) << "N/A";
            std::cout << "\n";
        }
        std::cout << "\n";
    }
    return 0;
}
