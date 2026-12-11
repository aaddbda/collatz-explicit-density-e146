// Round 35 (CPD-2 Phase 1) Part 2:
// Exact 24-thread C++17 hot-cylinder miner matching CollatzPosDens.Seed.S05JointCert.
// Reads exact offlaw table g and grid transitions from scripts/round35_s05_tables.bin,
// verifies Y_8(6275, 384) == 617014680840434, and sweeps q = 1..11 for maximum 3^q * 2^-62 * Y_q(r, 384)
// (plus higher offset thresholds k_grid > 384!).
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <thread>
#include <vector>

struct Tables {
    uint32_t K = 0;
    std::vector<uint64_t> g;
    std::vector<int32_t> trans_idx;   // K * 61
    std::vector<uint64_t> trans_tail; // K * 61
};

bool load_tables(const char* path, Tables& T) {
    std::ifstream in(path, std::ios::binary);
    if (!in) return false;
    in.read(reinterpret_cast<char*>(&T.K), sizeof(uint32_t));
    T.g.resize(T.K);
    in.read(reinterpret_cast<char*>(T.g.data()), T.K * sizeof(uint64_t));
    T.trans_idx.resize((size_t)T.K * 61);
    in.read(reinterpret_cast<char*>(T.trans_idx.data()), T.trans_idx.size() * sizeof(int32_t));
    T.trans_tail.resize((size_t)T.K * 61);
    in.read(reinterpret_cast<char*>(T.trans_tail.data()), T.trans_tail.size() * sizeof(uint64_t));
    return (bool)in;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    Tables T;
    if (!load_tables("scripts/round35_s05_tables.bin", T)) {
        std::cerr << "Failed to load scripts/round35_s05_tables.bin\n";
        return 1;
    }
    const uint32_t K = T.K; // 6199
    std::cout << "Loaded tables K=" << K << ", g[384]=" << T.g[384] << ", g[6198]=" << T.g[6198] << "\n";

    // Precompute pow2_mod3[a] = 2^a mod 3
    int pow2_mod3[61];
    pow2_mod3[0] = 1;
    for (int a = 1; a <= 60; ++a) pow2_mod3[a] = (pow2_mod3[a - 1] * 2) % 3;

    // Precompute (2^a mod 3^q) for q = 1..11? Actually we only need 2^a mod 3^q to compute childResidue fast!
    // Note: childResidue a r = ((2^a * r - 1) / 3) mod 3^{q-1} = (((2^a mod 3^q) * r - 1) mod 3^q) / 3!
    //Wait: if 3 | 2^a * r - 1, then ((2^a % 3^q) * r - 1) % 3^q is congruent to 2^a * r - 1 (mod 3^q)!
    // Let x = ((2^a mod 3^q) * r) mod 3^q; if x == 0 -> impossible since x % 3 == 1, so x >= 1, and (x - 1) / 3 < 3^{q-1}!
    // Wait: let's double-check that! (2^a * r - 1) / 3 mod 3^{q-1} ONLY depends on (2^a * r) mod 3^q!
    // Yes! Because ((2^a * r) + M * 3^q - 1) / 3 = (2^a * r - 1)/3 + M * 3^{q-1} ≡ (2^a * r - 1)/3 (mod 3^{q-1})!

    // DP level by level:
    // For q = 1..9 store full Y_q[r * K + k] (at q=9, 19683 * 6199 * 8B = 976 MB)
    std::vector<uint64_t> Y_prev;
    std::vector<uint64_t> Y_cur;
    const unsigned n_threads = 24;
    const double scale62 = std::ldexp(1.0, -62);

    std::ofstream jout("scripts/round35_hot_cylinder_results.json");
    jout << "{\n  \"levels\": [\n";

    uint64_t pow3 = 1;
    for (int q = 1; q <= 9; ++q) {
        uint64_t mod_prev = pow3;
        pow3 *= 3;
        uint64_t mod_cur = pow3;
        Y_cur.assign((size_t)mod_cur * K, 0);

        uint64_t pow2_mod[61];
        pow2_mod[0] = 1 % mod_cur;
        for (int a = 1; a <= 60; ++a) pow2_mod[a] = (pow2_mod[a - 1] * 2) % mod_cur;

        std::vector<std::thread> ths;
        for (unsigned tid = 0; tid < n_threads; ++tid) {
            ths.emplace_back([&, tid]() {
                uint64_t r_lo = (mod_cur * tid) / n_threads;
                uint64_t r_hi = (mod_cur * (tid + 1)) / n_threads;
                for (uint64_t r = r_lo; r < r_hi; ++r) {
                    int r_mod3 = (int)(r % 3);
                    if (r_mod3 == 0) continue; // units only, though could also check all r; note 2^a * 0 % 3 = 0 != 1 anyway!
                    uint64_t child[61];
                    bool valid_a[61];
                    for (int a = 1; a <= 60; ++a) {
                        if ((pow2_mod3[a] * r_mod3) % 3 != 1) {
                            valid_a[a] = false;
                        } else {
                            valid_a[a] = true;
                            if (q >= 2) {
                                uint64_t x = (pow2_mod[a] * r) % mod_cur;
                                child[a] = (x - 1) / 3; // < mod_prev
                            }
                        }
                    }
                    uint64_t* dst = &Y_cur[(size_t)r * K];
                    for (uint32_t k = 0; k < K; ++k) {
                        uint64_t sum = 0;
                        const int32_t* tidx = &T.trans_idx[(size_t)k * 61];
                        const uint64_t* ttail = &T.trans_tail[(size_t)k * 61];
                        if (q == 1) {
                            for (int a = 1; a <= 60; ++a) {
                                if (!valid_a[a]) continue;
                                int32_t j = tidx[a];
                                if (j == -1) continue;
                                else if (j == -2) sum += ttail[a];
                                else sum += T.g[j] >> a;
                            }
                        } else {
                            for (int a = 1; a <= 60; ++a) {
                                if (!valid_a[a]) continue;
                                int32_t j = tidx[a];
                                if (j < 0) continue; // jointContrib: 0 if y<0 or y>xi_6198 for q>=2!
                                sum += Y_prev[(size_t)child[a] * K + (uint32_t)j] >> a;
                            }
                        }
                        dst[k] = sum;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();

        // Find top 5 residues at k=384 (xi=3/4) and also k=512 (xi=1.0), k=1024 (xi=2.0)
        struct Cand { uint64_t r; uint64_t val; double scaled; };
        std::vector<Cand> top384;
        top384.reserve(mod_cur);
        uint64_t max_512 = 0, r_512 = 0;
        uint64_t max_1024 = 0, r_1024 = 0;
        for (uint64_t r = 0; r < mod_cur; ++r) {
            if (r % 3 == 0) continue;
            uint64_t v384 = Y_cur[(size_t)r * K + 384];
            top384.push_back({r, v384, (double)mod_cur * (double)v384 * scale62});
            if (Y_cur[(size_t)r * K + 512] > max_512) { max_512 = Y_cur[(size_t)r * K + 512]; r_512 = r; }
            if (Y_cur[(size_t)r * K + 1024] > max_1024) { max_1024 = Y_cur[(size_t)r * K + 1024]; r_1024 = r; }
        }
        std::sort(top384.begin(), top384.end(), [](const Cand& a, const Cand& b) { return a.val > b.val; });

        std::cout << "q=" << q << " (3^q=" << mod_cur << "): top at k=384 (off<=0.75): r=" << top384[0].r
                  << " Y=" << top384[0].val << " (3^q*mu=" << std::fixed << std::setprecision(6) << top384[0].scaled << ")";
        if (q == 8) {
            uint64_t v6275 = Y_cur[(size_t)6275 * K + 384];
            std::cout << "  [CHECK Y_8(6275,384)=" << v6275 << "]";
        }
        std::cout << " | k=512: " << (double)mod_cur * (double)max_512 * scale62
                  << " | k=1024: " << (double)mod_cur * (double)max_1024 * scale62 << "\n";

        jout << "    {\"q\": " << q << ", \"top_384\": [";
        for (int i = 0; i < std::min<int>(5, top384.size()); ++i) {
            if (i) jout << ", ";
            jout << "{\"r\": " << top384[i].r << ", \"Y\": " << top384[i].val
                 << ", \"mean\": " << std::setprecision(10) << top384[i].scaled << "}";
        }
        jout << "], \"top_512_mean\": " << ((double)mod_cur * (double)max_512 * scale62)
             << ", \"top_1024_mean\": " << ((double)mod_cur * (double)max_1024 * scale62) << "},\n";

        Y_prev.swap(Y_cur);
    }

    // Now Y_prev holds q = 9! Compute q = 10 at the <=60 grid indices needed for q = 11, AND evaluate q = 10 & q = 11 at k = 384, 512, 1024!
    // Collect distinct j indices reachable in 1 step from k in {384, 512, 1024}
    std::vector<int32_t> active_k;
    for (uint32_t k0 : {384u, 512u, 1024u}) {
        active_k.push_back(k0);
        for (int a = 1; a <= 60; ++a) {
            int32_t j = T.trans_idx[(size_t)k0 * 61 + a];
            if (j >= 0) active_k.push_back(j);
        }
    }
    std::sort(active_k.begin(), active_k.end());
    active_k.erase(std::unique(active_k.begin(), active_k.end()), active_k.end());
    std::vector<int> k_to_slot(K, -1);
    for (size_t s = 0; s < active_k.size(); ++s) k_to_slot[active_k[s]] = (int)s;
    const size_t S = active_k.size();
    std::cout << "Distinct grid indices needed at q=10 for q=11 lookahead: " << S << "\n";

    uint64_t mod10 = pow3 * 3; // 3^10 = 59049
    std::vector<uint64_t> Y10(mod10 * S, 0);
    uint64_t pow2_mod10[61];
    pow2_mod10[0] = 1;
    for (int a = 1; a <= 60; ++a) pow2_mod10[a] = (pow2_mod10[a - 1] * 2) % mod10;

    {
        std::vector<std::thread> ths;
        for (unsigned tid = 0; tid < n_threads; ++tid) {
            ths.emplace_back([&, tid]() {
                uint64_t r_lo = (mod10 * tid) / n_threads;
                uint64_t r_hi = (mod10 * (tid + 1)) / n_threads;
                for (uint64_t r = r_lo; r < r_hi; ++r) {
                    int r_mod3 = (int)(r % 3);
                    if (r_mod3 == 0) continue;
                    uint64_t child[61];
                    bool valid_a[61];
                    for (int a = 1; a <= 60; ++a) {
                        if ((pow2_mod3[a] * r_mod3) % 3 != 1) valid_a[a] = false;
                        else {
                            valid_a[a] = true;
                            child[a] = (((pow2_mod10[a] * r) % mod10) - 1) / 3;
                        }
                    }
                    for (size_t s = 0; s < S; ++s) {
                        uint32_t k = (uint32_t)active_k[s];
                        const int32_t* tidx = &T.trans_idx[(size_t)k * 61];
                        uint64_t sum = 0;
                        for (int a = 1; a <= 60; ++a) {
                            if (!valid_a[a]) continue;
                            int32_t j = tidx[a];
                            if (j < 0) continue;
                            sum += Y_prev[(size_t)child[a] * K + (uint32_t)j] >> a;
                        }
                        Y10[(size_t)r * S + s] = sum;
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
    }

    auto report_sparse = [&](int q, uint64_t mod_cur, const std::vector<uint64_t>& vals384,
                             uint64_t max512, uint64_t max1024, bool last) {
        uint64_t best_r = 0, best_v = 0;
        for (uint64_t r = 0; r < mod_cur; ++r) {
            if (vals384[r] > best_v) { best_v = vals384[r]; best_r = r; }
        }
        double mean384 = (double)mod_cur * (double)best_v * scale62;
        double mean512 = (double)mod_cur * (double)max512 * scale62;
        double mean1024 = (double)mod_cur * (double)max1024 * scale62;
        std::cout << "q=" << q << " (3^q=" << mod_cur << "): top at k=384: r=" << best_r
                  << " Y=" << best_v << " (3^q*mu=" << std::setprecision(6) << mean384
                  << ") | k=512: " << mean512 << " | k=1024: " << mean1024 << "\n";
        jout << "    {\"q\": " << q << ", \"top_384\": [{\"r\": " << best_r << ", \"Y\": " << best_v
             << ", \"mean\": " << std::setprecision(10) << mean384 << "}], \"top_512_mean\": " << mean512
             << ", \"top_1024_mean\": " << mean1024 << "}" << (last ? "\n" : ",\n");
    };

    std::vector<uint64_t> v10_384(mod10, 0);
    uint64_t max10_512 = 0, max10_1024 = 0;
    int s384 = k_to_slot[384], s512 = k_to_slot[512], s1024 = k_to_slot[1024];
    for (uint64_t r = 0; r < mod10; ++r) {
        v10_384[r] = Y10[(size_t)r * S + s384];
        max10_512 = std::max(max10_512, Y10[(size_t)r * S + s512]);
        max10_1024 = std::max(max10_1024, Y10[(size_t)r * S + s1024]);
    }
    report_sparse(10, mod10, v10_384, max10_512, max10_1024, false);

    // q = 11 (mod11 = 177147) at k in {384, 512, 1024}!
    uint64_t mod11 = mod10 * 3;
    std::vector<uint64_t> v11_384(mod11, 0), v11_512(mod11, 0), v11_1024(mod11, 0);
    uint64_t pow2_mod11[61];
    pow2_mod11[0] = 1;
    for (int a = 1; a <= 60; ++a) pow2_mod11[a] = (pow2_mod11[a - 1] * 2) % mod11;
    {
        std::vector<std::thread> ths;
        for (unsigned tid = 0; tid < n_threads; ++tid) {
            ths.emplace_back([&, tid]() {
                uint64_t r_lo = (mod11 * tid) / n_threads;
                uint64_t r_hi = (mod11 * (tid + 1)) / n_threads;
                for (uint64_t r = r_lo; r < r_hi; ++r) {
                    int r_mod3 = (int)(r % 3);
                    if (r_mod3 == 0) continue;
                    uint64_t child[61];
                    bool valid_a[61];
                    for (int a = 1; a <= 60; ++a) {
                        if ((pow2_mod3[a] * r_mod3) % 3 != 1) valid_a[a] = false;
                        else {
                            valid_a[a] = true;
                            child[a] = (((pow2_mod11[a] * r) % mod11) - 1) / 3;
                        }
                    }
                    auto eval_k = [&](uint32_t k) -> uint64_t {
                        const int32_t* tidx = &T.trans_idx[(size_t)k * 61];
                        uint64_t sum = 0;
                        for (int a = 1; a <= 60; ++a) {
                            if (!valid_a[a]) continue;
                            int32_t j = tidx[a];
                            if (j < 0) continue;
                            sum += Y10[(size_t)child[a] * S + (uint32_t)k_to_slot[j]] >> a;
                        }
                        return sum;
                    };
                    v11_384[r] = eval_k(384);
                    v11_512[r] = eval_k(512);
                    v11_1024[r] = eval_k(1024);
                }
            });
        }
        for (auto& th : ths) th.join();
    }
    uint64_t max11_512 = *std::max_element(v11_512.begin(), v11_512.end());
    uint64_t max11_1024 = *std::max_element(v11_1024.begin(), v11_1024.end());
    report_sparse(11, mod11, v11_384, max11_512, max11_1024, true);

    jout << "  ]\n}\n";
    jout.close();
    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "Completed q=1..11 hot-cylinder sweep in " << elapsed << " s\n";
    return 0;
}
