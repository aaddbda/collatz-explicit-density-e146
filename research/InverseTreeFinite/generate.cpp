// Construct candidate lower and upper vectors. verify.py checks them independently.
// The rank of a unit residue u in the increasing unit list is u - u / 3 - 1.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr int modulus = 1594323;  // 3^13
constexpr int count = 2 * modulus / 3;

int rank_of(int u) {
    assert(u > 0 && u < modulus && u % 3);
    return u - u / 3 - 1;
}

int main() {
    std::vector<int> even(count), odd(count, -1);
    for (int i = 0; i < count; ++i) {
        int t = i + i / 2 + 1;
        even[i] = rank_of(2 * t % modulus);
        if (t % 3 == 2) {
            int q = ((2 * t - 1) / 3) % (modulus / 3);
            if (q % 3) odd[i] = rank_of(q);
        }
    }
    for (bool lower : {true, false}) {
        std::vector<Word> v(count, Word(1) << 50), next(count);
        for (int step = 0; step < 130; ++step) {
            Word scale = *std::max_element(v.begin(), v.end());
            assert(scale > 0 && scale < (Word(1) << 55));
            for (int i = 0; i < count; ++i) {
                int j = odd[i];
                Word value = v[even[i]];
                if (j >= 0) {
                    auto choices = {v[j], v[j + count/3], v[j + 2*count/3]};
                    value += lower ? std::min(choices) : std::max(choices);
                }
                next[i] = (Wide(value) << 50) / scale;
            }
            v.swap(next);
        }
        const char* path = lower ? "v100.bin" : "v-100.bin";
        FILE* fp = std::fopen(path, "wb");
        if (!fp) return 1;
        if (std::fwrite(v.data(), sizeof(Word), v.size(), fp) != v.size()) return 1;
        if (std::fclose(fp) != 0) return 1;
    }
}
