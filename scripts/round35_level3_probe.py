#!/usr/bin/env python3
"""
Round 35 (CPD-2 Phase 1) Part 3:
Level 3 (tow_3 -> tow_2) mathematical stress test.
1. Measures excess(q, m) = |G_{q+m}^x| * ||Z_m||_2^2 - 1 and ratio excess(q, m+1)/excess(q, m)
   for K=6 (a in 3..8) and K=18 (a in 3..20) across q = 2, 3, 4.
2. Tests whether the 1-step transition operator on G_q has a worst-case quadratic form ratio
   close to 1 or bounded uniformly < 1 (testing interval indicator along 4z+1 orbit).
"""
import json, pathlib

def test_l2_decay(q, m_max, a_list):
    K = len(a_list)
    dist = {1: 1.0}
    rows = []
    prev_excess = None
    for m in range(1, m_max + 1):
        mod = 3 ** (q + m)
        inv2 = pow(2, -1, mod)
        invs = [pow(inv2, a, mod) for a in a_list]
        nxt = {}
        for z, p in dist.items():
            base = (3 * z + 1) % mod
            w = p / K
            for inv2a in invs:
                y = (base * inv2a) % mod
                nxt[y] = nxt.get(y, 0.0) + w
        dist = nxt
        l2_sq = sum(p * p for p in dist.values())
        n_units = 2 * (3 ** (q + m - 1))
        excess = n_units * l2_sq - 1.0
        ratio = excess / prev_excess if prev_excess and prev_excess > 1e-12 else None
        prev_excess = excess
        rows.append({"m": m, "excess": excess, "ratio": ratio})
    return rows

def test_one_step_worst_case(q, a_list):
    # Forward step from Z_{q-1} to G_q: p'(y) = (1/K) sum_{a} sum_{z: (3z+1)2^-a = y} p(z)
    # Note two pairs (z, a) and (z', a') collide iff (3z+1)2^-a = (3z'+1)2^-a' mod 3^q.
    # Rearranging: 3(z - z' 2^{a-a'}) = 2^{a-a'} - 1 (mod 3^q), so z mod 3^{q-1} is determined by (z', a-a')!
    # Crucially: if a == a', then z == z' (mod 3^{q-1})! For a != a', if d = a - a', 2^d == 1 (mod 3) => d even,
    # and z = z' * 2^d + (2^d - 1)/3 (mod 3^{q-1})!
    # Wait: THIS IS AN AFFINE MAP z' -> 4^v z' + (4^v - 1)/3 ON G_{q-1}!!
    # Let's compute the exact spectral norm on zero-sum vectors on G_{q-1}!
    import numpy as np
    n_prev = 2 * (3 ** (q - 2)) if q >= 2 else 1
    mod_prev = 3 ** (q - 1)
    mod_cur = 3 ** q
    inv2 = pow(2, -1, mod_cur)
    # Build K x n_prev incidence or compute Gram matrix M = P^T P (n_prev x n_prev)
    # Only index unit residues of G_{q-1} (or all residues? 3z+1 maps any z in G_{q-1} to unit of G_q!)
    idx = [z for z in range(mod_prev)]
    M = np.zeros((mod_prev, mod_prev), dtype=np.float64)
    K = len(a_list)
    # P maps G_{q-1} -> G_q; column z has entries 1/K at (3z+1)*2^{-a} mod 3^q
    col_map = {}
    for z in range(mod_prev):
        base = (3 * z + 1) % mod_cur
        for a in a_list:
            y = (base * pow(inv2, a, mod_cur)) % mod_cur
            col_map.setdefault(y, []).append(z)
    for y, zs in col_map.items():
        w = 1.0 / (K * K)
        for z1 in zs:
            for z2 in zs:
                M[z1, z2] += w
    # Rescale by |G_q^x| = 2 * 3^{q-1} so uniform vector (1/mod_prev) has <v, M_scaled v> = 1
    # Actually let P_mat be (|G_q^x| x mod_prev): M_scaled = 3 * |G_{q-1}|? Wait: |G_q^x| = 2 * 3^{q-1}, and uniform on G_{q-1} has ||u||_2^2 = 1/3^{q-1}
    # Let's check eigenvalues of (2 * 3^{q-1}) * M on vectors perpendicular to 1!
    M_scaled = (2 * (3 ** (q - 1))) * M
    # Subtract rank-1 uniform projection? Wait: on uniform p(z) = 1/3^{q-1}, ||P p||_2^2 = 1/(2*3^{q-1}), so (2*3^{q-1}) p^T M p = 1, while (3^{q-1}) ||p||_2^2 = 1!
    #Wait: excess_after = (2*3^{q-1}) p^T M p - 1, excess_before = 3^{q-1} ||p||_2^2 - 1!
    # For p = 1/3^{q-1} + delta (sum delta = 0), ratio = (2*3^{q-1} delta^T M delta) / (3^{q-1} ||delta||_2^2) = 2 * delta^T M delta / ||delta||_2^2!
    evals = np.linalg.eigvalsh(2.0 * M)
    evals_sorted = sorted(evals, reverse=True)
    return {"q": q, "K": K, "top_5_evals": [float(x) for x in evals_sorted[:5]], "second_eval": float(evals_sorted[1])}

res = {"l2_decay": {}, "one_step_spectrum": []}
for name, alist in [("K=6 (3..8)", list(range(3, 9))), ("K=18 (3..20)", list(range(3, 21)))]:
    res["l2_decay"][name] = {}
    for q in [2, 3, 4]:
        m_max = 6 if (q == 4 and len(alist) == 18) else 2 * q
        res["l2_decay"][name][str(q)] = test_l2_decay(q, m_max, alist)

for q in [2, 3, 4, 5, 6]:
    res["one_step_spectrum"].append(test_one_step_worst_case(q, list(range(3, 9))))
    res["one_step_spectrum"].append(test_one_step_worst_case(q, list(range(3, 21))))

pathlib.Path(__file__).resolve().with_name("round35_level3_probe_results.json").write_text(json.dumps(res, indent=2))
print("=== Level 3 L^2 Decay ===")
for name, d in res["l2_decay"].items():
    print(f"\n[{name}]")
    for q, rows in d.items():
        print(f"  q={q}: " + ", ".join(f"m={r['m']}:{r['excess']:.3e}(r={r['ratio']:.3f})" if r['ratio'] else f"m={r['m']}:{r['excess']:.3e}" for r in rows))

print("\n=== One-step contraction spectrum (2*M on delta perp 1; <1 means unconditional 1-step L^2 contraction!) ===")
for r in res["one_step_spectrum"]:
    print(f"  q={r['q']}, K={r['K']:2d}: top1={r['top_5_evals'][0]:.5f}, top2={r['second_eval']:.5f}, top3..5={[round(x,5) for x in r['top_5_evals'][2:]]}")