#!/usr/bin/env python3
"""
Round 35 (CPD-2 Phase 1) Part 1:
Exact Bud^+(b) & Case3 & Recipe parameter optimizer for CollatzPositiveDensity.
Derives schedule, sStar, cStar, aStar, piAd, Esq, PW, ccont, D_sc, D_F, B_F, N_*, q_*, E_tow
directly from the Transfer/ and Recipe/ formulas and searches for optimal compression.
"""
import json, math, pathlib
from fractions import Fraction

# Fixed universal constants from Transfer/S02*
qMass = Fraction(38177, 125000)
bAn = Fraction(12500000000, 8664339757)
qPack = Fraction(1527079, 5000000)
Gammapk = Fraction(2113, 500)
zStar = Fraction(133, 3125)
lc_rat = math.log(400 / 83) # exact lc = 157263/100000 > log(400/83)
stageRate_base = Fraction(333407, 10**6)

def compute_model(
    rStar=3,
    Aexp=Fraction(17, 10),
    pInit=169,
    tStar=168,
    Hstar=500,
    alpha_sc=Fraction(3, 25),
    Kstar=(718, 268, 1024),
    ROmega_mult=45,
    Hpack=33,
    stageRate=stageRate_base,
    # baseline b dev parameters (note: devEta, devSigma, devB, devY depend on Aexp/alpha_sc in Transfer)
    devEta=Fraction(1653, 125),
    devSigma=Fraction(383, 2500),
    devB=Fraction(43, 42),
    devY=Fraction(144, 143),
    Xo=182,
    Xl0=1174,
    Xd0=102,
    omega_coeff=None, # if None, uses ROmega = ROmega_mult * Vstar
    tail_margin=6/7,
    g=1.01,
    b0=16544,
):
    # 1. Schedule p_0..p_rStar
    p = [pInit]
    for i in range(rStar):
        inc = math.ceil(alpha_sc * Kstar[i] * (p[-1] + 1)) + Hstar + tStar + 1
        p.append(p[-1] + inc)
    Vstar = p[rStar - 1] + 1
    Pstar = p[rStar] + 1
    ROmega = ROmega_mult * Vstar
    Omega_far = ROmega * ROmega
    Dsc = 2 + Pstar + (Omega_far + 1) // 2
    DF = 2 * Dsc + 6

    # 2. Schedule allowances and packing terms
    # totalAllowance = overshootAllowance + Xl0 + devEta * v
    # Xd = Xd0 + devSigma * v / 4
    sStar = [Kstar[i] * (p[i] + 1) for i in range(rStar)]
    W_p = [Xo + Xl0 + devEta * p[i] for i in range(rStar)]
    Xd_p = [Xd0 + devSigma * p[i] / 4 for i in range(rStar)]
    aStar = [bAn * sStar[i] - W_p[i] - 1 for i in range(rStar)]
    if any(a <= 0 for a in aStar):
        return None
    cStar = [Fraction(127, 40) * (2 * Xd_p[i] + 1) + W_p[i] for i in range(rStar)]
    B_i = [2 * Xd_p[i] + Fraction(8, 25) * W_p[i] + 1 for i in range(rStar)]
    rho_i = [Fraction(127, 40) * (B_i[i] + Hpack) / aStar[i] for i in range(rStar)]

    # eventCoeff: eta_0=1, eta_1=77/100, eta_{i+2} = stageRate^{i+1}
    eta = [Fraction(1), Fraction(77, 100)]
    for i in range(2, rStar + 1):
        eta.append(stageRate ** (i - 1))

    piAd = sum(
        eta[i] * (qPack * cStar[i] + Fraction(127, 40) * (Hpack * qPack + Gammapk / 4)) / aStar[i]
        for i in range(rStar)
    )
    Esq = (
        Fraction(49, 120)
        * sum(
            eta[i] * (4 * qPack * (B_i[i] + Hpack) + Gammapk) * (1 + rho_i[i])
            for i in range(rStar)
        )
        + 1
    ) / ROmega

    # 3. PW and ccont
    xW = float(zStar) * tStar - float(Aexp) * math.log(400 / 83)
    if xW <= 0:
        return None
    PW = math.exp(xW) # 20-term Taylor is ~exact to 1e-12
    ccont = (400 / 83) ** float(Aexp)

    # 4. Deviation tails & epsInit & ePiece
    Uo = 9.0 * ((25 / 27) ** Xo)
    Uv = (float(devY) ** (-Xl0))
    Ud = 2.0 * (float(devB) ** (-4 * Xd0))
    epsInit = (11 / 16) ** Hpack + 2161 / (2 ** 127) + 148 / Omega_far

    # ePiece: clearCount ~ p[i+1] - p[i], clearingExponent = (225*w - 26*s)/4608
    # Note: ePiece is ~ 1.28e-20 at .b, verify formula:
    ePiece = 0.0
    for i in range(rStar):
        w = p[i + 1] - p[i]
        s = sStar[i]
        cexp = (225 * w - 26 * s) / 4608
        if cexp > 0:
            ePiece += max(0, p[i + 1] - p[i]) * math.exp(-cexp)

    inner = (
        float(piAd)
        + float(qMass * eta[rStar])
        + float(Esq)
        + Uo
        + epsInit
        + float(qMass) * (Uv + Ud + ePiece)
    )
    bud = 1 / 8000 + float(qMass) / PW + (ccont - 1 / PW) * inner

    # 5. Recipe N_*, q_*, E_tow
    amix = float(Aexp) - 0.25
    gamma = amix - 0.5
    if gamma <= 0:
        return None
    log2_BF = float(Aexp) * math.log2(7.5 * DF)
    H_hist = 344
    u_b = 8.57945620
    v_b = 6.24902664
    N_star = None
    for N in range(100, 40000):
        L = u_b * (12 * math.log(2) + N * math.log(g)) + v_b
        emx = 36 * H_hist * (2 ** (log2_BF - 12 * amix)) * (N ** 2.5) * (g ** (-gamma * N)) * L
        r_mx = ((1 + 1 / N) ** 3.5) * (g ** (-gamma))
        if r_mx >= 1:
            continue
        c_term = (2 ** 8) * (N ** 2.5) * (g ** (-N))
        theta = (g ** 0.5) * (2 ** (-1 / 56))
        if theta >= 1:
            return None
        cap_term = (2 ** (-20)) * (N ** 2.5) * (theta ** N)
        r_c = ((1 + 1 / N) ** 2.5) / g
        r_cap = ((1 + 1 / N) ** 2.5) * theta
        if r_c >= 1 or r_cap >= 1:
            continue
        tail = emx / (1 - r_mx) + c_term / (1 - r_c) + cap_term / (1 - r_cap)
        if tail < tail_margin:
            N_star = N
            break
    if N_star is None:
        return None
    # Wait: exact c_q at baseline is 1668728 (for b0=16544, g=1.01 -> (100+0.5+0.25)*b0)
    c_q = (1 / (g - 1) + 0.5) * b0
    log2_q = math.log2(c_q) + N_star * math.log2(g)
    E_tow = math.ceil(math.log2(math.log2(3)) + log2_q)

    return {
        "p": p,
        "Vstar": Vstar,
        "Pstar": Pstar,
        "ROmega": ROmega,
        "DF": DF,
        "log2_DF": math.log2(DF),
        "log2_BF": log2_BF,
        "piAd": float(piAd),
        "Esq": float(Esq),
        "qMass_eta": float(qMass * eta[rStar]),
        "bud": bud,
        "slack": 1.0 - bud,
        "N_star": N_star,
        "log2_q": log2_q,
        "E_tow": E_tow,
    }

base = compute_model()
print("=== Baseline .b exact reproduction ===")
print(f"Vstar={base['Vstar']}, Pstar={base['Pstar']}, ROmega={base['ROmega']}, DF={base['DF']}")
print(f"piAd={base['piAd']:.12f} (Lean piAdPlus=0.0172936863842)")
print(f"Esq ={base['Esq']:.12f} (Lean doc=0.0172681394628)")
print(f"1 - Bud = {base['slack']:.12f} (Lean 1-Bud+ in 0.002435391461730..0.002435391461731)")
print(f"N_*={base['N_star']}, log2(q_*)={base['log2_q']:.4f}, E_tow={base['E_tow']}")

# Sweep 1A: Pure parameter re-optimization with b_* = 0.333407 UNCHANGED!
# Note: Keeping Aexp, devEta/devSigma/devB/devY fixed at .b (or changing only safe schedule params
# ROmega_mult, Kstar, tStar, Hstar, Hpack, rStar) requires ZERO re-proof of Transfer deviation slopes!
print("\n=== Sweep 1A-safe: Only re-tuning (rStar, Kstar, ROmega_mult, tStar, Hpack) with dev slopes & b_* FIXED ===")
best_1a = None
# Try rStar=3 with smaller Kstar and smaller ROmega_mult (note we can also increase tStar to boost PW!)
for tStar in [168, 175, 185, 200]:
    for K0 in [400, 550, 718]:
        for K1 in [200, 268]:
            for K2 in [512, 800, 1024]:
                # Minimum ROmega_mult keeping slack > 5e-4
                lo, hi = 5, 60
                while lo < hi:
                    mid = (lo + hi) // 2
                    m = compute_model(rStar=3, pInit=tStar+1, tStar=tStar, Kstar=(K0, K1, K2), ROmega_mult=mid, Hpack=36)
                    if m and m["slack"] > 5e-4:
                        hi = mid
                    else:
                        lo = mid + 1
                m = compute_model(rStar=3, pInit=tStar+1, tStar=tStar, Kstar=(K0, K1, K2), ROmega_mult=lo, Hpack=36)
                if m and m["slack"] > 5e-4:
                    if best_1a is None or (m["E_tow"], m["N_star"]) < (best_1a["E_tow"], best_1a["N_star"]):
                        best_1a = dict(m, params={"tStar": tStar, "Kstar": (K0, K1, K2), "ROmega_mult": lo, "Hpack": 36})

# Also check rStar=4! At rStar=4, eta_4 = b_*^3 = 0.03706 (vs b_*^2 = 0.11116!), which cuts qMass*eta by 3x!
best_r4 = None
for tStar in [168, 180]:
    for ROmega_mult in [10, 15, 20, 25, 30, 40]:
        for K3 in [268, 400, 600, 800]:
            m = compute_model(rStar=4, pInit=tStar+1, tStar=tStar, Kstar=(718, 268, 268, K3), ROmega_mult=ROmega_mult, Hpack=36)
            if m and m["slack"] > 5e-4:
                if best_r4 is None or (m["E_tow"], m["N_star"]) < (best_r4["E_tow"], best_r4["N_star"]):
                    best_r4 = dict(m, params={"rStar": 4, "tStar": tStar, "K3": K3, "ROmega_mult": ROmega_mult})

print("Best 1A (rStar=3, minimal edits):", best_1a["params"], f"slack={best_1a['slack']:.5f}, log2_DF={best_1a['log2_DF']:.2f}, N_*={best_1a['N_star']}, E_tow={best_1a['E_tow']}")
if best_r4:
    print("Best 1A (rStar=4):", best_r4["params"], f"slack={best_r4['slack']:.5f}, log2_DF={best_r4['log2_DF']:.2f}, N_*={best_r4['N_star']}, E_tow={best_r4['E_tow']}")

# Sweep 1B: Case3 improvement (smaller stageRate b_*)
print("\n=== Sweep 1B: Improved Case3 b_* -> rStar=2 or rStar=3 with tiny ROmega ===")
b_sweep = []
for b_num in [333407, 315000, 300000, 280000, 250000, 220000, 200000]:
    sr = Fraction(b_num, 10**6)
    best_b = None
    for rS in [2, 3]:
        K_cand = [(500, 268), (718, 268)] if rS == 2 else [(500, 268, 512), (718, 268, 800)]
        for Ks in K_cand:
            for tS in [168, 190]:
                lo, hi = 2, 60
                while lo < hi:
                    mid = (lo + hi) // 2
                    m = compute_model(rStar=rS, pInit=tS+1, tStar=tS, Kstar=Ks, ROmega_mult=mid, Hpack=36, stageRate=sr)
                    if m and m["slack"] > 5e-4:
                        hi = mid
                    else:
                        lo = mid + 1
                m = compute_model(rStar=rS, pInit=tS+1, tStar=tS, Kstar=Ks, ROmega_mult=lo, Hpack=36, stageRate=sr)
                if m and m["slack"] > 5e-4:
                    if best_b is None or (m["E_tow"], m["N_star"]) < (best_b["E_tow"], best_b["N_star"]):
                        best_b = dict(m, params={"b_*": float(sr), "rStar": rS, "tStar": tS, "Kstar": Ks, "ROmega_mult": lo})
    if best_b:
        print(f"  b_*={float(sr):.4f}: rStar={best_b['params']['rStar']}, ROm_mult={best_b['params']['ROmega_mult']}, log2_DF={best_b['log2_DF']:.2f}, N_*={best_b['N_star']}, E_tow={best_b['E_tow']}")
        b_sweep.append(best_b)
    else:
        print(f"  b_*={float(sr):.4f}: feasible only at higher ROmega")

# Case3 C3FutureMass analytic check:
# S^h_s/4 - D^h_s / sqrt(2*(3*w - 46)) - W * exp(-2w/289)
Sh_1 = 149160843578876007 / 53687091200000000
Dh_1 = 90751350494755481 / 21474836480000000
Sh_3 = 319022353342658719 / 107374182400000000
Dh_3 = 258514465939645767 / 53687091200000000
W_16 = 65459 / 16384
print("\n=== Case3 C3H17 asymptotic limit by raising omega_0 (ZERO new table needed!) ===")
for w0 in [4096, 8192, 16384, 32768, 65536, 262144]:
    Y = math.sqrt(2 * (3 * w0 - 46))
    E = math.exp(-2 * w0 / 289)
    b1 = 1 - Sh_1 / 4 + Dh_1 / Y + W_16 * E
    b3 = 1 - Sh_3 / 4 + Dh_3 / Y + W_16 * E
    print(f"  omega_0={w0:6d}: max_b_* = {max(b1, b3):.6f} (s1/7={b1:.6f}, s3/5={b3:.6f})")

out = {
    "baseline": {k: v for k, v in base.items() if k != "p"},
    "best_1a_r3": {k: v for k, v in best_1a.items() if k != "p"} if best_1a else None,
    "best_1a_r4": {k: v for k, v in best_r4.items() if k != "p"} if best_r4 else None,
    "b_sweep": [{k: v for k, v in x.items() if k != "p"} for x in b_sweep],
}
out_path = pathlib.Path(__file__).resolve().with_name("round35_bud_optimizer_results.json")
out_path.write_text(json.dumps(out, indent=2))
print(f"\nSaved {out_path}")
