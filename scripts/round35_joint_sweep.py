#!/usr/bin/env python3
"""
Round 35 Phase 1: Joint parameter sweep across (g, Aexp, tStar, rStar, Kstar, ROmega_mult, b_*, tail_margin).
"""
import json, math, pathlib
from fractions import Fraction

qMass = Fraction(38177, 125000)
bAn = Fraction(12500000000, 8664339757)
qPack = Fraction(1527079, 5000000)
Gammapk = Fraction(2113, 500)
zStar = Fraction(133, 3125)

def eval_cfg(
    rStar=3,
    Aexp=Fraction(17, 10),
    tStar=168,
    Hstar=500,
    alpha_sc=Fraction(3, 25),
    Kstar=(718, 268, 1024),
    ROmega_mult=45,
    Hpack=36,
    stageRate=Fraction(333407, 10**6),
    devEta=Fraction(1653, 125),
    devSigma=Fraction(383, 2500),
    devB=Fraction(43, 42),
    devY=Fraction(144, 143),
    Xo=182,
    Xl0=1174,
    Xd0=102,
    tail_margin=6/7,
    g=1.01,
    b0=16544,
):
    pInit = tStar + 1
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

    sStar = [Kstar[i] * (p[i] + 1) for i in range(rStar)]
    W_p = [Xo + Xl0 + devEta * p[i] for i in range(rStar)]
    Xd_p = [Xd0 + devSigma * p[i] / 4 for i in range(rStar)]
    aStar = [bAn * sStar[i] - W_p[i] - 1 for i in range(rStar)]
    if any(a <= 0 for a in aStar):
        return None
    cStar = [Fraction(127, 40) * (2 * Xd_p[i] + 1) + W_p[i] for i in range(rStar)]
    B_i = [2 * Xd_p[i] + Fraction(8, 25) * W_p[i] + 1 for i in range(rStar)]
    rho_i = [Fraction(127, 40) * (B_i[i] + Hpack) / aStar[i] for i in range(rStar)]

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

    xW = float(zStar) * tStar - float(Aexp) * math.log(400 / 83)
    if xW <= 0:
        return None
    PW = math.exp(xW)
    ccont = (400 / 83) ** float(Aexp)

    Uo = 9.0 * ((25 / 27) ** Xo)
    Uv = (float(devY) ** (-Xl0))
    Ud = 2.0 * (float(devB) ** (-4 * Xd0))
    epsInit = (11 / 16) ** Hpack + 2161 / (2 ** 127) + 148 / Omega_far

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
    if bud >= 1.0 - 5e-4:
        return None

    amix = float(Aexp) - 0.25
    gamma = amix - 0.5
    if gamma <= 0:
        return None
    log2_BF = float(Aexp) * math.log2(7.5 * DF)
    H_hist = 344
    u_b = 8.57945620
    v_b = 6.24902664
    theta = (g ** 0.5) * (2 ** (-1 / 56))
    if theta >= 1:
        return None

    # Binary search / scan for N_star where tail < tail_margin
    def tail_at(N):
        L = u_b * (12 * math.log(2) + N * math.log(g)) + v_b
        emx = 36 * H_hist * (2 ** (log2_BF - 12 * amix)) * (N ** 2.5) * (g ** (-gamma * N)) * L
        r_mx = ((1 + 1 / N) ** 3.5) * (g ** (-gamma))
        c_term = (2 ** 8) * (N ** 2.5) * (g ** (-N))
        cap_term = (2 ** (-20)) * (N ** 2.5) * (theta ** N)
        r_c = ((1 + 1 / N) ** 2.5) / g
        r_cap = ((1 + 1 / N) ** 2.5) * theta
        if r_mx >= 1 or r_c >= 1 or r_cap >= 1:
            return 1e99
        return emx / (1 - r_mx) + c_term / (1 - r_c) + cap_term / (1 - r_cap)

    lo, hi = 200, 30000
    while lo < hi:
        mid = (lo + hi) // 2
        if tail_at(mid) < tail_margin:
            hi = mid
        else:
            lo = mid + 1
    if tail_at(lo) >= tail_margin:
        return None
    N_star = lo
    c_q = (1 / (g - 1) + 0.5) * b0
    log2_q = math.log2(c_q) + N_star * math.log2(g)
    E_tow = math.ceil(math.log2(math.log2(3)) + log2_q)
    return {
        "E_tow": E_tow,
        "log2_q": round(log2_q, 4),
        "N_star": N_star,
        "Aexp": float(Aexp),
        "g": g,
        "tStar": tStar,
        "rStar": rStar,
        "Kstar": list(Kstar),
        "ROmega_mult": ROmega_mult,
        "b_*": float(stageRate),
        "tail_margin": round(tail_margin, 6),
        "DF_bits": round(math.log2(DF), 4),
        "bud_slack": round(1.0 - bud, 6),
        "piAd": round(float(piAd), 6),
        "Esq": round(float(Esq), 6),
        "qMass_eta": round(float(qMass * eta[rStar]), 6),
        "ccont": round(ccont, 4),
    }

scenarios = [
    ("0_baseline", 6/7, Fraction(333407, 10**6), [3], [Fraction(17,10)], [168], [1.01]),
    ("1_optA_g_tS_tm_only_b0333", 1.037715, Fraction(333407, 10**6), [3], [Fraction(17,10)], [168, 220, 300, 400], [1.008, 1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("2_optA_w0_65536_A170", 1.037715, Fraction(312156, 10**6), [3], [Fraction(17,10)], [168, 220, 300, 400], [1.008, 1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("3_optB_w0_65536_A_le_25", 1.037715, Fraction(312156, 10**6), [3, 4], [Fraction(n, 10) for n in range(17, 26)], [168, 250, 350, 500], [1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("4_optB_b25_A_le_25", 1.037715, Fraction(25, 100), [3, 4], [Fraction(n, 10) for n in range(17, 26)], [168, 250, 350, 500], [1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("5_optB_b20_A_le_25", 1.037715, Fraction(20, 100), [3, 4], [Fraction(n, 10) for n in range(17, 26)], [168, 250, 350, 500], [1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("6_optB_b25_A_le_35", 1.037715, Fraction(25, 100), [3, 4], [Fraction(n, 10) for n in range(17, 36, 2)], [168, 250, 400, 600], [1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
    ("7_optB_w0_65536_A_le_35", 1.037715, Fraction(312156, 10**6), [3, 4], [Fraction(n, 10) for n in range(17, 36, 2)], [168, 250, 400, 600], [1.01, 1.012, 1.014, 1.016, 1.018, 1.020]),
]

out = {}
for name, tm, sr, r_list, A_list, tS_list, g_list in scenarios:
    best = None
    for rS in r_list:
        K_cands = [(718, 268, 1024)] if name == "0_baseline" else (
            [(500, 268, 512), (718, 268, 800), (900, 400, 800)] if rS == 3 else [(500, 268, 268, 512), (718, 268, 268, 800)]
        )
        for A in A_list:
            for tS in tS_list:
                for Ks in K_cands:
                    ROm_cands = [45] if name == "0_baseline" else [10, 20, 35, 60, 120, 250]
                    for ROm in ROm_cands:
                        for g in g_list:
                            m = eval_cfg(rStar=rS, Aexp=A, tStar=tS, Kstar=Ks, ROmega_mult=ROm, stageRate=sr, tail_margin=tm, g=g)
                            if m:
                                if best is None or (m["E_tow"], m["log2_q"]) < (best["E_tow"], best["log2_q"]):
                                    best = m
    out[name] = best
    if best:
        print(f"{name:26s} | E_tow={best['E_tow']:3d} | log2_q={best['log2_q']:6.2f} | N_*={best['N_star']:4d} | g={best['g']:.3f} | A={best['Aexp']:.1f} | tS={best['tStar']:3d} | r={best['rStar']} | ROm={best['ROmega_mult']:3d} | DF={best['DF_bits']:.2f}b | slack={best['bud_slack']:.4f}")

pathlib.Path(__file__).resolve().with_name("round35_joint_sweep_results.json").write_text(json.dumps(out, indent=2))
