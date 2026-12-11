#!/usr/bin/env python3
"""
Exact rational / natural-number pre-computation for Round 36 (CPD-3 / E_tow = 146).
Mirrors every Lean 4 definition and enclosure in Transfer/, Case3/, FirstCrossing/, Seed/, and Recipe/.
"""
from fractions import Fraction
import json, math, pathlib

# ---- Fixed .b parameters (UNCHANGED from E162) ----
G_gap = 6144
stageRate = Fraction(327455, 10**6)
tStar_b = 168
pInit_b = 169
Hstar_b = 500
Hpack_b = 33
alpha_num, alpha_den = 3, 25
qMass = Fraction(38177, 125000)
bAn = Fraction(12500000000, 8664339757)
qPack = Fraction(1527079, 5000000)
Gammapk = Fraction(2113, 500)
zStar = Fraction(133, 3125)
lc = Fraction(157263, 100000)
devEta_b = Fraction(1653, 125)
devSigma_b = Fraction(383, 2500)
Uo_b = Fraction(743222777209534, 10**20)
Uv_b = Fraction(27986092430721741, 10**20)
Ud_b = Fraction(13539748627993287, 10**20)

# ---- New E146 .b parameters ----
Aexp_b = Fraction(56, 25)       # 2.24
amix_b = Aexp_b - Fraction(1, 4) # 199/100 < 2
rStar_b = 4
Kstar_b = [1200, 460, 260, 1024, 2**30]
ROmega_mult = 55
E_tow = 146
cap_denom = 79 # FcCapSumProp denominator: 82 -> 79
H_hist = 360   # PairingSharp / PhHhist: 344 -> 360

# C3NeartopPaid gate checks for Aexp_b = 56/25, gapSplit_b m = 3*m/2
assert (Fraction(38177, 125000)**25) * (Fraction(2048, 1279)**56) < (Fraction(999, 1000)**25)
assert (Fraction(96338641, 10**8)**25) * (Fraction(2048, 2045)**56) < (Fraction(97, 100)**25)

# ---- 1. ccont(.b), xW(.b), PW(.b) ----
# (400/83)^(56/25) < ccont_b <=> 400^56 * den^25 < num^25 * 83^56
val_ccont = (400 / 83) ** float(Aexp_b)
ccont_b_num = math.ceil(val_ccont * 10**10) + 1
ccont_b = Fraction(ccont_b_num, 10**10)
assert (400**56) * (ccont_b.denominator**25) < (ccont_b.numerator**25) * (83**56)

xW_b = zStar * tStar_b - Aexp_b * lc
assert xW_b > 0
PW_b = sum(xW_b**j / math.factorial(j) for j in range(21))
PW_b_lo = math.floor(PW_b * 10**6)
PW_b_hi = math.ceil(PW_b * 10**6)
assert Fraction(PW_b_lo, 10**6) < PW_b < Fraction(PW_b_hi, 10**6)

# ---- 2. Schedule, Case3 deadlines (rStar_b = 4), Dsc (gapSplit = 3m/2), DF ----
p = [pInit_b]
for i in range(rStar_b):
    k = Kstar_b[i]
    p.append(p[-1] + (alpha_num * k * (p[-1] + 1) + alpha_den - 1) // alpha_den + Hstar_b + tStar_b + 1)

Vstar_b = p[rStar_b - 1] + 1
Pstar_b = p[rStar_b] + 1
assert Vstar_b >= 2**18
assert Pstar_b < 2**94
assert 2**22 <= Pstar_b + 64

S_b = [Kstar_b[i] * (p[i] + 1) for i in range(5)]
W_len = [(alpha_num * S_b[i] + alpha_den - 1) // alpha_den + Hstar_b for i in range(5)]

hst = G_gap // 4 + tStar_b + 1 # 1705
deadlines = [p[0]]
t4_list = []
for s in range(rStar_b - 1):
    u_in = deadlines[-1] + 4 * hst
    assert p[s] < u_in <= p[s + 1], f"stage {s}: {p[s]} < {u_in} <= {p[s+1]}"
    t4_list.append(u_in)
    t_next = max(deadlines[-1] + 5 * hst, u_in + W_len[s + 1] + tStar_b + 1)
    assert t_next <= p[s + 2], f"stage {s}: {t_next} <= {p[s+2]}"
    deadlines.append(t_next)

ROmega_b = ROmega_mult * Vstar_b
omegaFar_b = ROmega_b * ROmega_b
# gapSplit .b m = 3*m/2 => Dsc .b = 2 + Pstar .b + (2 * omegaFar .b + 2) / 3
Dsc_b = 2 + Pstar_b + (2 * omegaFar_b + 2) // 3
DF_b = 2 * Dsc_b + 6
Dbad_b = (2**21) * (Pstar_b + 64)
assert 2**43 <= Dbad_b < 2**61 <= Dsc_b, (Dbad_b.bit_length(), Dsc_b.bit_length())

# ---- 3. ePiece(.b) exact ceilings ----
def exp_num(a, d, n=80):
    q = 1
    for k in range(n):
        q = (k + 1) * d * q + pow(a, k + 1)
    return q

for idx in range(rStar_b):
    assert p[idx] + W_len[idx] + 1 <= Pstar_b
assert Pstar_b <= p[rStar_b - 1] + 1 + W_len[rStar_b]

a0 = 225 * W_len[0] - 26 * S_b[0]
d0 = 4608
m0 = p[0] + 1
Q0 = exp_num(a0, d0, 80)
rhs0 = (10**24) * m0 * (d0**80) * math.factorial(80)
c0 = (rhs0 - 1) // Q0
assert c0 * Q0 < rhs0 <= (c0 + 1) * Q0

for idx in [1, 2, 3]:
    a_i = 225 * W_len[idx] - 26 * S_b[idx]
    t_cl = Fraction(a_i, 4608)
    assert t_cl >= 600, f"idx={idx} t_cl={float(t_cl)}"
    n_cl = p[idx] - p[idx - 1]
    assert (10**24) * n_cl * math.factorial(20) <= 600**20

# S02EpieceValue sums i in range 4 (i=0,1,2,3); p[3] contribution might be < 10^-24
ePiece_b_num = (c0 + 1) + 1 + 1 + 1 # upper bound 10^-24 each for i=1,2,3
ePiece_b = Fraction(ePiece_b_num, 10**24)

# ---- 4. piAd, piAdPlus, Esq, budPlus ----
totalAllowance = [182 + 1174 + devEta_b * p[i] for i in range(rStar_b)]
Xd_p = [102 + devSigma_b * p[i] / 4 for i in range(rStar_b)]
aStar = [bAn * S_b[i] - totalAllowance[i] - 1 for i in range(rStar_b)]
assert all(a > 0 for a in aStar)
cStar = [Fraction(127, 40) * (2 * Xd_p[i] + 1) + totalAllowance[i] for i in range(rStar_b)]
B_p = [2 * Xd_p[i] + Fraction(8, 25) * totalAllowance[i] + 1 for i in range(rStar_b)]
rho_p = [Fraction(127, 40) * (B_p[i] + Hpack_b) / aStar[i] for i in range(rStar_b)]
eta_b = [Fraction(1), Fraction(77, 100), stageRate, stageRate**2, stageRate**3]

piAd_b = sum(eta_b[i] * (qPack * cStar[i] + Fraction(127, 40) * (Hpack_b * qPack + Gammapk / 4)) / aStar[i] for i in range(rStar_b))
piAdPlus_b_num = math.ceil(piAd_b * 10**16)
piAdPlus_b = Fraction(piAdPlus_b_num, 10**16)
assert piAd_b <= piAdPlus_b

Esq_b = (Fraction(49, 120) * sum(eta_b[i] * (4 * qPack * (B_p[i] + Hpack_b) + Gammapk) * (1 + rho_p[i]) for i in range(rStar_b)) + 1) / ROmega_b
epsInit_b = Fraction(11, 16)**Hpack_b + Fraction(2161, 2**127) + Fraction(148, omegaFar_b)

budPlus_b = Fraction(1, 8000) + qMass / PW_b + (ccont_b - 1 / PW_b) * (
    piAdPlus_b + qMass * eta_b[rStar_b] + Esq_b + Uo_b + epsInit_b + qMass * (Uv_b + Ud_b + ePiece_b)
)
slack_b = 1 - budPlus_b
assert slack_b > 0
slack_b_lo = math.floor(slack_b * 10**15)
slack_b_hi = slack_b_lo + 1
assert Fraction(slack_b_lo, 10**15) < slack_b < Fraction(slack_b_hi, 10**15)

# ---- 5. S02DFHead & S02Log2Bstar ----
Y15 = 15 * DF_b
e_b = (Y15 // 2).bit_length() - 1
shift = 78 - e_b
assert shift > 0
a_head = (15 * DF_b) << shift
assert Fraction(a_head, 2**shift) <= 15 * DF_b < Fraction(a_head + 1, 2**shift)
u_lo = Fraction(a_head, 2**79)
u_hi = Fraction(a_head + 1, 2**79)

def cf_convergents(frac):
    a, b = frac.numerator, frac.denominator
    convs = []
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    while b:
        k = a // b
        p0, p1 = p1, k * p1 + p0
        q0, q1 = q1, k * q1 + q0
        convs.append(Fraction(p1, q1))
        a, b = b, a - k * b
    return convs

cl = max(c for c in cf_convergents(u_lo) if c <= u_lo and c.denominator < 10**9)
cu = min(c for c in cf_convergents(u_hi) if c >= u_hi and c.denominator < 10**9)
assert cl * (2**e_b) <= Fraction(a_head, 2**(shift + 1)) <= Fraction(15, 2) * DF_b
assert Fraction(15, 2) * DF_b <= Fraction(a_head + 1, 2**(shift + 1)) <= cu * (2**e_b)

def atanh_bounds(y, n):
    t = (y - 1) / (y + 1)
    s = 2 * sum(Fraction(1, 2*j + 1) * (t**(2*j + 1)) for j in range(n))
    err = Fraction(2) / ((2*n + 1) * (1 - t*t)) * (t**(2*n + 1))
    return s, s + err

l2_lo, l2_hi = atanh_bounds(Fraction(2), 16)
lu_lo, _ = atanh_bounds(cl, 11)
_, lu_hi = atanh_bounds(cu, 11)
lu_lo_16 = math.floor(lu_lo * 10**16)
lu_hi_16 = math.ceil(lu_hi * 10**16)
assert Fraction(lu_lo_16, 10**16) <= lu_lo and lu_hi <= Fraction(lu_hi_16, 10**16)

l2_m = Fraction(6931471805599452, 10**16)
l2_p = Fraction(6931471805599454, 10**16)
assert l2_m <= l2_lo and l2_hi <= l2_p

logBF_lo = Aexp_b * (e_b + Fraction(lu_lo_16, 10**16) / l2_p)
logBF_hi = Aexp_b * (e_b + Fraction(lu_hi_16, 10**16) / l2_m)
logBF_10_lo = math.floor(logBF_lo * 10**10)
logBF_10_hi = math.ceil(logBF_hi * 10**10)
assert Fraction(logBF_10_lo, 10**10) < logBF_lo and logBF_hi < Fraction(logBF_10_hi, 10**10)
assert logBF_10_hi - logBF_10_lo <= 2

# ---- 6. PhBootPowerLower, bootU, bootV (amix_b = 199/100) ----
# log c_bt > 76034686275 / 10^12, log c_bt < 76034686276 / 10^12
# amix_b * log c_bt > (199/100) * 76034686275 / 10^12 = 15130902568725 / 10^14 = 605236102749 / (4 * 10^12)
cbt_log_lo = Fraction(76034686275, 10**12)
cbt_log_hi = Fraction(76034686276, 10**12)
x_boot = amix_b * cbt_log_lo
boot_exp_sum = sum(x_boot**i / math.factorial(i) for i in range(9))
z0_num = math.floor(boot_exp_sum * 10**9)
z0 = Fraction(z0_num, 10**9)
assert z0 <= boot_exp_sum
u_b_hi_num = math.ceil((Fraction(1) / (z0 - 1)) * 10**8)
u_b_hi = Fraction(u_b_hi_num, 10**8)
assert Fraction(1) / (z0 - 1) < u_b_hi
v_b_hi_num = math.ceil((z0 * cbt_log_hi / ((z0 - 1)**2)) * 10**8)
v_b_hi = Fraction(v_b_hi_num, 10**8)
assert z0 * cbt_log_hi < v_b_hi * (z0 - 1)**2

# ---- 7. Find minimal N_* closing all bounds ----
l2_d15_lo = Fraction(693147180559945, 10**15)
l2_d15_hi = Fraction(693147180559946, 10**15)
lg_d15_lo = Fraction(9950330853168, 10**15)
lg_d15_hi = Fraction(9950330853169, 10**15)

N_star = None
for N_cand in range(8650, 8750):
    gamma_b = amix_b - Fraction(1, 2) # 149/100
    lam_hi = Fraction(logBF_10_hi, 10**10) * l2_d15_hi - 12 * amix_b * l2_d15_lo - gamma_b * N_cand * lg_d15_lo
    x0_num = math.floor(-lam_hi * 1000)
    x0 = Fraction(x0_num, 1000)
    if not (x0 < -lam_hi):
        continue
    ex64_sum = sum((x0 / 64)**k / math.factorial(k) for k in range(21))
    ex64_num = math.floor(ex64_sum * 10**6)
    sigma_e16 = math.floor((Fraction(ex64_num, 10**6)**64) / 10**16)
    sigma_val = sigma_e16 * 10**16

    L_hi_raw = u_b_hi * (12 * l2_d15_hi + N_cand * lg_d15_hi) + v_b_hi
    aff_num = math.ceil(L_hi_raw * 10**4) + 1
    sqN_num = math.ceil(math.sqrt(N_cand) * 10**4)
    assert Fraction(sqN_num, 10**4)**2 >= N_cand
    N52_ub = Fraction(N_cand**2 * sqN_num, 10**4)
    emx_ub = 36 * H_hist * N52_ub * Fraction(aff_num, 10**4) / sigma_val
    emx_micro = math.ceil(emx_ub * 10**6)
    assert emx_ub < Fraction(emx_micro, 10**6)

    ratio_mx = ((1 + 1/N_cand)**3.5) * (1.01**(-float(gamma_b)))
    rho_mx_num = math.ceil((ratio_mx + 1e-6) * 10**6)
    y0_bound = gamma_b * lg_d15_lo - Fraction(7, 2 * N_cand)
    y0_num = math.floor(y0_bound * 10**6)
    S_y0 = sum(Fraction(y0_num, 10**6)**k / math.factorial(k) for k in range(5))
    if not (Fraction(rho_mx_num, 10**6) * S_y0 >= 1):
        continue

    emx_plus1 = emx_micro + 1
    rho_mx_frac = Fraction(rho_mx_num, 10**6)
    tail_main_rat = Fraction(emx_plus1, 10**6) / (1 - rho_mx_frac)
    if tail_main_rat + Fraction(200, 2**78) < Fraction(6, 7):
        N_star = N_cand
        break

assert N_star is not None
print(f"Found minimal N_star = {N_star}")

# Check all N_* inequalities:
# (a) NstarGate: 1.01^N_star > 2^120 > 2^68
k_70 = N_star // 70
assert 70 * k_70 <= N_star
assert k_70 >= 120
# 2^8 * 2^34 * 2^(-k_70) <= 10^-6:
assert N_star**5 < 2**68
assert Fraction(1, 2**(k_70 - 42)) <= Fraction(1, 10**6)

# (b) Central ratio nat: (N_* + 1)^5 * 10^16 < N_*^5 * (101 * rho_central_num)^2
rho_central_num = math.ceil((((N_star + 1) / N_star)**2.5 * (100 / 101) + 1e-6) * 10**6)
c_rat_rhs = 101 * rho_central_num
assert (N_star + 1)**5 * (10**16) < (N_star**5) * (c_rat_rhs**2)

# (c) Cap ratio nat: (N_* + 1)^140 * (101^28 * 200^56) < N_*^140 * (2 * 100^28 * 199^56)
assert (N_star + 1)**140 * (101**28 * 200**56) < (N_star**140) * (2 * 100**28 * 199**56)
k_cap = N_star // 56
assert 56 * k_cap <= N_star
cap_rem = N_star - 56 * k_cap
# Check exponent for theta^N_*: (101^(28*k_cap) * 2^cap_shift <= 2^k_cap * 100^(28*k_cap))
# Since N_*^{5/2} < 2^34 and 2^-20 prefix, if cap_shift = 92 => 2^(-20+34-92) = 2^-78
cap_pow_neg = 92
cap_tail_pow = cap_pow_neg + 20 - 34 # 78
assert (101**(28 * k_cap)) * (2**cap_pow_neg) <= (2**k_cap) * (100**(28 * k_cap))

# (d) NstarTail rational check (separate rho_mx and rho_central)
rho_central_frac = Fraction(rho_central_num, 10**6)
tail_main_rat = Fraction(emx_micro, 10**6) / (1 - rho_mx_frac) + Fraction(1, 10**6) / (1 - rho_central_frac)
gap_to_6_7 = Fraction(6, 7) - tail_main_rat
assert gap_to_6_7 > 0 and Fraction(200) * gap_to_6_7.denominator < gap_to_6_7.numerator * (2**cap_tail_pow)

# (e) FcCapSumProp & Overlap (denom = cap_denom = 79, H_hist = 360)
# 39 * 79 <= 78 * 40 (holds!) and 360 <= 5 * 79 (360 <= 395, holds!)
assert 39 * cap_denom <= (cap_denom - 1) * 40
assert H_hist <= 5 * cap_denom
# 112*(1 + sum_{j<n}(cap j + 3)) <= 112 + 3584 n + n^2 - n.
# Clear denom 79 & 112 -> 79 * (112 + 3583 n + n^2) < 112 * n^2 <=> 33 n^2 - 283057 n - 8848 > 0
assert 33 * (N_star**2) - 283057 * N_star - 8848 > 0
assert cap_denom * (1 + sum(29 + j // 56 + 3 for j in range(N_star))) < N_star**2

# (f) Seed/S05HistFiberBound & S05WidthSumBound
# scale n >= 16544 + 166 * n (check ScalesLinearLower.lean!)
scale_N = 16544 + 166 * N_star
assert 16546 < scale_N // 5
# S05WidthSumBound: 16 + j / 69 <= n / 61 (check!)
assert 16 * 61 * 69 <= (69 - 61) * N_star # 67344 <= 8 * N_star -> N_star >= 8418!
# Check 32 * 16644 * 10^4 <= 61 * K_wd^2: sqrt(32*16644*10000/61) = 9344.13 -> K_wd = 9345
K_wd = 9345
assert 32 * 16644 * 10**4 <= 61 * (K_wd**2)
# forty_nine_mul_le_growthRatio_pow: k = N_star // 5
k_div5 = N_star // 5
assert 49 * (5 * k_div5 + 4) * (100**5) <= (k_div5**5)
# Combine geometric series: 2 * K_wd/100 * 401/2 = 9345 * 401 / 100 = 3747345/100 = 37473.45; + 3/7 = 37473.88 < 37474!
wd_total_coeff = math.ceil(Fraction(K_wd * 401, 100) + Fraction(3, 7))
assert Fraction(K_wd * 401, 100) + Fraction(3, 7) < wd_total_coeff
assert 97 * wd_total_coeff <= 128 * cap_denom * H_hist

# (g) Exact conductor q_* & TowerExp = 146
num_q = 1668728 * (101 ** N_star)
den_q = 100 ** N_star
q_star = (num_q + den_q - 1) // den_q
assert (q_star - 1) * den_q < num_q <= q_star * den_q
assert 800 + 317 * q_star < 200 * (2 ** E_tow)

hi_digits = q_star // (10**25)
lo_digits = q_star % (10**25)

res = {
    "G_gap": G_gap,
    "hst": hst,
    "stageRate": str(stageRate),
    "Aexp_b": str(Aexp_b),
    "amix_b": str(amix_b),
    "ccont_b": f"{ccont_b.numerator}/{ccont_b.denominator}",
    "xW_b": f"{xW_b.numerator}/{xW_b.denominator}",
    "PW_b_lo": PW_b_lo,
    "PW_b_hi": PW_b_hi,
    "rStar_b": rStar_b,
    "Kstar_b": Kstar_b[:4],
    "schedule_b": p,
    "sStar_b": S_b,
    "windowLength_b": W_len,
    "stage_deadlines_b": deadlines,
    "stage_t4_b": t4_list,
    "Vstar_b": Vstar_b,
    "Pstar_b": Pstar_b,
    "ROmega_mult": ROmega_mult,
    "ROmega_b": ROmega_b,
    "omegaFar_b": omegaFar_b,
    "Dsc_b": Dsc_b,
    "DF_b": DF_b,
    "Dbad_b": Dbad_b,
    "ePiece_a0": a0,
    "ePiece_c0": c0,
    "ePiece_b_num": ePiece_b_num,
    "piAd_b_float": float(piAd_b),
    "piAdPlus_b_num": piAdPlus_b_num,
    "budPlus_b_float": float(budPlus_b),
    "one_sub_budPlus_b_float": float(slack_b),
    "slack_b_15_lo": slack_b_lo,
    "slack_b_15_hi": slack_b_hi,
    "DF_head_e": e_b,
    "DF_head_shift": shift,
    "DF_head_a": a_head,
    "cl": f"{cl.numerator}/{cl.denominator}",
    "cu": f"{cu.numerator}/{cu.denominator}",
    "lu_lo_16": lu_lo_16,
    "lu_hi_16": lu_hi_16,
    "logBF_10_lo": logBF_10_lo,
    "logBF_10_hi": logBF_10_hi,
    "boot_x_num": x_boot.numerator,
    "boot_x_den": x_boot.denominator,
    "boot_z0_e9": z0_num,
    "bootU_hi_e8": u_b_hi_num,
    "bootV_hi_e8": v_b_hi_num,
    "N_star": N_star,
    "x0_milli": x0_num,
    "ex64_micro": ex64_num,
    "sigma_e16": sigma_e16,
    "sqN_e4": sqN_num,
    "aff_e4": aff_num,
    "emx_micro": emx_micro,
    "emx_plus1_micro": emx_plus1,
    "tail_main_rat": f"{tail_main_rat.numerator}/{tail_main_rat.denominator} = {float(tail_main_rat):.8f}",
    "gap_to_6_7": f"{gap_to_6_7.numerator}/{gap_to_6_7.denominator} = {float(gap_to_6_7):.8f}",
    "y0_micro": y0_num,
    "rho_mx_micro": rho_mx_num,
    "rho_central_micro": rho_central_num,
    "c_rat_rhs": c_rat_rhs,
    "k_70": k_70,
    "k_cap": k_cap,
    "cap_rem": cap_rem,
    "cap_pow_neg": cap_pow_neg,
    "cap_tail_pow": cap_tail_pow,
    "cap_denom": cap_denom,
    "H_hist": H_hist,
    "scale_N_div_5": scale_N // 5,
    "S05_wd_K": K_wd,
    "S05_k_div5": k_div5,
    "S05_wd_total_coeff": wd_total_coeff,
    "q_star_str": str(q_star),
    "q_star_hi_1e25": str(hi_digits),
    "q_star_lo_1e25": str(lo_digits),
    "E_tow": E_tow,
    "800_add_317q_ratio_to_200_2powE": float(Fraction(800 + 317 * q_star, 200 * (2**E_tow))),
}

pathlib.Path("/home/canary/antigravity/scripts/round36_e146_constants.json").write_text(json.dumps(res, indent=2))
print(json.dumps(res, indent=2))
