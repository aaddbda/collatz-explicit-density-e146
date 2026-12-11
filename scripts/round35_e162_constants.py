#!/usr/bin/env python3
"""
Exact rational / natural-number pre-computation for Round 35 Phase 2 (E_tow = 162, strict dominance).
Mirrors every Lean 4 definition and enclosure in Transfer/, Case3/, and Recipe/.
"""
from fractions import Fraction
import json, math, pathlib

# ---- Fixed .b parameters (UNCHANGED) ----
Aexp_b = Fraction(17, 10)
tStar_b = 168
pInit_b = 169
Hstar_b = 500
Hpack_b = 33
alpha_num, alpha_den = 3, 25
rStar_b = 3
qMass = Fraction(38177, 125000)
bAn = Fraction(12500000000, 8664339757)
qPack = Fraction(1527079, 5000000)
Gammapk = Fraction(2113, 500)
zStar = Fraction(133, 3125)
lc = Fraction(157263, 100000)
ccont_b = Fraction(7245014059, 500000000)
devEta_b = Fraction(1653, 125)
devSigma_b = Fraction(383, 2500)
Uo_b = Fraction(743222777209534, 10**20)
Uv_b = Fraction(27986092430721741, 10**20)
Ud_b = Fraction(13539748627993287, 10**20)
# Notice exact xW_b and PW_b depend ONLY on tStar_b, Aexp_b, zStar, lc (all UNCHANGED!)
xW_b = zStar * tStar_b - Aexp_b * lc
assert xW_b == Fraction(4476609, 10**6)
PW_b = sum(xW_b**j / math.factorial(j) for j in range(21))

# ---- Updated .b parameters (E162) ----
G_gap = 6144
stageRate = Fraction(327455, 10**6)
Kstar_b = [640, 210, 1024, 2**30]
ROmega_mult = 52
N_star = 9795
E_tow = 162

# ---- 1. Verify Case3 b_* at G = 6144 ----
Sh_1 = Fraction(149160843578876007, 53687091200000000)
Dh_1 = Fraction(90751350494755481, 21474836480000000)
Sh_3 = Fraction(319022353342658719, 107374182400000000)
Dh_3 = Fraction(258514465939645767, 53687091200000000)
W_16 = Fraction(65459, 16384)
Y_sqrt = math.sqrt(2 * (3 * G_gap - 46))
E_exp = math.exp(-2 * G_gap / 289)
b1 = 1 - float(Sh_1)/4 + float(Dh_1)/Y_sqrt + float(W_16)*E_exp
b3 = 1 - float(Sh_3)/4 + float(Dh_3)/Y_sqrt + float(W_16)*E_exp
assert max(b1, b3) < float(stageRate), f"b_* failed: {b1}, {b3}"

# Verify exact C3FutureMass rational inequalities at G = 6144:
# Look at Y_lb: 191 < sqrt(2*(3*6144 - 46))? 2*(18432-46)=36772. sqrt(36772) = 191.760267...
# Find rational lower bound Y_lo^2 <= 36772 and exp upper bound via Taylor or (1 + x/n)^(-n):
Y_lo_num, Y_lo_den = 19176, 100 # 191.76^2 = 36771.8976 <= 36772
assert Y_lo_num**2 <= 2 * (3 * G_gap - 46) * (Y_lo_den**2)
# 2 * 6144 / 289 = 12288 / 289 = 42.51903114...
# Partial sum of exp(12288/289): 50 terms easily gives exact lower bound!
exp_arg = Fraction(2 * G_gap, 289)
exp_lb = sum(exp_arg**k / math.factorial(k) for k in range(85))
b1_exact_ub = 1 - Sh_1/4 + Dh_1 * Fraction(Y_lo_den, Y_lo_num) + W_16 / exp_lb
b3_exact_ub = 1 - Sh_3/4 + Dh_3 * Fraction(Y_lo_den, Y_lo_num) + W_16 / exp_lb
assert b1_exact_ub < stageRate and b3_exact_ub < stageRate, (float(b1_exact_ub), float(b3_exact_ub))

# ---- 2. Schedule & Transfer values ----
p = [pInit_b]
for i in range(rStar_b):
    k = Kstar_b[i]
    p.append(p[-1] + (alpha_num * k * (p[-1] + 1) + alpha_den - 1) // alpha_den + Hstar_b + tStar_b + 1)
assert p == [169, 13894, 364717, 45181934]

Vstar_b = p[2] + 1 # 364718
Pstar_b = p[3] + 1 # 45181935
assert Vstar_b >= 2**18 # 262144 -> near gate & Vstar_ge_2_pow_18 preserved!
assert Pstar_b < 2**94
assert 2**22 <= Pstar_b + 64

S_b = [Kstar_b[i] * (p[i] + 1) for i in range(4)]
W_len = [(alpha_num * S_b[i] + alpha_den - 1) // alpha_den + Hstar_b for i in range(4)]

# Case3 stage deadlines at G = 6144
hst = G_gap // 4 + tStar_b + 1 # 1705
t0 = p[0]
t0_4 = t0 + 4 * hst
assert p[0] < t0_4 <= p[1]
t1 = max(t0 + 5 * hst, t0_4 + (alpha_num * S_b[1] + alpha_den - 1) // alpha_den + Hstar_b + tStar_b + 1)
t1_4 = t1 + 4 * hst
assert p[1] < t1_4 <= p[2]
t2 = max(t1 + 5 * hst, t1_4 + (alpha_num * S_b[2] + alpha_den - 1) // alpha_den + Hstar_b + tStar_b + 1)
assert t2 <= p[3]

ROmega_b = ROmega_mult * Vstar_b # 18965336
omegaFar_b = ROmega_b * ROmega_b # 359683969592896
assert omegaFar_b % 2 == 0
Dsc_b = 2 + Pstar_b + (omegaFar_b + 1) // 2
DF_b = 2 * Dsc_b + 6
Dbad_b = (2**21) * (Pstar_b + 64)
assert Dbad_b < 2**47 <= Dsc_b

# ---- 3. ePiece(.b) exact ceilings ----
def exp_num(a, d, n=80):
    q = 1
    for k in range(n):
        q = (k + 1) * d * q + pow(a, k + 1)
    return q

assert p[0] + W_len[0] + 1 <= Pstar_b
assert p[1] + W_len[1] + 1 <= Pstar_b
assert p[2] + W_len[2] + 1 <= Pstar_b
assert Pstar_b <= p[2] + 1 + W_len[3]

# t^cl_0: (225 * W_len[0] - 26 * S_b[0]) / 4608
a0 = 225 * W_len[0] - 26 * S_b[0]
d0 = 4608
m0 = p[0] + 1 # 170
Q0 = exp_num(a0, d0, 80)
rhs0 = (10**24) * m0 * (d0**80) * math.factorial(80)
c0 = (rhs0 - 1) // Q0 # so c0 * Q0 < rhs0 <= (c0 + 1) * Q0
assert c0 * Q0 < rhs0 <= (c0 + 1) * Q0

# Verify L = 600, j = 20 works for i = 1 and i = 2!
for idx in [1, 2]:
    a_i = 225 * W_len[idx] - 26 * S_b[idx]
    t_cl = Fraction(a_i, 4608)
    assert t_cl >= 600, f"idx={idx} t_cl={float(t_cl)}"
    n_cl = p[idx] - p[idx - 1]
    assert (10**24) * n_cl * math.factorial(20) <= 600**20

ePiece_b_num = (c0 + 1) + 1 + 1 # ceiling_0 + 1 + 1 + 0
ePiece_b = Fraction(ePiece_b_num, 10**24)

# ---- 4. piAd, piAdPlus, Esq, budPlus ----
totalAllowance = [182 + 1174 + devEta_b * p[i] for i in range(3)]
Xd_p = [102 + devSigma_b * p[i] / 4 for i in range(3)]
aStar = [bAn * S_b[i] - totalAllowance[i] - 1 for i in range(3)]
cStar = [Fraction(127, 40) * (2 * Xd_p[i] + 1) + totalAllowance[i] for i in range(3)]
B_p = [2 * Xd_p[i] + Fraction(8, 25) * totalAllowance[i] + 1 for i in range(3)]
rho_p = [Fraction(127, 40) * (B_p[i] + Hpack_b) / aStar[i] for i in range(3)]
eta_b = [Fraction(1), Fraction(77, 100), stageRate, stageRate**2]

piAd_b = sum(eta_b[i] * (qPack * cStar[i] + Fraction(127, 40) * (Hpack_b * qPack + Gammapk / 4)) / aStar[i] for i in range(3))
# 16-digit ceiling in 10^-16:
piAdPlus_b_num = math.ceil(piAd_b * 10**16)
piAdPlus_b = Fraction(piAdPlus_b_num, 10**16)
assert piAd_b <= piAdPlus_b

Esq_b = (Fraction(49, 120) * sum(eta_b[i] * (4 * qPack * (B_p[i] + Hpack_b) + Gammapk) * (1 + rho_p[i]) for i in range(3)) + 1) / ROmega_b
epsInit_b = Fraction(11, 16)**Hpack_b + Fraction(2161, 2**127) + Fraction(148, omegaFar_b)

budPlus_b = Fraction(1, 8000) + qMass / PW_b + (ccont_b - 1 / PW_b) * (
    piAdPlus_b + qMass * eta_b[3] + Esq_b + Uo_b + epsInit_b + qMass * (Uv_b + Ud_b + ePiece_b)
)
slack_b = 1 - budPlus_b
assert slack_b > 0
slack_b_lo = math.floor(slack_b * 10**15)
slack_b_hi = slack_b_lo + 1
assert Fraction(slack_b_lo, 10**15) < slack_b < Fraction(slack_b_hi, 10**15)

# ---- 5. S02DFHead & S02Log2Bstar ----
# Find e such that 2^e <= 15/2 * DF_b < 2^(e+1)
Y15 = 15 * DF_b # so 15/2 * DF_b = Y15 / 2
e_b = (Y15 // 2).bit_length() - 1
# Want a_head / 2^79 * 2^(e_b + 1) <= 15 * DF_b < (a_head + 1) / 2^79 * 2^(e_b + 1)
# Note if e_b < 78, shift = 78 - e_b; check in DF_head_b: 15 * DF_b * 2^(78 - e_b)
shift = 78 - e_b
assert shift > 0
a_head = (15 * DF_b) << shift # exact integer!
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
# Round outward to 10^-10:
logBF_10_lo = math.floor(logBF_lo * 10**10)
logBF_10_hi = math.ceil(logBF_hi * 10**10)
assert Fraction(logBF_10_lo, 10**10) < logBF_lo and logBF_hi < Fraction(logBF_10_hi, 10**10)
assert logBF_10_hi - logBF_10_lo <= 2

# ---- 6. Recipe N_* = 9795 tail verification ----
# Compute conservative PhTailMainStart exactly like Lean!
l2_d15_lo = Fraction(693147180559945, 10**15)
l2_d15_hi = Fraction(693147180559946, 10**15)
lg_d15_lo = Fraction(9950330853168, 10**15)
lg_d15_hi = Fraction(9950330853169, 10**15)
u_b_hi = Fraction(857945620, 10**8)
v_b_hi = Fraction(624902664, 10**8)
# Exact exponent Lambda = log2(BF) * log2 - 12 * 29/20 * log2 - 19/20 * N_* * log(g)
lam_hi = Fraction(logBF_10_hi, 10**10) * l2_d15_hi - Fraction(12 * 29, 20) * l2_d15_lo - Fraction(19, 20) * N_star * lg_d15_lo
x0_num = math.floor(-lam_hi * 1000) # e.g. x0 = x0_num / 1000 < -lam_hi
assert Fraction(x0_num, 1000) < -lam_hi
x0 = Fraction(x0_num, 1000)
# exp_lb(x0/64)^64 with 21 terms (range 21):
ex64_sum = sum((x0 / 64)**k / math.factorial(k) for k in range(21))
ex64_num = math.floor(ex64_sum * 10**6)
assert Fraction(ex64_num, 10**6) <= ex64_sum
sigma_val = math.floor((Fraction(ex64_num, 10**6)**64) / 10**16) * 10**16

# Exact L = u_b * (12 * l2 + N_* * lg) + v_b
L_hi_raw = u_b_hi * (12 * l2_d15_hi + N_star * lg_d15_hi) + v_b_hi
aff_num = math.ceil(L_hi_raw * 10**4) # 10^-4 upper bound
# Exact rpow_le for sqrt(N_*): ceil(sqrt(N_*) * 10^4)
sqN_num = math.ceil(math.sqrt(N_star) * 10**4)
assert Fraction(sqN_num, 10**4)**2 >= N_star
N52_ub = Fraction(N_star**2 * sqN_num, 10**4)
emx_ub = 36 * 344 * N52_ub * Fraction(aff_num, 10**4) / sigma_val
emx_micro = math.ceil(emx_ub * 10**6) # E^mx_{N_*} < emx_micro / 10^6

# Check 1 + 1/j ratios at j = N_* = 9795:
ratio_mx = ((1 + 1/N_star)**3.5) * (1.01**(-0.95))
rho_mx_num = math.ceil((ratio_mx + 5e-7) * 10**6)
y0_bound = Fraction(19, 20) * lg_d15_lo - Fraction(7, 2 * N_star)
y0_num = math.floor(y0_bound * 10**6)
S_y0 = sum(Fraction(y0_num, 10**6)**k / math.factorial(k) for k in range(5))
assert Fraction(rho_mx_num, 10**6) * S_y0 >= 1

# Verify PhEjGeometric central & cap checks at N_* = 9795:
# 9795^5 < 2^68, 9795 >= 9730 = 70*139 => g^{-N_*} < 2^{-139} => 2^8 * 2^34 * 2^{-139} = 2^{-97} <= 10^{-6}
assert N_star**5 < 2**68
assert 70 * 139 <= N_star
assert Fraction(1, 2**97) <= Fraction(1, 10**6)
# central_ratio_nat: (N_* + 1)^5 * 10^16 < N_*^5 * (101 * rho_mx_num)^2
c_rat_rhs = 101 * rho_mx_num
assert (N_star + 1)**5 * (10**16) < (N_star**5) * (c_rat_rhs**2)
# cap_ratio_nat: (N_* + 1)^140 * (101^28 * 200^56) < N_*^140 * (2 * 100^28 * 199^56)
assert (N_star + 1)**140 * (101**28 * 200**56) < (N_star**140) * (2 * 100**28 * 199**56)
# capRatio_pow: 9795 = 56 * 174 + 51; check 101^(28*174) * 2^104 <= 2^174 * 100^(28*174)
assert 56 * 174 <= N_star
k_cap = N_star // 56 # 174
assert (101**(28 * k_cap)) * (2**104) <= (2**k_cap) * (100**(28 * k_cap))

# Total tail < 6/7 check (emx_micro + 1 for central 10^-6 term)
emx_plus1 = emx_micro + 1
rho_mx_frac = Fraction(rho_mx_num, 10**6)
tail_main_rat = Fraction(emx_plus1, 10**6) / (1 - rho_mx_frac)
gap_to_6_7 = Fraction(6, 7) - tail_main_rat
assert gap_to_6_7 > Fraction(200, 2**90), f"NstarTail failed: tail_main={float(tail_main_rat)}"

# Exact conductor q_* = ceil(1668728 * (101/100)^N_*)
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
    "b1_exact_ub": float(b1_exact_ub),
    "b3_exact_ub": float(b3_exact_ub),
    "exp_lb_ceil_int_pow": str(math.floor(exp_lb)),
    "Kstar_b": Kstar_b[:3],
    "schedule_b": p,
    "sStar_b": S_b,
    "windowLength_b": W_len,
    "stage_deadlines_b": [t0, t1, t2],
    "t0_4": t0_4,
    "t1_4": t1_4,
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
    "N_star": N_star,
    "x0_milli": x0_num,
    "ex64_micro": ex64_num,
    "sigma_e16": sigma_val // (10**16),
    "sqN_e4": sqN_num,
    "aff_e4": aff_num,
    "emx_micro": emx_micro,
    "emx_plus1_micro": emx_plus1,
    "tail_main_rat": f"{tail_main_rat.numerator}/{tail_main_rat.denominator} = {float(tail_main_rat):.8f}",
    "gap_to_6_7": f"{gap_to_6_7.numerator}/{gap_to_6_7.denominator} = {float(gap_to_6_7):.8f}",
    "y0_micro": y0_num,
    "rho_mx_micro": rho_mx_num,
    "c_rat_rhs": c_rat_rhs,
    "k_cap": k_cap,
    "q_star_str": str(q_star),
    "q_star_hi_1e25": str(hi_digits),
    "q_star_lo_1e25": str(lo_digits),
    "E_tow": E_tow,
    "800_add_317q_ratio_to_200_2powE": float(Fraction(800 + 317 * q_star, 200 * (2**E_tow))),
}

out_path = pathlib.Path(__file__).resolve().with_suffix(".json")
out_path.write_text(json.dumps(res, indent=2))
print(json.dumps(res, indent=2))