import Final96
import CollatzPosDens.Seed.S05JointCertExists
import CollatzPosDens.Seed.S05OfflawBelow
open CollatzPosDens R93 R95 R96 Finset
open scoped ENNReal Classical
noncomputable section
namespace R97

def pre (a b : ℕ+) : W 2 := ⟨[a,b], rfl⟩
def part (u : W 2) : ℝ≥0∞ :=
  ∑' v : W (grid 0 - 2), if raw (u.val ++ v.val) then
    (u.val ++ v.val : Word).massWeight else 0

lemma splitRaw : P (grid 0) raw = ∑' u, part u :=
  cut (show 2 ≤ grid 0 by decide) raw

lemma row (a b : ℕ+) (k : Fin 6199) (g : ℕ)
    (hp : pair [a,b])
    (hk : 512 * (2^b.val + 3) + 9 * offlawGridNum k.val ≤ 512 * 2^(a.val+b.val))
    (hg : jointCertG k = g) :
    (g:ℝ) / 2^(62+a.val+b.val) ≤ (part (pre a b)).toReal := by
  let f : Event := fun v => (off v : ℝ) ≤ (offlawGrid k.val : ℝ)
  let m := grid 24 - 2
  have hm : m ≤ grid 0 - 2 := by unfold m; decide
  have c : (g:ℝ) / 2^62 ≤ (P (grid 0 - 2) (fun v => f (v.take m))).toReal := by
    rw [front hm f]
    apply (ENNReal.ofReal_le_iff_le_toReal (fin m f)).mp
    rw [toGeom]
    have z := isOfflawCert_jointCertG.offlawStep_le_offlawCdf m (offlawGrid k.val)
    rw [offlawStep_offlawGrid,hg] at z
    exact z
  have imp (v : Word) (h : f (v.take m)) : raw ([a,b] ++ v) := by
    constructor
    · rw [show grid 24 = m+2 by unfold m; decide]
      change beta (a.val :: b.val :: (nums v).take m) ≤ 1
      rw [beta,beta,show (nums v).take m = nums (v.take m) from List.map_take.symm,betaEq]
      unfold f at h
      rw [offlawGrid_eq_offlawGridNum] at h
      have e : off (v.take m) ≤ (offlawGridNum k.val : ℚ)/512 := by exact_mod_cast h
      have l : (512:ℚ) * (2^b.val + 3) + 9 * offlawGridNum k.val ≤ 512 * 2^(a.val+b.val) := by exact_mod_cast hk
      rw [pow_add] at l
      field_simp
      linarith
    · rcases hp with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact Or.inl ⟨i,hi.trans (List.prefix_append _ _)⟩
      · exact Or.inr ⟨i,hi.trans (List.prefix_append _ _)⟩
  have z : Word.massWeight [a,b] * P (grid 0 - 2) (fun v => f (v.take m)) ≤ part (pre a b) := by
    rw [P,← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun v => ?_
    change _ ≤ if raw ([a,b] ++ v.val) then Word.massWeight ([a,b] ++ v.val) else 0
    split_ifs with h j
    · simp only [Word.massWeight,Word.valSum_append,pow_add,le_refl]
    · exact (j (imp _ h)).elim
    all_goals simp
  have t : part (pre a b) ≠ ⊤ := ne_top_of_le_ne_top
    (show (∑' u, part u) ≠ ⊤ by rw [← splitRaw]; exact fin _ _) (ENNReal.le_tsum (pre a b))
  have q := ENNReal.toReal_mono t z
  rw [ENNReal.toReal_mul,Word.massWeight,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    show Word.valSum [a,b] = a.val+b.val by simp [Word.valSum]] at q
  refine le_trans ?_ q
  rw [Nat.add_assoc,pow_add,inv_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (inv_nonneg.mpr (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (a.val+b.val))))
  field_simp
  exact le_rfl

lemma total (s : Finset (W 2)) :
    9 * ∑ u ∈ s, (part u).toReal ≤ baseMass := by
  unfold baseMass
  have t : (∑' u, part u) ≠ ⊤ := by rw [← splitRaw]; exact fin _ _
  rw [splitRaw, ← ENNReal.toReal_sum (fun u _ => ne_top_of_le_ne_top t (ENNReal.le_tsum u))]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono t (ENNReal.sum_le_tsum s)) (by norm_num)
