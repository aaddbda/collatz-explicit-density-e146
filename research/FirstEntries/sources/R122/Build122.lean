module
public import Stop122
@[expose] public section
namespace R122
open R119
open Real Finset CollatzLocal.Narrow NewTree
open scoped Classical
set_option maxHeartbeats 1600000
variable {v : ℕ} {a b : Node v} {W : ℕ → ℕ} {d : ℕ}

theorem side_on (t : Side a b d) (h : Live a) (hj : a.j < 690000)
    (hr : 4*a.r < M) : On b := by
  have p := a.path.interval.1
  have hd : 2 ≤ (2:ℝ)^d ∧ (2:ℝ)^d ≤ 4 := by
    have l := t.hd
    have u := t.hu
    interval_cases d <;> norm_num
  have g : R119.slope b.j b.e = (2:ℝ)^d*R119.slope a.j a.e/3 := by
    rw [t.j,t.e,R119.slope,R119.slope,pow_add,pow_succ]; ring
  have hs := mul_le_mul_of_nonneg_left (show a.r ≤ _ from h) (by positivity : (0:ℝ)≤2^d)
  have lo : 2 ≤ (2:ℝ)^d*a.r := by nlinarith only [hd.1,p]
  have up := mul_le_mul_of_nonneg_right hd.2 (zero_le_one.trans p)
  refine ⟨by rw [t.j]; exact hj,?_,?_⟩
  · rw [t.r]; exact max_le (by linarith) (by linarith)
  by_cases k : 1 ≤ (2:ℝ)^3840*R119.slope b.j b.e
  · left
    unfold Live
    rw [t.r]
    exact max_le k (by rw [g]; linarith only [hs])
  right
  rw [g] at k
  unfold Low floorS
  rw [t.r,g]
  have pos : (0:ℝ)<2^3840 := by positivity
  refine ⟨max_eq_left (by linarith only [hs,k]), (div_le_iff₀ pos).mpr ?_,
    (lt_div_iff₀ pos).mpr ?_⟩
  · linarith only [hs,lo]
  linarith only [k]

theorem left_on (h : Live a) (hj : a.j < 690000)
    (hr : 4*a.r < M) : On a.left := by
  refine ⟨hj.le,hr.le,Or.inl ?_⟩
  unfold Live at *
  simp only [Node.left,R119.slope,pow_add,mul_div_right_comm] at *
  linarith only [h]

def Below (a b : Node v) := ∃ w : List ℕ, b.word = w ++ a.word
theorem Below.extend {z : Node v} (h : Below b z)
    (e : b.word=d::a.word) : Below a z := by
  obtain ⟨w,eq⟩ := h
  exact ⟨w++[d],by rw [eq,e,List.append_assoc]; rfl⟩

theorem apart {z : Node v} (l : Below a.left z) (u : Below b z)
    (t : Side a b d) : False := by
  obtain ⟨w,eq⟩ := l
  obtain ⟨w',eq'⟩ := u
  have g : w ++ (0::a.word) = w' ++ (d::a.word) := by rw [← t.word,←eq']; exact eq.symm
  have k := congrArg List.reverse g
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,
    List.append_cancel_left_eq,List.cons.injEq] at k
  have := t.hd
  omega

def CutAt (a : Node v) (m : ℝ) := ∃ A : Finset (Node v),
  (∀ b ∈ A, On b ∧ Below a b) ∧ budget X (690000-a.j) m ≤ Pay A

theorem grow (c : RowTable W) (hw : ∀ i, 1 ≤ W i ∧ W i < 2^27)
    (hv : 6*(2^3864*1)<v) (n : ℕ) :
    ∀ (a : Node v) (m : ℝ), On a → a.e+n ≥ 2^21 → 0<m →
      m ≤ (219/220:ℝ)^a.j → m ≤ cap W a.x a.r → CutAt a m := by
  induction n with
  | zero =>
    intro a m h k
    have l := limit (m:=11991) h.2.1
    have d := h.1
    omega
  | succ n ih =>
    intro a m h k hm hp hc
    have endAt : budget X (690000-a.j) m ≤ Pay {a} → CutAt a m := by
      intro hstop
      refine ⟨{a},?_,hstop⟩
      intro b hb
      rw [mem_singleton.mp hb]
      exact ⟨h,[],rfl⟩
    rcases h.2.2 with live|low
    case inr => exact endAt (pay_stop hm (.inr (.inr ⟨low,hp.trans (low_cap low)⟩)))
    rcases lt_or_ge (4*a.r) (M:ℝ) with r|r
    case inr =>
      have cr : Cross a := ⟨h.1,h.2.1,r,live⟩
      exact endAt (pay_stop hm (.inr (.inl ⟨cr,hc.trans (cross_cap hw cr)⟩)))
    rcases h.1.eq_or_lt with j|j
    · exact endAt (pay_stop hm (.inl j))
    have hx : 2 < a.x := by
      have g := height (a:=a) (by decide : 0<1) hv h.1 live
      rw [Nat.cast_one] at g
      exact_mod_cast (show (2:ℝ)<a.x by linarith only [g,a.path.interval.1])
    have hl := left_on live j r
    have kl : a.left.e+n ≥ 2^21 := by change a.e+2+n ≥ _; omega
    have hu := hp.trans (pow_le_one₀ (by norm_num) (by norm_num))
    rcases R119.split c hw a hx hm hu hc with main|⟨b,d,q,t,l,u,lm,rm⟩
    · obtain ⟨A,g,p⟩ := ih _ m hl kl hm hp main
      exact ⟨A,fun z hz => ⟨(g z hz).1,(g z hz).2.extend (d:=0) rfl⟩,p⟩
    have qp : 0<q := lt_of_lt_of_le (by norm_num) l
    obtain ⟨A,g,p⟩ := ih _ _ hl kl (mul_pos hm qp)
      ((mul_le_of_le_one_right hm.le u.le).trans hp) lm
    have kb : b.e+n ≥ 2^21 := by rw [t.e]; have := t.hd; omega
    have pr : m*(1-q) ≤ (219/220:ℝ)^b.j := by
      rw [t.j,pow_succ]
      exact mul_le_mul hp (by linarith only [l]) (by linarith only [u]) (by positivity)
    obtain ⟨B,f,s⟩ := ih _ _ (side_on t live j r) kb (mul_pos hm (sub_pos.mpr u)) pr rm
    have dis : Disjoint A B := disjoint_left.mpr fun z za zb => apart (g z za).2 (f z zb).2 t
    refine ⟨A ∪ B,?_,?_⟩
    · intro z hz
      rcases mem_union.mp hz with ha|hb
      · exact ⟨(g z ha).1,(g z ha).2.extend (d:=0) rfl⟩
      exact ⟨(f z hb).1,(f z hb).2.extend t.word⟩
    rw [pay_add dis]
    change budget X (690000-a.j) _ ≤ _ at p
    rw [t.j] at s
    rw [show 690000-a.j=690000-(a.j+1)+1 by omega] at p ⊢
    exact (budget_split xp hm l u).trans (add_le_add p s)

#print axioms grow
end R122
end
