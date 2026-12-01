/- J(3), cases c = 0, 1 (at least two simple speeds): Lemmas 7, 8 and the explicit witness. -/
import LRSpectrumFull.J3.Basic

namespace LRSpectrumFull.J3

/-- **Lemma 7** at the displaced pivot `t* = 1/(m+j) + 1/((m+4) w)`:
if the residue margin dominates the displacement then `s` is good at `t*`. -/
theorem lemma7 {m j s w : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (hw : 0 < w) (hnd : ¬ (m + j) ∣ s)
    (h : (m + j) * s + (m + j) * w + (s % (m + j)) * ((m + 4) * w)
          ≤ (m + j) * ((m + 4) * w)) :
    Good (m + 4) (s * (1 / ((m : ℝ) + j) + 1 / (((m : ℝ) + 4) * w))) := by
  have hq : 0 < m + j := by omega
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have e : (s : ℝ) * (1 / ((m : ℝ) + j) + 1 / (((m : ℝ) + 4) * w))
      = ((s * ((m + 4) * w + (m + j)) : ℕ) : ℝ) / (((m + j) * ((m + 4) * w) : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < (m : ℝ) + j := by exact_mod_cast hq
    push_cast; field_simp
  rw [e]
  have hr0 : 0 < s % (m + j) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hs := Nat.div_add_mod s (m + j)
  set k := s / (m + j)
  set r := s % (m + j)
  refine good_of_nat (z := k) (by omega) (Nat.mul_pos hq (Nat.mul_pos (by omega) hw)) ?_ ?_
  · have h1 : (m + j) * w ≤ r * ((m + 4) * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega : m + j ≤ m + 4))
        (Nat.le_mul_of_pos_left _ hr0)
    calc (k * (m + 4) + 1) * ((m + j) * ((m + 4) * w))
        = ((m + j) * k * ((m + 4) * w) + (m + j) * w) * (m + 4) := by ring
      _ ≤ ((m + j) * k * ((m + 4) * w) + r * ((m + 4) * w)) * (m + 4) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (s * ((m + 4) * w)) * (m + 4) := by rw [← hs]; ring
      _ ≤ (s * ((m + 4) * w + (m + j))) * (m + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc s * ((m + 4) * w + (m + j)) * (m + 4) + (m + j) * ((m + 4) * w)
        = ((m + j) * k * ((m + 4) * w) + ((m + j) * s + (m + j) * w + r * ((m + 4) * w)))
            * (m + 4) := by rw [← hs]; ring
      _ ≤ ((m + j) * k * ((m + 4) * w) + (m + j) * ((m + 4) * w)) * (m + 4) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * (m + 4) * ((m + j) * ((m + 4) * w)) := by ring

/-- **Lemma 8** (killer congruence): if the margin test of Lemma 7 fails for a simple `s`
and `(m+j)(m+1) ≤ 3 w`, then `s ≡ -1 (mod m+j)` and `(4-j) w < (m+j) s`. -/
theorem lemma8 {m j s w : ℕ} (hj : 1 ≤ j) (hj3 : j ≤ 3) (hw : 0 < w)
    (hT : 3 * s ≤ m * (m + 2)) (hwb : (m + j) * (m + 1) ≤ 3 * w)
    (h : ¬ ((m + j) * s + (m + j) * w + (s % (m + j)) * ((m + 4) * w)
          ≤ (m + j) * ((m + 4) * w))) :
    (m + j) ∣ (s + 1) ∧ (4 - j) * w < (m + j) * s := by
  have hq : 0 < m + j := by omega
  have hr1 : s % (m + j) < m + j := Nat.mod_lt _ hq
  have hs := Nat.div_add_mod s (m + j)
  set r := s % (m + j) with hr
  push Not at h
  have key : r + 1 = m + j := by
    by_contra hne
    have hr2 : r + 2 ≤ m + j := by omega
    have h1 : (r + 2) * ((m + 4) * w) ≤ (m + j) * ((m + 4) * w) :=
      Nat.mul_le_mul_right _ hr2
    have h2 : (m + j) * w + (m + j) * ((m + 4) * w)
        ≤ (m + j) * w + 2 * ((m + 4) * w) + (m + j) * ((m + 4) * w) - 2 * ((m+4)*w) := by omega
    have h3 : (m + j) * s + (m + j) * w > 2 * ((m + 4) * w) := by
      have : (r + 2) * ((m + 4) * w) = r * ((m + 4) * w) + 2 * ((m + 4) * w) := by ring
      omega
    -- the left side is too small
    have h4 : (m + j) * w ≤ (m + 4) * w := Nat.mul_le_mul_right _ (by omega)
    have h5 : (m + 4) * w < (m + j) * s := by omega
    have h6 : 3 * ((m + j) * s) ≤ (m + j) * (m * (m + 2)) := by
      calc 3 * ((m + j) * s) = (m + j) * (3 * s) := by ring
        _ ≤ (m + j) * (m * (m + 2)) := Nat.mul_le_mul_left _ hT
    have h7 : (m + 4) * ((m + j) * (m + 1)) ≤ (m + 4) * (3 * w) := Nat.mul_le_mul_left _ hwb
    have h8 : (m + j) * (m * (m + 2)) < (m + j) * ((m + 4) * (m + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by nlinarith) hq
    have e1 : (m + 4) * ((m + j) * (m + 1)) = (m + j) * ((m + 4) * (m + 1)) := by ring
    have e2 : (m + 4) * (3 * w) = 3 * ((m + 4) * w) := by ring
    omega
  constructor
  · refine ⟨s / (m + j) + 1, ?_⟩
    calc s + 1 = (m + j) * (s / (m + j)) + (r + 1) := by omega
      _ = (m + j) * (s / (m + j) + 1) := by rw [key]; ring
  · have e : (m + j) * ((m + 4) * w) = r * ((m + 4) * w) + (m + 4) * w := by
      rw [← key]; ring
    have e2 : (m + 4) * w = (m + j) * w + (4 - j) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- The solution of `x (a - j) ≡ -1`: a simple speed `s = x (m+a)` with `m+j ∣ s+1`,
`a ≠ j`, must be `m + j - 1`. -/
theorem lemmaA {m j a s : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) (hj3 : j ≤ 3) (ha : 1 ≤ a) (ha4 : a ≤ 4)
    (haj : a ≠ j) (hs : 0 < s) (hT : 3 * s ≤ m * (m + 2)) (hda : (m + a) ∣ s)
    (hdj : (m + j) ∣ (s + 1)) : s + 1 = m + j ∧ a + 1 = j := by
  obtain ⟨x, hx⟩ := hda
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hx; omega
    · exact h
  have h3x : 3 * x < m + 1 := by
    by_contra h
    have h1 : (m + 1) * (m + 1) ≤ (3 * x) * (m + a) := Nat.mul_le_mul (by omega) (by omega)
    have e : (3 * x) * (m + a) = 3 * s := by rw [hx]; ring
    nlinarith
  obtain ⟨c, hc⟩ := hdj
  -- integer form: y = x (a - j) satisfies (m+j) | y + 1
  have hZ : ((m : ℤ) + j) * ((c : ℤ) - x) = (x : ℤ) * ((a : ℤ) - j) + 1 := by
    have h1 : ((s : ℤ) + 1) = ((m : ℤ) + j) * c := by exact_mod_cast hc
    have h2 : (s : ℤ) = ((m : ℤ) + a) * x := by exact_mod_cast hx
    linear_combination -h1 + h2
  have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx0
  have hx3 : (3 : ℤ) * x ≤ m := by exact_mod_cast (by omega : 3 * x ≤ m)
  have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have haZ4 : (a : ℤ) ≤ 4 := by exact_mod_cast ha4
  have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hjZ3 : (j : ℤ) ≤ 3 := by exact_mod_cast hj3
  have hylo : -(m : ℤ) ≤ (x : ℤ) * ((a : ℤ) - j) := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ x) (by linarith : (0:ℤ) ≤ (a:ℤ) - j + 2)]
  have hyhi : (x : ℤ) * ((a : ℤ) - j) ≤ m := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ x) (by linarith : (0:ℤ) ≤ 3 - ((a:ℤ) - j))]
  have hd0 : 0 ≤ (c : ℤ) - x := by
    by_contra h
    have : ((m : ℤ) + j) * ((c : ℤ) - x) ≤ ((m : ℤ) + j) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  have hd1 : (c : ℤ) - x ≤ 1 := by
    by_contra h
    have : ((m : ℤ) + j) * 2 ≤ ((m : ℤ) + j) * ((c : ℤ) - x) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    omega
  rcases (show (c : ℤ) - x = 0 ∨ (c : ℤ) - x = 1 by omega) with h | h
  · rw [h, mul_zero] at hZ
    have hy : (x : ℤ) * ((j : ℤ) - a) = 1 := by linear_combination hZ
    have hx' : (x : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) hy
    rw [hx', one_mul] at hy
    have haj1 : a + 1 = j := by omega
    have hx'' : x = 1 := by exact_mod_cast hx'
    rw [hx'', mul_one] at hx
    omega
  · exfalso
    rw [h, mul_one] at hZ
    -- x (a - j) = m + j - 1
    have hy : (x : ℤ) * ((a : ℤ) - j) = m + j - 1 := by omega
    have hpos : 0 < (a : ℤ) - j := by
      by_contra hn
      have : (x : ℤ) * ((a : ℤ) - j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by omega)
      omega
    have hk : (a : ℤ) - j = 1 ∨ (a : ℤ) - j = 2 ∨ (a : ℤ) - j = 3 := by omega
    rcases hk with hk | hk | hk
    · rw [hk] at hy; omega
    · rw [hk] at hy; omega
    · rw [hk] at hy
      have hj1 : j = 1 := by omega
      have ha' : a = 4 := by omega
      have hxm : 3 * x = m := by omega
      have e : 3 * s = m * (m + 4) := by rw [hx, ha', ← hxm]; ring
      have : m * (m + 2) < m * (m + 4) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega

/-- Three uncovered pivots: no simple `s` can fail at `t*`. -/
theorem no_fail3 {m j k l s w : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hkl : k < l)
    (hl : l ≤ 4) (hw : 0 < w) (hT : 3 * s ≤ m * (m + 2))
    (dj : (m + j) ∣ w) (dk : (m + k) ∣ w) (dl : (m + l) ∣ w)
    (hf : (4 - j) * w < (m + j) * s) : False := by
  have h := triple_lcm (a := m + j) (b := m + k) (c := m + l) (by omega) (by omega) (by omega)
    hw dj dk dl
  have e1 : m + k - (m + j) = k - j := by omega
  have e2 : m + l - (m + j) = l - j := by omega
  have e3 : m + l - (m + k) = l - k := by omega
  rw [e1, e2, e3] at h
  have h6 : 3 * ((m + j) * s) ≤ (m + j) * (m * (m + 2)) := by
    calc 3 * ((m + j) * s) = (m + j) * (3 * s) := by ring
      _ ≤ (m + j) * (m * (m + 2)) := Nat.mul_le_mul_left _ hT
  have h7 : 3 * ((4 - j) * w) < (m + j) * (m * (m + 2)) := by omega
  have hj2 : j = 1 ∨ j = 2 := by omega
  rcases hj2 with rfl | rfl
  · have hG : (k - 1) * ((l - 1) * (l - k)) ≤ 6 := by
      interval_cases l <;> interval_cases k <;> omega
    have h8 : (m + 1) * (m + 2) * (m + 3) ≤ 6 * w := by
      refine le_trans ?_ (le_trans h (Nat.mul_le_mul_right _ hG))
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h9 : 2 * (m * (m + 2)) ≤ 3 * ((m + 2) * (m + 3)) := by nlinarith
    have h10 : (m + 1) * (2 * (m * (m + 2))) ≤ (m + 1) * (3 * ((m + 2) * (m + 3))) :=
      Nat.mul_le_mul_left _ h9
    have e : (m + 1) * (3 * ((m + 2) * (m + 3))) = 3 * ((m + 1) * (m + 2) * (m + 3)) := by ring
    have e' : (m + 1) * (2 * (m * (m + 2))) = 2 * ((m + 1) * (m * (m + 2))) := by ring
    omega
  · have hk3 : k = 3 := by omega
    have hl4 : l = 4 := by omega
    subst hk3; subst hl4
    have h8 : (m + 2) * (m + 3) * (m + 4) ≤ 2 * w := by simpa using h
    have h9 : m * (m + 2) ≤ 3 * ((m + 3) * (m + 4)) := by nlinarith
    have h10 : (m + 2) * (m * (m + 2)) ≤ (m + 2) * (3 * ((m + 3) * (m + 4))) :=
      Nat.mul_le_mul_left _ h9
    have e : (m + 2) * (3 * ((m + 3) * (m + 4))) = 3 * ((m + 2) * (m + 3) * (m + 4)) := by ring
    omega

/-- Two uncovered pivots and `s` divisible by a third modulus: `s` cannot fail at `t*`. -/
theorem no_fail2 {m j k a s w : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ 4)
    (ha : 1 ≤ a) (ha4 : a ≤ 4) (haj : a ≠ j) (hs : 0 < s) (hw : 0 < w)
    (hT : 3 * s ≤ m * (m + 2)) (dj : (m + j) ∣ w) (dk : (m + k) ∣ w) (da : (m + a) ∣ s)
    (dsj : (m + j) ∣ (s + 1)) (hf : (4 - j) * w < (m + j) * s) : False := by
  have hj3 : j ≤ 3 := by omega
  obtain ⟨hs1, haj1⟩ := lemmaA hm hj hj3 ha ha4 haj hs hT da dsj
  have h := pair_lcm (a := m + j) (b := m + k) (by omega) hw dj dk
  have e1 : m + k - (m + j) = k - j := by omega
  rw [e1] at h
  have h2 : (k - j) * w ≤ (4 - j) * w := Nat.mul_le_mul_right _ (by omega)
  have h3 : (m + j) * (m + k) < (m + j) * s := lt_of_le_of_lt (le_trans h h2) hf
  have h4 : m + k < s := Nat.lt_of_mul_lt_mul_left h3
  omega

/-- Combinatorial skeleton: `A i`, `B i` say that `s1`, `s2` are divisible by `m+i+1`;
each is true at most once. -/
theorem skeleton : ∀ A B : Fin 4 → Bool,
    (∀ i j, A i = true → A j = true → i = j) → (∀ i j, B i = true → B j = true → i = j) →
    ∃ j k : Fin 4, j < k ∧ (A j = false ∧ B j = false) ∧ (A k = false ∧ B k = false) ∧
      ((∃ l : Fin 4, k < l ∧ A l = false ∧ B l = false) ∨
        ((∃ a : Fin 4, a ≠ j ∧ A a = true) ∧ (∃ a : Fin 4, a ≠ j ∧ B a = true))) := by
  decide

/-- **Cases c = 0, 1** for every `m ≥ 3`: two simple speeds and one arbitrary speed. -/
theorem caseOne {m s1 s2 w : ℕ} (hm : 3 ≤ m) (h1 : 0 < s1) (h2 : 0 < s2) (hw : 0 < w)
    (T1 : 3 * s1 ≤ m * (m + 2)) (T2 : 3 * s2 ≤ m * (m + 2)) : Wit m s1 s2 w := by
  classical
  by_cases hp : ∃ i : Fin 4, ¬ (m + (i.val + 1)) ∣ s1 ∧ ¬ (m + (i.val + 1)) ∣ s2 ∧
      ¬ (m + (i.val + 1)) ∣ w
  · obtain ⟨i, a, b, c⟩ := hp
    have hi := i.isLt
    exact ⟨_, pivot_mem (j := i.val + 1) (by omega) (by omega) (by omega),
      lemma2 (by omega) (by omega) a, lemma2 (by omega) (by omega) b,
      lemma2 (by omega) (by omega) c⟩
  have hU : ∀ i : Fin 4, ¬ (m + (i.val + 1)) ∣ s1 → ¬ (m + (i.val + 1)) ∣ s2 →
      (m + (i.val + 1)) ∣ w := by
    intro i a b
    by_contra c
    exact hp ⟨i, a, b, c⟩
  have uniq : ∀ s : ℕ, 0 < s → 3 * s ≤ m * (m + 2) → ∀ i j : Fin 4,
      decide ((m + (i.val + 1)) ∣ s) = true → decide ((m + (j.val + 1)) ∣ s) = true → i = j := by
    intro s hs hT i j a b
    rw [decide_eq_true_eq] at a b
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (lemma3 hs hT (i := i.val + 1) (j := j.val + 1) (by omega) (by omega) (by omega)
        a b).elim
    · exact Fin.ext h
    · exact (lemma3 hs hT (i := j.val + 1) (j := i.val + 1) (by omega) (by omega) (by omega)
        b a).elim
  obtain ⟨j, k, hjk, ⟨aj, bj⟩, ⟨ak, bk⟩, hrest⟩ :=
    skeleton (fun i => decide ((m + (i.val + 1)) ∣ s1))
      (fun i => decide ((m + (i.val + 1)) ∣ s2)) (uniq s1 h1 T1) (uniq s2 h2 T2)
  simp only [decide_eq_false_iff_not] at aj bj ak bk hrest
  simp only [decide_eq_true_eq] at hrest
  have hjk' : j.val < k.val := hjk
  have hk4 := k.isLt
  have dj := hU j aj bj
  have dk := hU k ak bk
  set J := j.val + 1 with hJ
  have hJ1 : 1 ≤ J := by omega
  have hJ3 : J ≤ 3 := by omega
  have hwb : (m + J) * (m + 1) ≤ 3 * w := by
    have h := pair_lcm (a := m + J) (b := m + (k.val + 1)) (by omega) hw dj dk
    have h3 : (m + (k.val + 1) - (m + J)) * w ≤ 3 * w := Nat.mul_le_mul_right _ (by omega)
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (le_trans h h3)
  have hwJ : m + J ≤ w := Nat.le_of_dvd hw dj
  -- the displaced pivot
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hmem : InI m (1 / ((m : ℝ) + J) + 1 / (((m : ℝ) + 4) * w)) := by
    constructor
    · have h1 := (pivot_mem (m := m) (j := J) (by omega) hJ1 (by omega)).1
      have h2 : (0 : ℝ) ≤ 1 / (((m : ℝ) + 4) * w) := by positivity
      linarith
    · have key : m * ((m + 4) * w + (m + J)) ≤ (m + 3) * ((m + J) * w) := by
        rcases eq_or_lt_of_le hJ1 with h | h
        · have h' : J = 1 := h.symm
          rw [h'] at hwb ⊢
          have : m * (m + 1) ≤ 3 * w :=
            le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) hwb
          nlinarith
        · have hJ2 : 2 ≤ J := h
          have h5 : m * (m + J) ≤ m * w := Nat.mul_le_mul_left _ hwJ
          have h6 : (m + 3) * ((m + 2) * w) ≤ (m + 3) * ((m + J) * w) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          nlinarith
      have keyr : (m : ℝ) * (((m : ℝ) + 4) * w + ((m : ℝ) + J))
          ≤ ((m : ℝ) + 3) * (((m : ℝ) + J) * w) := by exact_mod_cast key
      have e1 : 1 / ((m : ℝ) + J) + 1 / (((m : ℝ) + 4) * w)
          = (((m : ℝ) + 4) * w + ((m : ℝ) + J)) / (((m : ℝ) + J) * (((m : ℝ) + 4) * w)) := by
        field_simp
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right keyr (show (0:ℝ) ≤ (m:ℝ) + 4 by positivity)
      linear_combination this
  -- the arbitrary speed is good at t*
  have gw : Good (m + 4) (w * (1 / ((m : ℝ) + J) + 1 / (((m : ℝ) + 4) * w))) := by
    obtain ⟨q, hq⟩ := dj
    have e : (w : ℝ) * (1 / ((m : ℝ) + J) + 1 / (((m : ℝ) + 4) * w))
        = (q : ℝ) + 1 / ((m : ℝ) + 4) := by
      have hqr : (w : ℝ) = ((m : ℝ) + J) * q := by exact_mod_cast hq
      have h0 : (0 : ℝ) < (m : ℝ) + J := by positivity
      have hq0 : (0 : ℝ) < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; omega
        · exact_mod_cast h
      rw [hqr]; field_simp
    rw [e]
    refine ⟨(q : ℤ), ?_, ?_⟩
    · rw [cast_N, Int.cast_natCast]
    · rw [cast_N, Int.cast_natCast]
      have : 1 / ((m : ℝ) + 4) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have good_s : ∀ s : ℕ, 0 < s → 3 * s ≤ m * (m + 2) → ¬ (m + J) ∣ s →
      ((∃ l : Fin 4, k < l ∧ (m + (l.val + 1)) ∣ w) ∨
        (∃ a : Fin 4, a ≠ j ∧ (m + (a.val + 1)) ∣ s)) →
      Good (m + 4) (s * (1 / ((m : ℝ) + J) + 1 / (((m : ℝ) + 4) * w))) := by
    intro s hs hT hnd hor
    refine lemma7 hJ1 (by omega) hw hnd ?_
    by_contra hc
    obtain ⟨dsj, hf⟩ := lemma8 hJ1 hJ3 hw hT hwb hc
    rcases hor with ⟨l, hkl, dl⟩ | ⟨a, haj, da⟩
    · have hkl' : k.val < l.val := hkl
      have hl4 := l.isLt
      exact no_fail3 hm hJ1 (k := k.val + 1) (l := l.val + 1) (by omega) (by omega) (by omega)
        hw hT dj dk dl hf
    · have ha4 := a.isLt
      have haj' : a.val ≠ j.val := fun h => haj (Fin.ext h)
      exact no_fail2 hm hJ1 (k := k.val + 1) (a := a.val + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) hs hw hT dj dk da dsj hf
  refine ⟨_, hmem, good_s s1 h1 T1 aj ?_, good_s s2 h2 T2 bj ?_, gw⟩
  · rcases hrest with ⟨l, hl, al, bl⟩ | ⟨ha, _⟩
    · exact Or.inl ⟨l, hl, hU l al bl⟩
    · exact Or.inr ha
  · rcases hrest with ⟨l, hl, al, bl⟩ | ⟨_, hb⟩
    · exact Or.inl ⟨l, hl, hU l al bl⟩
    · exact Or.inr hb

end LRSpectrumFull.J3
